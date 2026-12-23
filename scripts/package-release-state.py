"""Classify a complete GitHub paginated release listing, failing closed.

Exit status 0: uniquely published immutable release; 10: no published
release for this tag; 2: unsafe release state; 3: invalid API payload.
"""
import json
import sys


def classify(pages, tag):
    if not isinstance(pages, list) or not pages:
        raise ValueError("Expected at least one release-list page")
    matches = []
    for page in pages:
        if not isinstance(page, list):
            raise ValueError("Invalid release-list page")
        for release in page:
            if (not isinstance(release, dict)
                    or not isinstance(release.get("tag_name"), str)
                    or type(release.get("draft")) is not bool):
                raise ValueError("Invalid release metadata")
            if release["tag_name"] == tag and not release["draft"]:
                matches.append(release)
    if not matches:
        return 10
    if len(matches) != 1 or matches[0].get("immutable") is not True:
        return 2
    return 0


def main():
    try:
        tag, path = sys.argv[1:]
        with open(path, encoding="utf-8") as handle:
            return classify(json.load(handle), tag)
    except (OSError, TypeError, ValueError) as error:
        print(f"Unable to inspect package releases: {error}", file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main())
