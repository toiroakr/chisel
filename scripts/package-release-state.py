"""Classify GitHub release listings and npm version availability, failing closed.

Exit status 0: uniquely published immutable release; 10: no published
release for this tag; 2: unsafe release state; 3: invalid API payload.
With --npm, 0 means the exact npm version exists, 10 means a valid
registry packument proves it is absent; errors return 3.
"""
import json
import sys
import urllib.parse
import urllib.request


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


def fetch_packument(name):
    url = "https://registry.npmjs.org/" + urllib.parse.quote(name, safe="")
    request = urllib.request.Request(url, headers={
        "Accept": "application/vnd.npm.install-v1+json",
        "Cache-Control": "no-cache",
    })
    with urllib.request.urlopen(request, timeout=15) as response:
        if response.status != 200 or response.geturl() != url:
            raise ValueError("Unexpected npm registry response")
        return json.load(response)


def npm_version_status(package, fetch=fetch_packument):
    name, version = package.get("name"), package.get("version")
    if not isinstance(name, str) or not name or not isinstance(version, str) or not version:
        raise ValueError("Invalid package identity")
    packument = fetch(name)
    if not isinstance(packument, dict) or packument.get("name") != name:
        raise ValueError("Unexpected npm package identity")
    versions = packument.get("versions")
    # Require a valid packument for this already-published public package.
    # A 404, authentication error, proxy error, or malformed/empty response
    # is not evidence that just the requested version is unpublished.
    if not isinstance(versions, dict) or not versions:
        raise ValueError("Invalid npm versions inventory")
    if any(not isinstance(meta, dict) or meta.get("name") != name or
           meta.get("version") != key for key, meta in versions.items()):
        raise ValueError("Invalid npm version metadata")
    return 0 if version in versions else 10


def main():
    try:
        tag, path = sys.argv[1:]
        with open(path, encoding="utf-8") as handle:
            payload = json.load(handle)
        if tag == "--npm":
            if not isinstance(payload, dict):
                raise ValueError("Invalid package manifest")
            return npm_version_status(payload)
        return classify(payload, tag)
    except (OSError, TypeError, ValueError) as error:
        print(f"Unable to inspect package release state: {error}", file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main())
