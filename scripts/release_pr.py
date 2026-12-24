import base64
import json
import os
import re
import subprocess
import sys


def api(path):
    return json.loads(subprocess.check_output(["gh", "api", f"repos/{os.environ['GITHUB_REPOSITORY']}/{path}"]))


def check_identity(pr):
    repo = os.environ["GITHUB_REPOSITORY"]
    if (pr["head"]["repo"]["full_name"] != repo or pr["head"]["ref"] != "changeset-release/main"
            or pr["base"]["repo"]["full_name"] != repo or pr["base"]["ref"] != "main"
            or pr["user"]["id"] != 271965483 or pr["user"]["type"] != "Bot"):
        raise ValueError("Unexpected release PR identity")


def open_release():
    owner = os.environ["GITHUB_REPOSITORY"].split("/")[0]
    pulls = api(f"pulls?state=open&base=main&head={owner}:changeset-release/main")
    prior = ""
    if pulls:
        [pr] = pulls
        check_identity(pr)
        prior = str(int(pr["number"]))
    return prior


def preflight(sha):
    prior = open_release()
    state = api(f"compare/{sha}...main")["status"]
    if state not in ("ahead", "identical"):
        raise ValueError("Cannot establish ancestry of main")
    if state == "ahead" and prior:
        inspect_existing(prior)
    return state == "ahead", prior


def inspect_existing(number):
    pr = api("pulls/" + number)
    check_identity(pr)
    if pr["state"] != "open":
        return
    current = api("git/ref/heads/main")["object"]["sha"]
    candidate = api("git/commits/" + pr["head"]["sha"])
    main = api("git/commits/" + current)
    tree = candidate["tree"]["sha"]
    if tree == main["tree"]["sha"]:
        raise ValueError(f"Release PR #{number} already matches main. Inspect the duplicate before merging")
    if len(candidate["parents"]) != 1:
        raise ValueError("Review release PR ancestry")
    parent = candidate["parents"][0]["sha"]
    if package_version(parent) != package_version(current):
        raise ValueError(f"Release PR #{number} may duplicate an earlier main release. Inspect before merging")
    verify_notes(parent, pr["head"]["sha"], current)


def notes(sha):
    root = api("git/trees/" + sha)
    [entry] = [item for item in root["tree"] if item["path"] == ".changeset" and item["type"] == "tree"]
    directory = api("git/trees/" + entry["sha"])
    if root["truncated"] or directory["truncated"]:
        raise ValueError("Incomplete release note inventory")
    return {item["path"]: item["sha"] for item in directory["tree"]
            if item["path"].endswith(".md") and item["path"] != "README.md"}


def verify_notes(parent, head, current):
    original = notes(parent)
    remaining = notes(head)
    latest = notes(current)
    if not original or remaining or not original.items() <= latest.items():
        raise ValueError("Stale release PR. Review removed, changed or outstanding changesets")
    if latest != original:
        print("::warning::New changesets are waiting for the latest main release job")


def package_version(sha):
    data = api("contents/package.json?ref=" + sha)
    package = json.loads(base64.b64decode(data["content"]))
    if package["name"] != "@toiroakr/chisel" or not re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", package["version"]):
        raise ValueError("Unexpected package identity")
    return package["version"]


def check_write(sha, prior, number):
    if not number:
        number = open_release()
        if not number:
            return
        inspect_existing(number)
    reconcile(sha, prior, number)


def reconcile(sha, prior, number):
    if not re.fullmatch(r"[1-9][0-9]*", number):
        raise ValueError("Missing release PR number")
    current = api("git/ref/heads/main")["object"]["sha"]
    if current == sha:
        return
    if number == prior:
        raise ValueError(f"main changed during the update of release PR #{number}. Review its changeset inputs")
    if not re.fullmatch(r"[1-9][0-9]*", prior) or int(number) <= int(prior):
        raise ValueError("Inspect concurrent release PR creation")
    old = api("pulls/" + prior)
    check_identity(old)
    if old["merged"] is not True or old["merge_commit_sha"] != current:
        raise ValueError("Unexpected concurrent main update")
    path = "pulls/" + number
    new = api(path)
    check_identity(new)
    head = new["head"]["sha"]
    commit = api("git/commits/" + head)
    merged = api("git/commits/" + current)
    if (new["state"] != "open" or new["merged"] is not False or new["draft"] is not False
            or [p["sha"] for p in commit["parents"]] != [sha]
            or [p["sha"] for p in merged["parents"]] != [sha]
            or commit["tree"]["sha"] != merged["tree"]["sha"]):
        raise ValueError("Release PR is not an exact duplicate of the merged tree")
    if not re.fullmatch(r"[0-9a-f]{40}", head) or not re.fullmatch(r"[0-9a-f]{40}", current):
        raise ValueError("Malformed release commit identity")
    message = (f"Release PR #{number} at {head} duplicates the tree merged by #{prior} at {current}. "
               "Check the live head and main before closing the duplicate. See docs/release-pr.md.")
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as output:
        print(message, file=output)
    raise ValueError(message)


def inspect_after_publication():
    number = open_release()
    if number:
        inspect_existing(number)


if __name__ == "__main__":
    if sys.argv[1:] == ["inspect"]:
        inspect_after_publication()
    elif sys.argv[1:] == ["check"]:
        check_write(os.environ["GITHUB_SHA"], os.environ["PRIOR"], os.environ["NUMBER"])
    else:
        skip, previous = preflight(os.environ["GITHUB_SHA"])
        with open(os.environ["GITHUB_OUTPUT"], "a") as output:
            print("prior=" + previous, file=output)
            if skip:
                print("superseded=true", file=output)
