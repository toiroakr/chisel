#!/usr/bin/env bash
# Until the fully gated Manyan publisher (#538) is merged, verify only the
# already-published immutable release. Never create, resume, or modify assets.
set -euo pipefail
tag=$(python -c 'import json; print(json.load(open("src/manyan-windows.json"))["releaseTag"])')
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
gh api "repos/$GITHUB_REPOSITORY/releases/tags/$tag" > "$dir/release.json"
python - "$dir/release.json" "$tag" <<'PY_CHECK'
import json, sys
release = json.load(open(sys.argv[1]))
if release.get("tag_name") != sys.argv[2] or release.get("draft") is not False or release.get("immutable") is not True:
    raise SystemExit("Expected the published immutable Manyan release; use the gated publisher for new releases")
PY_CHECK
# Resolve the exact historical tag (including annotated tags).
tag_ref=$(gh api "repos/$GITHUB_REPOSITORY/git/matching-refs/tags/$tag" | python -c 'import json,sys; refs=[r["object"] for r in json.load(sys.stdin) if r["ref"]=="refs/tags/"+sys.argv[1]]; assert len(refs)<=1; print(json.dumps(refs[0]) if refs else "")' "$tag")
if [[ -n "$tag_ref" ]]; then
  for ((depth=0; depth<10; depth++)); do
    tag_type=$(python -c 'import json,sys; print(json.loads(sys.argv[1])["type"])' "$tag_ref")
    tag_sha=$(python -c 'import json,sys; print(json.loads(sys.argv[1])["sha"])' "$tag_ref")
    [[ "$tag_sha" =~ ^[0-9a-f]{40}$ ]] || exit 1
    if [[ "$tag_type" == commit ]]; then break; fi
    [[ "$tag_type" == tag ]] || exit 1
    tag_ref=$(gh api "repos/$GITHUB_REPOSITORY/git/tags/$tag_sha" --jq '.object')
  done
  [[ "$tag_type" == commit ]] || exit 1
  notice_ref="$tag_sha"
else
  echo 'Published Manyan release tag is missing' >&2
  exit 1
fi
mapfile -t binaries < <(python -c 'import json; print("\n".join(t["name"] for t in json.load(open("src/manyan-windows.json"))["targets"].values()))')
python - "$dir/release.json" <<'PY_CHECK'
import json, sys
release = json.load(open(sys.argv[1]))
targets = list(json.load(open("src/manyan-windows.json"))["targets"].values())
names = {target["name"] for target in targets}
if len(targets) != 2 or len(names) != 2 or names & {"manyan.txt", "mingw-w64.txt", "zig.txt", "README.md"}:
    raise SystemExit("Expected two distinct Manyan binaries")
expected = names | {"manyan.txt", "mingw-w64.txt", "zig.txt", "README.md"}
assets = release["assets"]
if len(assets) != len(expected) or {a["name"] for a in assets} != expected or any(a.get("state") != "uploaded" for a in assets):
    raise SystemExit("Published Manyan release does not have all six exact assets")
PY_CHECK
for name in "${binaries[@]}"; do
  gh release download "$tag" --repo "$GITHUB_REPOSITORY" --pattern "$name" --dir "$dir"
done
python scripts/build-manyan-windows.py --verify-only --out-dir "$dir"
for path in licenses/manyan.txt licenses/mingw-w64.txt licenses/zig.txt licenses/README.md; do
  name=${path##*/}
  mkdir -p "$dir/notices"
  gh api -H 'Accept: application/vnd.github.raw+json' "repos/$GITHUB_REPOSITORY/contents/$path?ref=$notice_ref" > "$dir/notices/$name"
  gh release download "$tag" --repo "$GITHUB_REPOSITORY" --pattern "$name" --dir "$dir"
  cmp "$dir/notices/$name" "$dir/$name"
done
