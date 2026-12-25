set -euo pipefail

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export trace="$tmp/trace"
fixture=$(printf 'fixture' | sha256sum | cut -d' ' -f1)
sed "s/239208b7ac287b3cf5d9a9af23f9d69863971102a5e1587a27a398b43490b89b/$fixture/" scripts/spdx/check.sh > "$tmp/check.sh"

curl() {
  local source value
  case "$*" in
    *https://raw.githubusercontent.com/spdx/spdx-spec/v2.3/schemas/spdx-schema.json*) source=primary; value=$PRIMARY ;;
    *https://api.github.com/repos/spdx/spdx-spec/git/blobs/ee61e6686e885f8139c132647fd0b4f483b8fb81*) source=blob; value=$BLOB ;;
    *) return 2 ;;
  esac
  [[ "$*" == *"--max-time 12 "* ]] || return 3
  case "$source" in
    primary) [[ "$*" == *"--retry 2 --retry-max-time 27 "* ]] || return 3 ;;
    blob) [[ "$*" == *"--retry 1 --retry-max-time 13 "* ]] || return 3 ;;
  esac
  echo "$source" >> "$trace"
  printf '%s' "$value" > "${!#}"
  [[ "$value" != unavailable ]]
}
npm() { echo npm >> "$trace"; }
node() { echo node >> "$trace"; }
export -f curl npm node

check() {
  local result=success
  : > "$trace"
  PRIMARY=$1 BLOB=$2 bash "$tmp/check.sh" document.json > "$tmp/output" 2>&1 || result=failure
  if [[ "$result" != "$3" ]]; then
    cat "$tmp/output" >&2
    exit 1
  fi
  diff -u <(printf '%s\n' "${@:4}") "$trace"
}

check fixture unavailable success primary npm node
check unavailable fixture success primary blob npm node
check mismatch fixture failure primary
check unavailable mismatch failure primary blob
check unavailable unavailable failure primary blob
