"""Fetch the exact Manyan sources the audits compare against."""
import functools
import hashlib
import json
from pathlib import Path
import sys
import time
import urllib.error
import urllib.request

MANIFEST = json.loads(Path(__file__).with_name("manyan-source.json").read_text())


@functools.cache
def fetch_source(commit, name, expected):
    url = f"https://raw.githubusercontent.com/soasme/manyan/{commit}/{name}"
    for attempt in range(2):
        try:
            with urllib.request.urlopen(url, timeout=60) as response:
                content = response.read()
            break
        except urllib.error.HTTPError as error:
            delay = error.headers.get("Retry-After", "30")
            error.close()
            if error.code not in (429, 503) or attempt or len(delay) > 3 or not delay.isdecimal() or int(delay) > 60:
                raise
            if error.code == 503:
                delay = max(5, int(delay))
                url = urllib.request.Request(
                    f"https://api.github.com/repos/soasme/manyan/contents/{name}?ref={commit}",
                    headers={"Accept": "application/vnd.github.raw+json"})
            print(f"Manyan source returned HTTP {error.code}. Waiting {delay}s before one retry.", file=sys.stderr)
            time.sleep(int(delay))
    if hashlib.sha256(content).hexdigest() != expected:
        raise RuntimeError(f"Unexpected Manyan source checksum: {name}")
    return content
