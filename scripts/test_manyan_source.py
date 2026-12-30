import hashlib
import io
import unittest
import urllib.error
from unittest.mock import patch

import manyan_source as source


def digest(data):
    return hashlib.sha256(data).hexdigest()


class FetchTests(unittest.TestCase):
    def setUp(self):
        source.fetch_source.cache_clear()

    def test_fetch_reuses_only_verified_source_bytes_in_one_run(self):
        args = ("a" * 40, "manyan.c", digest(b"source"))
        limited = urllib.error.HTTPError("url", 429, "busy", {"Retry-After": "12"}, io.BytesIO())
        with patch.object(source.urllib.request, "urlopen", side_effect=[limited, io.BytesIO(b"source")]) as get, \
                patch.object(source.time, "sleep") as wait:
            for _ in range(2):
                self.assertEqual(source.fetch_source(*args), b"source")
            wait.assert_called_once_with(12)
            self.assertEqual(get.call_args_list[0], get.call_args_list[1])
            self.assertEqual(get.call_count, 2)
        with patch.object(source.urllib.request, "urlopen", return_value=io.BytesIO(b"wrong")) as get:
            with self.assertRaisesRegex(RuntimeError, "checksum"):
                source.fetch_source("b" * 40, *args[1:])
            get.assert_called_once()

    def test_manyan_source_unavailable_retries_once_and_checks_replacement(self):
        args = ("a" * 40, "manyan.c", digest(b"source"))
        for payload, headers, delay in ((b"wrong", {}, 30), (b"wrong", {"Retry-After": "43"}, 43),
                                        (b"source", {"Retry-After": "0"}, 5)):
            error = urllib.error.HTTPError("url", 503, "Backend.max_conn reached", headers, io.BytesIO())
            with patch.object(source.urllib.request, "urlopen", side_effect=[error, io.BytesIO(payload)]) as get, \
                    patch.object(source.time, "sleep") as wait:
                if payload == b"wrong":
                    with self.assertRaisesRegex(RuntimeError, "checksum"):
                        source.fetch_source(*args)
                else:
                    self.assertEqual(source.fetch_source(*args), payload)
                wait.assert_called_once_with(delay)
                self.assertEqual(get.call_count, 2)
                raw, fallback = (call.args[0] for call in get.call_args_list)
                self.assertEqual(raw, f"https://raw.githubusercontent.com/soasme/manyan/{args[0]}/manyan.c")
                self.assertEqual(fallback.full_url,
                                 f"https://api.github.com/repos/soasme/manyan/contents/manyan.c?ref={args[0]}")
                self.assertEqual(fallback.headers, {"Accept": "application/vnd.github.raw+json"})

    def test_source_throttling_respects_long_waits_and_stops_on_repeated_failure(self):
        for code, headers, count in [(503, {}, 2), (503, {"Retry-After": "61"}, 1),
                                     (429, {}, 2), (429, {"Retry-After": "120"}, 1),
                                     (429, {"Retry-After": "bad"}, 1), (404, {}, 1)]:
            errors = [urllib.error.HTTPError("url", code, "error", headers, io.BytesIO()) for _ in range(count)]
            with patch.object(source.urllib.request, "urlopen", side_effect=errors) as get, patch.object(source.time, "sleep") as wait:
                with self.assertRaises(urllib.error.HTTPError):
                    source.fetch_source("a" * 40, "manyan.c", digest(b"source"))
                self.assertEqual(get.call_count, count)
                self.assertEqual(wait.call_count, count - 1)


if __name__ == "__main__":
    unittest.main()
