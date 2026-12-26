import { expect, it, vi } from "vitest";
import { fetchForManyanCI } from "../scripts/ci-manyan-fetch.js";

const url = "https://example.invalid/manyan";
const timeout = new TypeError("fetch failed", { cause: { code: "UND_ERR_CONNECT_TIMEOUT" } });

it("retries a connection timeout once with the original deadline", async () => {
  const response = new Response("archive");
  const fetcher = vi.fn<typeof fetch>().mockRejectedValueOnce(timeout).mockResolvedValue(response);
  const options = { signal: AbortSignal.timeout(120000) };
  await expect(fetchForManyanCI(url, options, fetcher)).resolves.toBe(response);
  expect(fetcher.mock.calls).toEqual([[url, options], [url, options]]);
});

it("propagates the second connection timeout", async () => {
  const fetcher = vi.fn<typeof fetch>().mockRejectedValue(timeout);
  await expect(fetchForManyanCI(url, {}, fetcher)).rejects.toBe(timeout);
  expect(fetcher).toHaveBeenCalledTimes(2);
});

it("does not retry after cancellation or on unrelated failures", async () => {
  for (const error of [new TypeError("fetch failed"), new Error("checksum mismatch"), timeout]) {
    const fetcher = vi.fn<typeof fetch>().mockRejectedValue(error);
    const options = error === timeout ? { signal: AbortSignal.abort() } : {};
    await expect(fetchForManyanCI(url, options, fetcher)).rejects.toBe(error);
    expect(fetcher).toHaveBeenCalledTimes(1);
  }
});

it("leaves HTTP failures to the downloader", async () => {
  const response = new Response(null, { status: 503 });
  const fetcher = vi.fn<typeof fetch>().mockResolvedValue(response);
  await expect(fetchForManyanCI(url, {}, fetcher)).resolves.toBe(response);
  expect(fetcher).toHaveBeenCalledOnce();
});
