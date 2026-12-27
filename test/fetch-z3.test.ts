import { afterEach, expect, it, vi } from "vitest";
import { fetchZ3, withZ3Deadline } from "../scripts/fetch-z3.js";

const url = "https://files.pythonhosted.org/packages/example.whl";
const dns = (code: string) => new TypeError("fetch failed", {
  cause: Object.assign(new Error("lookup failed"), { code, syscall: "getaddrinfo" }),
});

afterEach(() => {
  vi.restoreAllMocks();
  vi.unstubAllGlobals();
  vi.useRealTimers();
});

it("keeps one deadline across DNS retries and returns the original response", async () => {
  vi.useFakeTimers();
  const stdout = vi.spyOn(console, "log").mockImplementation(() => {});
  const stderr = vi.spyOn(console, "error").mockImplementation(() => {});
  const response = new Response("wheel");
  const request = vi.fn().mockRejectedValueOnce(dns("ENOTFOUND"))
    .mockRejectedValueOnce(dns("EAI_AGAIN")).mockResolvedValue(response);
  vi.stubGlobal("fetch", request);
  const options = { signal: new AbortController().signal };
  const result = fetchZ3(url, options);
  await vi.advanceTimersByTimeAsync(999);
  expect(request).toHaveBeenCalledTimes(1);
  await vi.advanceTimersByTimeAsync(2000);
  expect(request).toHaveBeenCalledTimes(2);
  await vi.advanceTimersByTimeAsync(1);
  await expect(result).resolves.toBe(response);
  expect(stdout).not.toHaveBeenCalled();
  expect(stderr).not.toHaveBeenCalled();
  expect(request.mock.calls).toEqual(Array(3).fill([url, options]));
});

it("propagates a persistent DNS error after three requests", async () => {
  vi.useFakeTimers();
  const error = dns("ENOTFOUND");
  const request = vi.fn().mockRejectedValue(error);
  vi.stubGlobal("fetch", request);
  const check = expect(fetchZ3(url)).rejects.toBe(error);
  await vi.runAllTimersAsync();
  await check;
  expect(request).toHaveBeenCalledTimes(3);
});

it("does not retry other transport failures or HTTP responses", async () => {
  const error = dns("ECONNRESET");
  const response = new Response(null, { status: 503 });
  const request = vi.fn().mockRejectedValueOnce(error).mockResolvedValue(response);
  vi.stubGlobal("fetch", request);
  await expect(fetchZ3(url)).rejects.toBe(error);
  await expect(fetchZ3(url)).resolves.toBe(response);
  expect(request).toHaveBeenCalledTimes(2);
});

it("does not start another request after the deadline", async () => {
  vi.useFakeTimers();
  const controller = new AbortController();
  const request = vi.fn().mockRejectedValue(dns("ENOTFOUND"));
  vi.stubGlobal("fetch", request);
  const result = fetchZ3(url, { signal: controller.signal });
  await vi.advanceTimersByTimeAsync(1);
  controller.abort();
  const check = expect(result).rejects.toBe(controller.signal.reason);
  await vi.runAllTimersAsync();
  await check;
  expect(request).toHaveBeenCalledTimes(1);
});

const connectTimeout = () => new TypeError("fetch failed", {
  cause: Object.assign(new Error("Connect Timeout Error"), { code: "UND_ERR_CONNECT_TIMEOUT" }),
});

it("reuses the original deadline after a connection timeout", async () => {
  vi.useFakeTimers();
  const response = new Response("wheel");
  const request = vi.fn().mockRejectedValueOnce(connectTimeout()).mockResolvedValue(response);
  vi.stubGlobal("fetch", request);
  const options = { signal: new AbortController().signal };
  const result = fetchZ3(url, options);
  await vi.advanceTimersByTimeAsync(999);
  expect(request).toHaveBeenCalledTimes(1);
  await vi.advanceTimersByTimeAsync(1);
  await expect(result).resolves.toBe(response);
  expect(request.mock.calls).toEqual([[url, options], [url, options]]);
});

it("shares the three-request limit across DNS failures and connection timeouts", async () => {
  vi.useFakeTimers();
  const last = connectTimeout();
  const request = vi.fn().mockRejectedValueOnce(connectTimeout())
    .mockRejectedValueOnce(dns("EAI_AGAIN")).mockRejectedValue(last);
  vi.stubGlobal("fetch", request);
  const check = expect(fetchZ3(url)).rejects.toBe(last);
  await vi.runAllTimersAsync();
  await check;
  expect(request).toHaveBeenCalledTimes(3);
});

it("restarts the complete download with a fresh deadline after a stalled response body", async () => {
  const first = new AbortController();
  const second = new AbortController();
  const deadline = vi.spyOn(AbortSignal, "timeout").mockReturnValueOnce(first.signal).mockReturnValueOnce(second.signal);
  const stderr = vi.spyOn(console, "error").mockImplementation(() => {});
  const stdout = vi.spyOn(console, "log").mockImplementation(() => {});
  const request = vi.fn().mockResolvedValueOnce(new Response(new ReadableStream({
    pull(controller) {
      first.abort(new DOMException("Timed out", "TimeoutError"));
      controller.error(new DOMException("Body aborted", "AbortError"));
    },
  }))).mockResolvedValueOnce(new Response("wheel"));
  vi.stubGlobal("fetch", request);
  await expect(withZ3Deadline(async signal => (await fetchZ3(url, { signal })).text())).resolves.toBe("wheel");
  expect(request.mock.calls).toEqual([[url, { signal: first.signal }], [url, { signal: second.signal }]]);
  expect(deadline.mock.calls).toEqual([[30_000], [90_000]]);
  expect(stderr).toHaveBeenCalledTimes(1);
  expect(stdout).not.toHaveBeenCalled();
});

it("propagates the second deadline expiry", async () => {
  vi.spyOn(console, "error").mockImplementation(() => {});
  const timeout = new DOMException("Timed out", "TimeoutError");
  vi.spyOn(AbortSignal, "timeout").mockImplementation(() => AbortSignal.abort(timeout));
  const prepare = vi.fn(async (signal: AbortSignal) => signal.throwIfAborted());
  await expect(withZ3Deadline(prepare)).rejects.toBe(timeout);
  expect(prepare).toHaveBeenCalledTimes(2);
});

it("preserves integrity failures even when the deadline also expires", async () => {
  const error = new Error("Z3 archive digest mismatch");
  vi.spyOn(AbortSignal, "timeout").mockReturnValue(AbortSignal.abort(new DOMException("Timed out", "TimeoutError")));
  const prepare = vi.fn().mockRejectedValue(error);
  await expect(withZ3Deadline(prepare)).rejects.toBe(error);
  expect(prepare).toHaveBeenCalledTimes(1);
});

it("propagates cancellation before the deadline", async () => {
  const error = new DOMException("Cancelled", "AbortError");
  const prepare = vi.fn().mockRejectedValue(error);
  await expect(withZ3Deadline(prepare)).rejects.toBe(error);
  expect(prepare).toHaveBeenCalledTimes(1);
});
