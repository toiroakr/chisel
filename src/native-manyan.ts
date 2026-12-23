import { mkdtemp, writeFile, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { nativeCache, nativeTarget, prepareNativeManyan } from "./manyan-download.js";
import { execFile } from "node:child_process";
import { isMainThread, parentPort, workerData } from "node:worker_threads";

export type NativeResult = { status: number; output: string; bytes: Uint8Array | undefined };
export type NativeRequest = { kind: "manyan-native"; id: number; name: string; source: string; config: string; binary: string };
type NativeResponse = { kind: "manyan-native-result"; id: number; result?: NativeResult; error?: string };

const prepared = new Map<string, Promise<string | undefined>>();
export async function manyanBinary(): Promise<string | undefined> {
  const override = process.env.CHISEL_MANYAN;
  if (override === "wasm") return undefined;
  if (override !== undefined) return override;
  if (nativeTarget() === undefined) return undefined;
  const cache = nativeCache();
  let pending = prepared.get(cache);
  if (!pending) {
    pending = prepareNativeManyan({ cache }).catch(error => {
      process.emitWarning(`Native Manyan unavailable; using WASM: ${error instanceof Error ? error.message : String(error)}`, { code: "CHISEL_MANYAN_FALLBACK" });
      return undefined;
    });
    prepared.set(cache, pending);
  }
  return pending;
}

// The isolation controller runs the child itself. Terminating a worker does
// not kill its OS subprocess, so the controller owns the signal and cleanup.
export async function executeNative(request: Omit<NativeRequest, "kind" | "id">, signal?: AbortSignal): Promise<NativeResult> {
  const { name, source, config, binary } = request;
  if (!/^[A-Za-z][A-Za-z0-9_]*$/.test(name)) throw new Error("Invalid Manyan module name");
  signal?.throwIfAborted();
  const directory = await mkdtemp(join(tmpdir(), "chisel-manyan-"));
  try {
    await Promise.all([writeFile(join(directory, name + ".tla"), source), writeFile(join(directory, name + ".cfg"), config)]);
    signal?.throwIfAborted();
    const args = ["-strict", "-result", "chisel-result.json", name + ".tla"];
    let closed = Promise.resolve();
    const completion = new Promise<{ status: number; output: string }>((resolve, reject) => {
      const child = execFile(binary, args, { cwd: directory, maxBuffer: 64 * 1024 * 1024, signal, killSignal: "SIGKILL" }, (error, stdout, stderr) => {
        if (error && typeof error.code !== "number") reject(error);
        else resolve({ status: error ? error.code as number : 0, output: stdout + stderr });
      });
      // Abort may invoke execFile's callback before the actual OS child exit.
      // Await close (including reaping and stdio cleanup) before removing files.
      closed = new Promise<void>(resolve => child.once("close", () => resolve()));
    });
    const result = await completion.finally(() => closed);
    const bytes = await readFile(join(directory, "chisel-result.json")).catch(error => {
      if (error.code === "ENOENT") return undefined;
      throw error;
    });
    return { ...result, bytes };
  } finally { await rm(directory, { recursive: true, force: true }); }
}

let sequence = 0;
export async function runNative(name: string, source: string, config: string, binary: string): Promise<NativeResult> {
  const request = { name, source, config, binary };
  if (isMainThread || workerData?.manyanNativeBroker !== true || !parentPort) return executeNative(request);
  const port = parentPort;
  const id = sequence++;
  return new Promise((resolve, reject) => {
    const receive = (message: NativeResponse) => {
      if (message.kind !== "manyan-native-result" || message.id !== id) return;
      port.off("message", receive);
      if (message.result !== undefined) resolve(message.result);
      else reject(new Error(message.error ?? "Manyan execution failed"));
    };
    port.on("message", receive);
    port.postMessage({ kind: "manyan-native", id, ...request } satisfies NativeRequest);
  });
}
