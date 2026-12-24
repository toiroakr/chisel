// Bounds waiting for a read-only promise, not execution/cancellation of its transport.
const READ_DEADLINE_MS = 5_000;

export async function withReadDeadline<T>(read: () => Promise<T>, description: string): Promise<T> {
  let timer: ReturnType<typeof setTimeout> | undefined;
  try {
    const deadline = new Promise<never>((_, reject) => {
      timer = setTimeout(() => reject(new Error(`${description} timed out`)), READ_DEADLINE_MS);
    });
    return await Promise.race([Promise.resolve().then(read), deadline]);
  } finally {
    if (timer !== undefined) clearTimeout(timer);
  }
}
