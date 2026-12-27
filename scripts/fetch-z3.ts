export const fetchZ3: typeof fetch = async (input, init) => {
  for (let attempt = 1; ; attempt++) {
    init?.signal?.throwIfAborted();
    try {
      return await fetch(input, init);
    } catch (error) {
      const cause = error instanceof TypeError ? error.cause as NodeJS.ErrnoException | undefined : undefined;
      const dns = cause?.syscall === "getaddrinfo" && (cause.code === "ENOTFOUND" || cause.code === "EAI_AGAIN");
      if (attempt >= 3 || (!dns && cause?.code !== "UND_ERR_CONNECT_TIMEOUT")) throw error;
      await new Promise(resolve => setTimeout(resolve, attempt * 1000));
    }
  }
};

export async function withZ3Deadline<T>(prepare: (signal: AbortSignal) => Promise<T>): Promise<T> {
  const signal = AbortSignal.timeout(30_000);
  try {
    return await prepare(signal);
  } catch (error) {
    if (!signal.aborted || (error !== signal.reason && !(error instanceof Error && error.name === "AbortError"))) throw error;
    console.error("Managed Z3 preparation timed out after 30s, retrying once with a 90s deadline");
    return prepare(AbortSignal.timeout(90_000));
  }
}
