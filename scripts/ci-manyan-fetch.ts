export async function fetchForManyanCI(input: Parameters<typeof fetch>[0], init?: RequestInit, fetcher = fetch): Promise<Response> {
  try {
    return await fetcher(input, init);
  } catch (error) {
    const cause = error instanceof TypeError ? error.cause : undefined;
    if (init?.signal?.aborted || !cause || typeof cause !== "object" ||
        !("code" in cause) || cause.code !== "UND_ERR_CONNECT_TIMEOUT") throw error;
    return fetcher(input, init);
  }
}
