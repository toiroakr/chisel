export const fetchZ3: typeof fetch = async (input, init) => {
  for (let attempt = 1; ; attempt++) {
    init?.signal?.throwIfAborted();
    try {
      return await fetch(input, init);
    } catch (error) {
      const cause = error instanceof TypeError ? error.cause as NodeJS.ErrnoException | undefined : undefined;
      if (attempt >= 3 || cause?.syscall !== "getaddrinfo" ||
          (cause.code !== "ENOTFOUND" && cause.code !== "EAI_AGAIN")) throw error;
      await new Promise(resolve => setTimeout(resolve, attempt * 1000));
    }
  }
};
