// Walks over a graph of states that take every step of it, with few steps and few returns to a start. `coveringSequences` hands it the graph of a
// machine and `quintSequences` that of a Quint model.
export interface Step {
  // The place the step leads to.
  readonly to: number;
  // Steps of one key count as one: taking either takes both. A step without one counts by itself.
  readonly key?: string;
}

export interface Walk<S> { readonly root: number; readonly steps: readonly S[] }

// `places[i]` lists the steps out of place `i`. From where it is, a walk goes the shortest way to a step not taken yet, and ends where there is none or
// where that way would make it longer than `maxLength`.
export function covering<S extends Step>(places: readonly (readonly S[])[], roots: readonly number[], maxLength = Infinity): { readonly walks: readonly Walk<S>[]; readonly taken: number } {
  const taken = new Set<string | S>();
  const first = places.map(() => 0);
  const open = (place: number): S | undefined => {
    const out = places[place]!;
    while (first[place]! < out.length && taken.has(out[first[place]!]!.key ?? out[first[place]!]!)) first[place]!++;
    return out[first[place]!];
  };
  const way = (from: readonly number[]): Walk<S> | undefined => {
    const reached = new Map<number, { readonly by: S; readonly before: number } | undefined>(from.map(place => [place, undefined]));
    for (const place of reached.keys()) {
      const found = open(place);
      if (found !== undefined) {
        const steps = [found];
        let at = place;
        for (let step = reached.get(at); step !== undefined; step = reached.get(at)) { steps.push(step.by); at = step.before; }
        return { root: at, steps: steps.reverse() };
      }
      for (const step of places[place]!) if (!reached.has(step.to)) reached.set(step.to, { by: step, before: place });
    }
    return undefined;
  };
  const walks: Walk<S>[] = [];
  for (let next = way(roots); next !== undefined; next = way(roots)) {
    const steps: S[] = [];
    // The first way is taken whole even where it is longer than `maxLength`, since the step at its end is reached by no shorter one.
    for (let more: Walk<S> | undefined = next; more !== undefined; more = way([steps.at(-1)!.to])) {
      if (steps.length > 0 && steps.length + more.steps.length > maxLength) break;
      for (const step of more.steps) { steps.push(step); taken.add(step.key ?? step); }
    }
    walks.push({ root: next.root, steps });
  }
  return { walks, taken: taken.size };
}
