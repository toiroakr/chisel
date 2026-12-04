// A lasso in the graph of settled states: a prefix to a state where the premise holds and the conclusion does not,
// then a cycle that keeps the conclusion false forever and that a fair run can follow.
export interface Edge<Payload> {
  readonly from: number;
  readonly to: number;
  // The tag of the command, which fairness is stated over.
  readonly command: string | undefined;
  // The run where every effect succeeds and the state changes: what weak fairness of the command asks to happen.
  readonly taking: boolean;
  readonly unchanged: boolean;
  readonly payload: Payload;
}

export interface Lasso<Payload> {
  readonly start: number;
  readonly approach: readonly Edge<Payload>[];
  readonly cycle: readonly Edge<Payload>[];
}

export function findLasso<Payload>(graph: {
  readonly edges: readonly (readonly Edge<Payload>[])[];
  // A node whose commands were not all read: it is never taken as a state where a fair command is disabled.
  readonly unread: readonly boolean[];
  readonly premise: readonly boolean[];
  // true only where the formula's own condition is known not to hold: the states the repeated part stays in.
  readonly avoided: readonly boolean[];
  // Weak fairness: a command enabled in every state of the repeated part must be taken in it.
  readonly fair: readonly string[];
  // Strong fairness: a command enabled in some state of the repeated part, again and again, must be taken in it.
  readonly strong?: readonly string[];
  // The commands to the repeated part may pass through any state, not only those in `avoided` (`infinitelyOften`).
  readonly anywhere?: boolean;
}): Lasso<Payload> | undefined {
  const { edges, avoided } = graph;
  const strong = graph.strong ?? [];
  const count = edges.length;
  const inside = (edge: Edge<Payload>) => avoided[edge.from]! && avoided[edge.to]!;
  // Tarjan's strongly connected components over the nodes `allowed` holds at, without recursion.
  const components = (allowed: (node: number) => boolean): number[][] => {
    const members: number[][] = [];
    const order = new Array<number>(count).fill(-1);
    const low = new Array<number>(count).fill(0);
    const onStack = new Array<boolean>(count).fill(false);
    const stack: number[] = [];
    let counter = 0;
    for (let root = 0; root < count; root++) {
      if (!allowed(root) || order[root] !== -1) continue;
      const work: { node: number; next: number }[] = [{ node: root, next: 0 }];
      order[root] = low[root] = counter++;
      stack.push(root);
      onStack[root] = true;
      while (work.length > 0) {
        const frame = work[work.length - 1]!;
        const out = edges[frame.node]!;
        if (frame.next < out.length) {
          const edge = out[frame.next++]!;
          if (!allowed(edge.to)) continue;
          if (order[edge.to] === -1) {
            order[edge.to] = low[edge.to] = counter++;
            stack.push(edge.to);
            onStack[edge.to] = true;
            work.push({ node: edge.to, next: 0 });
          } else if (onStack[edge.to]) low[frame.node] = Math.min(low[frame.node]!, order[edge.to]!);
          continue;
        }
        work.pop();
        const parent = work[work.length - 1];
        if (parent) low[parent.node] = Math.min(low[parent.node]!, low[frame.node]!);
        if (low[frame.node] === order[frame.node]) {
          const found: number[] = [];
          let member: number;
          do { member = stack.pop()!; onStack[member] = false; found.push(member); } while (member !== frame.node);
          members.push(found);
        }
      }
    }
    return members;
  };
  type Owed = { readonly edge?: Edge<Payload>; readonly node?: number };
  interface Fair { readonly nodes: ReadonlySet<number>; readonly owed: readonly Owed[] }
  const enabled = (node: number, command: string) => edges[node]!.some(edge => edge.taking && edge.command === command);
  // The cycles of a component a fair run can follow. A walk through the whole component takes and disables whatever any smaller cycle of it
  // does, so it is the one to ask for weak fairness. Strong fairness is not closed under taking a smaller cycle: where a strongly fair
  // command is enabled and never taken in the component, the states it is enabled in cannot be on the run, so they are removed and the rest
  // is asked again.
  const fairComponents: Fair[] = [];
  const decompose = (nodes: readonly number[]) => {
    const set = new Set(nodes);
    const taking = (command: string) => nodes.flatMap(node => edges[node]!).find(edge => inside(edge) && set.has(edge.to) && edge.taking && edge.command === command);
    if (!nodes.some(node => edges[node]!.some(edge => inside(edge) && set.has(edge.to)))) return;
    const owed: Owed[] = [];
    for (const command of graph.fair) {
      if (strong.includes(command)) continue;
      const taken = taking(command);
      if (taken) { owed.push({ edge: taken }); continue; }
      const disabled = nodes.find(node => !graph.unread[node] && !enabled(node, command));
      if (disabled === undefined) return;
      owed.push({ node: disabled });
    }
    for (const command of strong) {
      const taken = taking(command);
      if (taken) { owed.push({ edge: taken }); continue; }
      const open = nodes.filter(node => graph.unread[node] || enabled(node, command));
      if (open.length === 0) continue;
      const removed = new Set(open);
      for (const part of components(node => set.has(node) && !removed.has(node))) decompose(part);
      return;
    }
    fairComponents.push({ nodes: set, owed });
  };
  for (const part of components(node => avoided[node]!)) decompose(part);
  const fairAt = new Map<number, Fair>();
  for (const found of fairComponents) for (const node of found.nodes) fairAt.set(node, found);
  const toward = new Array<Edge<Payload> | undefined>(count).fill(undefined);
  const reaching = new Array<boolean>(count).fill(false);
  const queue: number[] = [];
  for (const node of fairAt.keys()) { reaching[node] = true; queue.push(node); }
  const reverse: Edge<Payload>[][] = Array.from({ length: count }, () => []);
  for (const out of edges) for (const edge of out) if (graph.anywhere === true || inside(edge)) reverse[edge.to]!.push(edge);
  for (let head = 0; head < queue.length; head++) {
    for (const edge of reverse[queue[head]!]!) {
      if (reaching[edge.from]) continue;
      reaching[edge.from] = true;
      toward[edge.from] = edge;
      queue.push(edge.from);
    }
  }
  const start = [...Array(count).keys()].find(node => graph.premise[node] && (graph.anywhere === true || avoided[node]) && reaching[node]);
  if (start === undefined) return undefined;
  const approach: Edge<Payload>[] = [];
  let entry = start;
  while (!fairAt.has(entry)) {
    const edge = toward[entry]!;
    approach.push(edge);
    entry = edge.to;
  }
  const chosen = fairAt.get(entry)!;
  const within = (from: number, to: number): Edge<Payload>[] => {
    if (from === to) return [];
    const reached = new Map<number, Edge<Payload>>();
    const line = [from];
    for (let head = 0; head < line.length && !reached.has(to); head++) {
      for (const edge of edges[line[head]!]!) {
        if (!inside(edge) || !chosen.nodes.has(edge.to) || edge.to === from || reached.has(edge.to)) continue;
        reached.set(edge.to, edge);
        line.push(edge.to);
      }
    }
    const path: Edge<Payload>[] = [];
    for (let node = to; node !== from; node = reached.get(node)!.from) path.unshift(reached.get(node)!);
    return path;
  };
  // One closed walk through the component that visits what each fair command is owed: an edge taking it, or a state where it is disabled.
  const first = [...chosen.nodes].flatMap(node => edges[node]!).find(edge => inside(edge) && chosen.nodes.has(edge.to))!;
  const cycle: Edge<Payload>[] = [];
  let current = entry;
  for (const owed of [{ edge: first } as Owed, ...chosen.owed]) {
    if (owed.edge) { cycle.push(...within(current, owed.edge.from), owed.edge); current = owed.edge.to; }
    else { cycle.push(...within(current, owed.node!)); current = owed.node!; }
  }
  cycle.push(...within(current, entry));
  return { start, approach, cycle };
}
