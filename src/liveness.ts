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
  // false only where the conclusion is known not to hold.
  readonly avoided: readonly boolean[];
  readonly fair: readonly string[];
}): Lasso<Payload> | undefined {
  const { edges, avoided } = graph;
  const count = edges.length;
  const inside = (edge: Edge<Payload>) => avoided[edge.from]! && avoided[edge.to]!;
  const component = new Array<number>(count).fill(-1);
  const members: number[][] = [];
  // Tarjan's strongly connected components over the nodes the conclusion does not hold at, without recursion.
  const order = new Array<number>(count).fill(-1);
  const low = new Array<number>(count).fill(0);
  const onStack = new Array<boolean>(count).fill(false);
  const stack: number[] = [];
  let counter = 0;
  for (let root = 0; root < count; root++) {
    if (!avoided[root] || order[root] !== -1) continue;
    const work: { node: number; next: number }[] = [{ node: root, next: 0 }];
    order[root] = low[root] = counter++;
    stack.push(root);
    onStack[root] = true;
    while (work.length > 0) {
      const frame = work[work.length - 1]!;
      const out = edges[frame.node]!;
      if (frame.next < out.length) {
        const edge = out[frame.next++]!;
        if (!inside(edge)) continue;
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
        do { member = stack.pop()!; onStack[member] = false; component[member] = members.length; found.push(member); } while (member !== frame.node);
        members.push(found);
      }
    }
  }
  const enabled = (node: number, command: string) => edges[node]!.some(edge => edge.taking && edge.command === command);
  // Weak fairness of a command: a cycle that has it enabled in every state must also take it. A cycle through the whole component
  // takes and disables whatever any smaller cycle of it does, so the component is the one to ask.
  const witnesses = (index: number): { readonly edge?: Edge<Payload>; readonly node?: number }[] | undefined => {
    const found: { edge?: Edge<Payload>; node?: number }[] = [];
    for (const command of graph.fair) {
      const taken = members[index]!.flatMap(node => edges[node]!).find(edge => inside(edge) && component[edge.to] === index && edge.taking && edge.command === command);
      if (taken) { found.push({ edge: taken }); continue; }
      const disabled = members[index]!.find(node => !graph.unread[node] && !enabled(node, command));
      if (disabled === undefined) return undefined;
      found.push({ node: disabled });
    }
    return found;
  };
  const toward = new Array<Edge<Payload> | undefined>(count).fill(undefined);
  const reaching = new Array<boolean>(count).fill(false);
  const fairComponents = new Map<number, { edge?: Edge<Payload>; node?: number }[]>();
  const queue: number[] = [];
  members.forEach((nodes, index) => {
    const loops = nodes.some(node => edges[node]!.some(edge => inside(edge) && component[edge.to] === index));
    if (!loops) return;
    const found = witnesses(index);
    if (found === undefined) return;
    fairComponents.set(index, found);
    for (const node of nodes) { reaching[node] = true; queue.push(node); }
  });
  const reverse: Edge<Payload>[][] = Array.from({ length: count }, () => []);
  for (const out of edges) for (const edge of out) if (inside(edge)) reverse[edge.to]!.push(edge);
  for (let head = 0; head < queue.length; head++) {
    for (const edge of reverse[queue[head]!]!) {
      if (reaching[edge.from]) continue;
      reaching[edge.from] = true;
      toward[edge.from] = edge;
      queue.push(edge.from);
    }
  }
  const start = [...Array(count).keys()].find(node => graph.premise[node] && avoided[node] && reaching[node]);
  if (start === undefined) return undefined;
  const approach: Edge<Payload>[] = [];
  let entry = start;
  while (!fairComponents.has(component[entry]!)) {
    const edge = toward[entry]!;
    approach.push(edge);
    entry = edge.to;
  }
  const index = component[entry]!;
  const within = (from: number, to: number): Edge<Payload>[] => {
    if (from === to) return [];
    const reached = new Map<number, Edge<Payload>>();
    const line = [from];
    for (let head = 0; head < line.length && !reached.has(to); head++) {
      for (const edge of edges[line[head]!]!) {
        if (!inside(edge) || component[edge.to] !== index || edge.to === from || reached.has(edge.to)) continue;
        reached.set(edge.to, edge);
        line.push(edge.to);
      }
    }
    const path: Edge<Payload>[] = [];
    for (let node = to; node !== from; node = reached.get(node)!.from) path.unshift(reached.get(node)!);
    return path;
  };
  // One closed walk through the component that visits what each fair command is owed: an edge taking it, or a state where it is disabled.
  const first = members[index]!.flatMap(node => edges[node]!).find(edge => inside(edge) && component[edge.to] === index)!;
  const cycle: Edge<Payload>[] = [];
  let current = entry;
  for (const owed of [{ edge: first } as { edge?: Edge<Payload>; node?: number }, ...fairComponents.get(index)!]) {
    if (owed.edge) { cycle.push(...within(current, owed.edge.from), owed.edge); current = owed.edge.to; }
    else { cycle.push(...within(current, owed.node!)); current = owed.node!; }
  }
  cycle.push(...within(current, entry));
  return { start, approach, cycle };
}
