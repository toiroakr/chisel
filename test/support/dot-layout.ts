import { spawnSync } from "node:child_process";

export const dotAvailable = spawnSync("dot", ["-V"]).status === 0;

export interface Box { readonly what: string; readonly left: number; readonly right: number; readonly bottom: number; readonly top: number }

interface Draw { op: string; pt?: [number, number]; points?: [number, number][]; align?: string; width?: number; size?: number; text?: string }
interface JsonEdge { tail: number; head: number; _draw_?: Draw[]; _ldraw_?: Draw[] }
interface JsonObject { _gvid: number; name: string; pos?: string; width?: string; height?: string }

function bezier(points: readonly [number, number][]): [number, number][] {
  const sampled: [number, number][] = [];
  for (let at = 0; at + 3 < points.length; at += 3) {
    const [a, b, c, d] = [points[at]!, points[at + 1]!, points[at + 2]!, points[at + 3]!];
    for (let step = 0; step <= 24; step++) {
      const t = step / 24, u = 1 - t;
      sampled.push([u ** 3 * a[0] + 3 * u * u * t * b[0] + 3 * u * t * t * c[0] + t ** 3 * d[0], u ** 3 * a[1] + 3 * u * u * t * b[1] + 3 * u * t * t * c[1] + t ** 3 * d[1]]);
    }
  }
  return sampled;
}

// What Graphviz drew: the boxes of the nodes, each edge's line as sampled points, and the box of every line of text of each edge's label.
export function layoutOf(dot: string): { nodes: Box[]; edges: { line: [number, number][]; labels: Box[]; text: string }[] } {
  const run = spawnSync("dot", ["-Tjson"], { input: dot, encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
  if (run.status !== 0) throw new Error(`dot failed: ${run.stderr}`);
  const json = JSON.parse(run.stdout) as { objects?: JsonObject[]; edges?: JsonEdge[] };
  const objects = new Map((json.objects ?? []).map(object => [object._gvid, object]));
  const nodes: Box[] = (json.objects ?? []).filter(object => object.pos !== undefined && object.width !== undefined).map(object => {
    const [x, y] = object.pos!.split(",").map(Number) as [number, number];
    const width = Number(object.width) * 72, height = Number(object.height) * 72;
    return { what: object.name, left: x - width / 2, right: x + width / 2, bottom: y - height / 2, top: y + height / 2 };
  });
  const edges = (json.edges ?? []).map(edge => {
    const line = (edge._draw_ ?? []).filter(draw => draw.op === "b" || draw.op === "B").flatMap(draw => bezier(draw.points!));
    const labels: Box[] = [];
    let size = 12;
    const texts: string[] = [];
    for (const draw of edge._ldraw_ ?? []) {
      if (draw.op === "F") size = draw.size ?? size;
      if (draw.op !== "T") continue;
      const [x, y] = draw.pt!, width = draw.width!;
      const left = draw.align === "l" ? x : draw.align === "r" ? x - width : x - width / 2;
      texts.push(draw.text ?? "");
      labels.push({ what: `${objects.get(edge.tail)?.name}->${objects.get(edge.head)?.name}: ${draw.text}`, left, right: left + width, bottom: y - 0.25 * size, top: y + 0.8 * size });
    }
    return { line, labels, text: texts.join(" ") };
  });
  return { nodes, edges };
}

const inside = (box: Box, [x, y]: [number, number]): boolean => x > box.left && x < box.right && y > box.bottom && y < box.top;
const overlap = (a: Box, b: Box): boolean => a.left < b.right && a.right > b.left && a.bottom < b.top && a.top > b.bottom;

// Every way a line of a label is spoiled: struck by another arrow's line, laid over a box, or over another label.
export function labelProblems(dot: string): string[] {
  const { nodes, edges } = layoutOf(dot);
  const problems: string[] = [];
  edges.forEach((edge, at) => {
    for (const label of edge.labels) {
      edges.forEach((other, otherAt) => {
        if (otherAt !== at && other.line.some(point => inside(label, point))) problems.push(`${label.what} is struck by an arrow`);
        if (otherAt !== at) for (const side of other.labels) if (overlap(label, side)) problems.push(`${label.what} overlaps ${side.what}`);
      });
      for (const node of nodes) if (overlap(label, node)) problems.push(`${label.what} overlaps box ${node.what}`);
    }
  });
  return problems;
}
