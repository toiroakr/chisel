// Runs inside the rendered page. Mermaid 12 uses SVG marker-end references;
// Mermaid 13 writes each arrowhead as a separate path beside its edge stroke.
export function checkArrowConnections(root) {
  const found = [];
  const rects = [...root.querySelectorAll("rect")].map(r => r.getBoundingClientRect()).filter(b => b.width > 8 && b.height > 8);
  const circles = [...root.querySelectorAll("circle")].map(c => c.getBoundingClientRect());
  const touches = pt => [...rects, ...circles].some(b => pt.x >= b.left - 6 && pt.x <= b.right + 6 && pt.y >= b.top - 6 && pt.y <= b.bottom + 6);
  const at = (path, d) => {
    const pt = path.getPointAtLength(d);
    const q = root.createSVGPoint();
    q.x = pt.x;
    q.y = pt.y;
    return q.matrixTransform(path.getScreenCTM());
  };
  const explicitMarker = p => p.matches("path.marker") && p.parentElement.matches("g.edge, g.transition");
  const distance = (a, b) => Math.hypot(a.x - b.x, a.y - b.y);
  // Include the actual marker outline and filled interior, not a bigger tolerance
  // for bare strokes. Sampling the outline also handles open stroke-only markers.
  const markerGeometry = marker => {
    const len = marker.getTotalLength();
    const matrix = marker.getScreenCTM();
    const scale = Math.max(Math.hypot(matrix.a, matrix.b), Math.hypot(matrix.c, matrix.d));
    const count = Math.max(1, Math.ceil(len * scale));
    const outline = Array.from({ length: count + 1 }, (_, i) => at(marker, len * i / count));
    return {
      touchesBox: outline.some(touches),
      joins: pt => {
        const local = pt.matrixTransform(matrix.inverse());
        return (getComputedStyle(marker).fill !== "none" && marker.isPointInFill(local)) ||
          outline.some(q => distance(pt, q) <= 1.5);
      },
    };
  };
  for (const p of root.querySelectorAll("path.transition, .edgePaths path, path.flowchart-link")) {
    if (explicitMarker(p)) continue;
    const len = p.getTotalLength?.();
    if (!len) continue;
    const a = at(p, 0), b = at(p, len);
    const markers = [...p.parentElement.querySelectorAll(":scope > path.marker")].filter(explicitMarker).map(markerGeometry);
    // Each separate marker must actually join this stroke and reach a node.
    if (markers.some(m => !m.touchesBox || (!m.joins(a) && !m.joins(b)))) {
      found.push("an arrowhead is disconnected from its stroke or box");
    }
    const reaches = pt => touches(pt) || markers.some(m => m.touchesBox && m.joins(pt));
    if (!reaches(a) || !reaches(b)) found.push(`an arrow does not reach a box at ${!reaches(a) ? "its start" : "its end"}`);
  }
  return found;
}
