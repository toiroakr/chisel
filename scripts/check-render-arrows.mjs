// Runs inside the rendered page. Mermaid 12 uses SVG marker-end references;
// Mermaid 13 writes each arrowhead as a separate path beside its edge stroke.
export function checkArrowConnections(root) {
  const found = [];
  const explicitMarker = p => p.matches("path.marker, circle.marker") && p.parentElement.matches("g.edge, g.transition");
  const cardinalityMarker = p => p.closest("g.marker")?.parentElement.matches("g.edge.relationshipLine");
  const rects = [...root.querySelectorAll("rect")].map(r => r.getBoundingClientRect()).filter(b => b.width > 8 && b.height > 8);
  const circles = [...root.querySelectorAll("circle")].filter(c => !explicitMarker(c) && !cardinalityMarker(c)).map(c => c.getBoundingClientRect());
  // A decision diamond is a polygon, not a rectangle. Use its actual edges
  // in screen coordinates rather than accepting empty bounding-box corners.
  const polygons = [...root.querySelectorAll("g.node polygon")].map(p => {
    const matrix = p.getScreenCTM();
    const inverse = matrix.inverse();
    const vertices = Array.from(p.points, q => q.matrixTransform(matrix));
    return (pt, margin) => {
      if (p.isPointInFill(pt.matrixTransform(inverse))) return true;
      return vertices.some((a, i) => {
        const b = vertices[(i + 1) % vertices.length];
        const dx = b.x - a.x, dy = b.y - a.y;
        const t = Math.max(0, Math.min(1, ((pt.x - a.x) * dx + (pt.y - a.y) * dy) / (dx * dx + dy * dy || 1)));
        return Math.hypot(pt.x - a.x - t * dx, pt.y - a.y - t * dy) <= margin;
      });
    };
  });
  const boxes = [...[...rects, ...circles].map(b => (pt, margin) =>
    pt.x >= b.left - margin && pt.x <= b.right + margin &&
    pt.y >= b.top - margin && pt.y <= b.bottom + margin), ...polygons];
  const inBox = (pt, b, margin) => b(pt, margin);
  const touches = pt => boxes.some(b => inBox(pt, b, 6));
  const at = (path, d) => {
    const pt = path.getPointAtLength(d);
    const q = root.createSVGPoint();
    q.x = pt.x;
    q.y = pt.y;
    return q.matrixTransform(path.getScreenCTM());
  };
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
      contactBoxes: boxes.flatMap((b, i) => outline.some(pt => inBox(pt, b, 1.5)) ? [i] : []),
      joins: pt => {
        const local = pt.matrixTransform(matrix.inverse());
        return (getComputedStyle(marker).fill !== "none" && marker.isPointInFill(local)) ||
          outline.some(q => distance(pt, q) <= 1.5);
      },
    };
  };
  for (const p of root.querySelectorAll("path.transition, .edgePaths path, path.flowchart-link")) {
    // ER cardinality bars/circles are grouped decorations, not edge strokes.
    // The relationship stroke itself must still reach the two entities.
    if (explicitMarker(p) || cardinalityMarker(p)) continue;
    const len = p.getTotalLength?.();
    const markers = [...p.parentElement.querySelectorAll(":scope > path.marker, :scope > circle.marker")].filter(explicitMarker).map(markerGeometry);
    if (len === undefined || (len === 0 && markers.length === 0)) continue;
    const a = at(p, 0), b = at(p, len);
    // Each separate marker must actually join this stroke and reach a node.
    const distinctEndpoints = markers.some((m, i) =>
      m.joins(a) && markers.some((other, j) => i !== j && other.joins(b)));
    // Very short double-ended edges can have a zero-length stroke because the
    // marker tips consume the gap. Their actual contact boxes must be distinct.
    const distinctBoxes = markers.some((m, i) => m.contactBoxes.some(box =>
      markers.some((other, j) => i !== j && other.contactBoxes.some(otherBox => otherBox !== box))));
    if (markers.some(m => !m.touchesBox || (!m.joins(a) && !m.joins(b))) ||
        (markers.length > 1 && (!distinctEndpoints || (len === 0 && !distinctBoxes)))) {
      found.push("an arrowhead is disconnected from its stroke or box");
    }
    const reaches = pt => touches(pt) || markers.some(m => m.touchesBox && m.joins(pt));
    if (!reaches(a) || !reaches(b)) found.push(`an arrow does not reach a box at ${!reaches(a) ? "its start" : "its end"}`);
  }
  return found;
}
