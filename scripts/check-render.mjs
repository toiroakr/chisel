// usage: node scripts/check-render.mjs <diagram.mmd> [<diagram.mmd> ...]
// Renders each Mermaid file in headless Chrome and reports text that sticks out of the box that holds it and arrows whose line does not reach a box at both ends,
// the two defects Mermaid's own parser cannot see. Exit code 1 when any is found. Chrome comes from CHROME_PATH, else the usual install of the platform.
import { createRequire } from "node:module";
import { existsSync, readFileSync } from "node:fs";
import puppeteer from "puppeteer-core";

const require = createRequire(import.meta.url);
// MERMAID_JS points at another build, for example the 11.x one that mmdc ships, where the text of a `note right of` is drawn outside its box.
const mermaidJs = process.env.MERMAID_JS ?? require.resolve("mermaid/dist/mermaid.min.js");
const chrome = [process.env.CHROME_PATH, "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome", "/usr/bin/google-chrome", "/usr/bin/chromium"].find(path => path !== undefined && existsSync(path));
if (chrome === undefined) { console.error("no Chrome found: set CHROME_PATH"); process.exit(2); }

// The configuration the figures are drawn with, so a figure is checked as it will look; CHECK_RENDER_CONFIG points at another.
const config = JSON.parse(readFileSync(process.env.CHECK_RENDER_CONFIG ?? new URL("../skills/chisel-explain/mermaid.json", import.meta.url), "utf8"));

const files = process.argv.slice(2);
if (files.length === 0) { console.error("usage: node scripts/check-render.mjs <diagram.mmd> ..."); process.exit(2); }

const browser = await puppeteer.launch({ executablePath: chrome, args: ["--no-sandbox"] });
let bad = 0;
for (const file of files) {
  const page = await browser.newPage();
  await page.setContent("<html><body><div id='out'></div></body></html>");
  await page.addScriptTag({ path: mermaidJs });
  const text = readFileSync(file, "utf8");
  const problems = await page.evaluate(async (src, config) => {
    // eslint-disable-next-line no-undef
    mermaid.initialize({ startOnLoad: false, ...config });
    // eslint-disable-next-line no-undef
    const { svg } = await mermaid.render("chk", src);
    document.getElementById("out").innerHTML = svg;
    const root = document.querySelector("#out svg");
    const found = [];
    // the messages of a sequence diagram sit between the lifelines, in no box
    const sequence = root.getAttribute("aria-roledescription") === "sequence";
    const rects = [...root.querySelectorAll("rect")].map((r) => ({ r, b: r.getBoundingClientRect() })).filter((x) => x.b.width > 8 && x.b.height > 8);
    for (const t of root.querySelectorAll("text")) {
      const tb = t.getBoundingClientRect();
      if (tb.width === 0) continue;
      const cx = tb.left + tb.width / 2;
      const cy = tb.top + tb.height / 2;
      // the smallest rect whose centre area holds the text's centre is its box
      const holders = rects.filter((x) => cx >= x.b.left && cx <= x.b.right && cy >= x.b.top && cy <= x.b.bottom).sort((a, b) => a.b.width * a.b.height - b.b.width * b.b.height);
      const box = holders[0];
      if (!box) { if (!sequence && !t.closest(".edgeLabel, .label, .edgeLabels")) found.push(`text is outside every box: "${t.textContent.trim().slice(0, 60)}"`); continue; }
      const over = Math.max(box.b.left - tb.left, tb.right - box.b.right, box.b.top - tb.top, tb.bottom - box.b.bottom);
      if (over > 1.5) found.push(`text sticks out by ${Math.round(over)}px: "${t.textContent.trim().slice(0, 60)}"`);
    }
    // arrows: both ends of an edge path must touch some box
    for (const p of root.querySelectorAll("path.transition, .edgePaths path, path.flowchart-link")) {
      const len = p.getTotalLength?.();
      if (!len) continue;
      const ctm = p.getScreenCTM();
      const at = (d) => { const pt = p.getPointAtLength(d); const q = root.createSVGPoint(); q.x = pt.x; q.y = pt.y; return q.matrixTransform(ctm); };
      const touches = (pt) => rects.some((x) => pt.x >= x.b.left - 6 && pt.x <= x.b.right + 6 && pt.y >= x.b.top - 6 && pt.y <= x.b.bottom + 6) || [...root.querySelectorAll("circle")].some((c) => { const b = c.getBoundingClientRect(); return pt.x >= b.left - 6 && pt.x <= b.right + 6 && pt.y >= b.top - 6 && pt.y <= b.bottom + 6; });
      const a = at(0), b = at(len);
      if (!touches(a) || !touches(b)) found.push(`an arrow does not reach a box at ${!touches(a) ? "its start" : "its end"}`);
    }
    return found;
  }, text, config);
  console.log(`${file}: ${problems.length === 0 ? "ok" : problems.length + " problem(s)"}`);
  for (const p of problems) console.log("  - " + p);
  bad += problems.length;
  await page.close();
}
await browser.close();
process.exit(bad > 0 ? 1 : 0);
