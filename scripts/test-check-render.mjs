// Run with CHROME_PATH=/path/to/chrome node --import tsx --test scripts/test-check-render.mjs
// These tests measure rendered SVG in Chrome rather than mocking DOM geometry.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { test } from "node:test";
import puppeteer from "puppeteer-core";
import * as c from "../src/index.ts";
import * as v from "../src/verification.ts";
import { implementation } from "../examples/verified.spec.ts";
import { checkArrowConnections } from "./check-render-arrows.mjs";

const require = createRequire(import.meta.url);
const mermaidJs = require.resolve("mermaid/dist/mermaid.min.js");
const config = JSON.parse(readFileSync(new URL("../skills/chisel-explain/mermaid.json", import.meta.url), "utf8"));

test("rendered Mermaid 13 arrows reach their nodes and a separated marker or stroke is rejected", async () => {
  assert.ok(process.env.CHROME_PATH, "set CHROME_PATH to a real Chrome executable");
  const browser = await puppeteer.launch({ executablePath: process.env.CHROME_PATH, args: ["--no-sandbox"] });
  try {
    const page = await browser.newPage();
    await page.setContent("<html><body><div id='out'></div></body></html>");
    await page.addScriptTag({ path: mermaidJs });
    const render = async src => {
      await page.evaluate(async (source, options) => {
        mermaid.initialize({ startOnLoad: false, ...options });
        const { svg } = await mermaid.render("chk", source);
        document.querySelector("#out").innerHTML = svg;
      }, src, config);
    };
    const problems = async () => page.evaluate(checkArrowConnections, await page.$("#out svg"));
    for (const src of [
      "flowchart TD\nA[Ready] --> B[Done]",
      "flowchart LR\nA[Ready] <--> B[Done]",
      "flowchart LR\nA[Ready] --o B[Done]",
      "flowchart TD\nA([Ready]) --> B{Decision}\nB -->|yes| C[Done]\nB -->|no| D[Wait]",
    ]) {
      await render(src);
      assert.ok(await page.$(".edgePaths g > path.marker, .edgePaths g > circle.marker"), "exercise explicit markers");
      assert.deepEqual(await problems(), []);
    }
    // Exercise actual Chisel Mermaid exports, not its Graphviz state diagrams.
    const flow = v.diagramFlow(implementation);
    const Child = c.data("Child", c.object({ id: c.string() }));
    const data = v.diagramData({ Parent: c.object({ child: Child }), Child });
    const trace = v.diagramTrace({ start: { ready: true }, reason: "example",
      steps: [{ command: "run", before: { ready: true }, after: { ready: false },
        performed: [{ name: "effect", outcome: "failed" }] }] });
    for (const diagram of [flow, data, trace]) {
      assert.equal(diagram.status, "drawn");
      await render(diagram.text);
      assert.ok(await page.$("#out svg"));
      if (diagram === flow) assert.ok(await page.$("g.node polygon"), "generated decision geometry");
      assert.deepEqual(await problems(), [], diagram.text);
    }
    await render(data.text);
    assert.ok(await page.$("g.relationshipLine > g.marker > path"), "exercise ER cardinality glyphs");
    await page.evaluate(() => document.querySelector("g.relationshipLine > path").setAttribute("transform", "translate(150, 0)"));
    assert.notEqual((await problems()).length, 0, "disconnected ER relationship stroke");
    // The checker verifies connectivity, not the intended arrow type: removing
    // a marker alone can leave a connected undirected stroke.
    for (const mutation of ["move marker", "move stroke"]) {
      await render("flowchart TD\nA[Ready] --> B[Done]");
      await page.evaluate(mode => {
        const edge = document.querySelector(".edgePaths g.edge");
        const marker = edge.querySelector("path.marker");
        if (mode === "move marker") marker.setAttribute("transform", "translate(0, 20)");
        else edge.querySelector("path:not(.marker)").setAttribute("transform", "translate(20, 0)");
      }, mutation);
      assert.notEqual((await problems()).length, 0, mutation);
    }
    await render("flowchart LR\nA[Ready] <--> B[Done]");
    await page.evaluate(() => {
      const edge = document.querySelector(".edgePaths g.edge");
      const [a, b] = edge.querySelectorAll("path.marker");
      b.setAttribute("d", a.getAttribute("d"));
    });
    assert.notEqual((await problems()).length, 0, "both arrowheads moved to one endpoint");

    await render("flowchart LR\nA[Ready] --o B[Done]");
    assert.ok(await page.$(".edgePaths g > circle.marker"), "exercise circle arrowhead");
    await page.evaluate(() => document.querySelector(".edgePaths g > circle.marker").setAttribute("transform", "translate(30, 30)"));
    assert.notEqual((await problems()).length, 0, "circle marker moved off its edge");
    // A bounding-box corner is outside a decision diamond even though it is
    // inside its bounding rectangle.
    await page.setContent('<svg width="220" height="220"><rect x="0" y="0" width="20" height="20"/><g class="node"><polygon points="100,50 150,100 100,150 50,100"/></g><g class="edgePaths"><path d="M20,20 L55,55"/></g></svg>');
    assert.notEqual((await page.evaluate(checkArrowConnections, await page.$("svg"))).length, 0);
    // A legacy SVG marker reference still follows the original endpoint rule.
    await page.setContent('<svg width="200" height="150"><defs><marker id="tip" markerWidth="8" markerHeight="8" refX="8" refY="4" orient="auto"><path d="M0,0 L8,4 L0,8 Z"/></marker></defs><rect x="20" y="10" width="40" height="20"/><rect x="20" y="100" width="40" height="20"/><g class="edgePaths"><path class="flowchart-link" d="M40,30 L40,100" marker-end="url(#tip)"/></g></svg>');
    assert.deepEqual(await page.evaluate(checkArrowConnections, await page.$("svg")), []);
    await page.evaluate(() => document.querySelector(".edgePaths path").setAttribute("d", "M40,30 L40,70"));
    assert.notEqual((await page.evaluate(checkArrowConnections, await page.$("svg"))).length, 0);
  } finally {
    await browser.close();
  }
});
