import { existsSync, readdirSync, readFileSync } from "node:fs";
import { dirname, relative, resolve } from "node:path";
import { describe, expect, it } from "vitest";
import { checkMachine, replayMachine } from "../src/verification.js";
import { orderSpec } from "../examples/start/order.model.js";
import { OrderService } from "../examples/start/order-service.js";
import "../examples/start/order.check.js";

const root = resolve(import.meta.dirname, "..");
const read = (path: string) => readFileSync(resolve(root, path), "utf8");
const guides = readdirSync(resolve(root, "docs/guide")).map(name => `docs/guide/${name}`);
const withoutCode = (text: string) => text.replace(/^```[\s\S]*?^```$/gm, "");
// As GitHub names a heading's anchor.
const anchorsOf = (path: string) => new Set([...withoutCode(read(path)).matchAll(/^#+ (.+)$/gm)].map(([, title]) => title!.toLowerCase().replace(/[^\p{L}\p{N}_\- ]/gu, "").replaceAll(" ", "-")));

describe("the README and the guides", () => {
  it.each(["README.md", "docs/development.md", ...guides])("links from %s to what is there", path => {
    for (const [link, to, anchor] of withoutCode(read(path)).matchAll(/\]\(([^)#:]*)(?:#([^)]*))?\)/g)) {
      const target = to === "" ? path : relative(root, resolve(root, dirname(path), to!));
      expect(existsSync(resolve(root, target)), `${path}: ${link}`).toBe(true);
      if (anchor !== undefined) expect([...anchorsOf(target)], `${path}: ${link}`).toContain(anchor);
    }
  });

  it("lists every guide in the README, which stays short enough to read", () => {
    for (const guide of guides) expect(read("README.md")).toContain(`(${guide})`);
    expect(read("README.md").length).toBeLessThan(12_000);
    expect(JSON.parse(read("package.json")).files).toContain("docs/guide");
  });

  it.each(["order.model.ts", "order.check.ts"])("shows examples/start/%s as it is", name => {
    const shown = read(`examples/start/${name}`).trim().replace("../../src/index.js", "@toiroakr/chisel/full").replace(/\.\.\/\.\.\/src\/(\w+)\.js/g, "@toiroakr/chisel/$1");
    expect(read("README.md")).toContain(shown);
  });

  it("says what the README says where the service forgets the refund", async () => {
    class Forgetful extends OrderService { override async cancel() { await super.cancel(); this.refunded = false; } }
    let service = new Forgetful();
    const report = await replayMachine(orderSpec, {
      reset: () => { service = new Forgetful(); }, run: command => service[command](), read: () => ({ status: service.status, refunded: service.refunded }),
    });
    expect(checkMachine(orderSpec).status).toBe("held");
    expect(read("README.md")).toContain(report.failure!.reason);
  });
});
