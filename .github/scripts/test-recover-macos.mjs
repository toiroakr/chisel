import { strict as assert } from "node:assert";
import { test } from "node:test";
import { recover, scan } from "./recover-macos.mjs";

function fixture() {
  const repository = { full_name: "toiroakr/chisel" };
  const run = { id: 123, workflow_id: 1, path: ".github/workflows/check.yml", repository,
    head_repository: repository, head_sha: "a".repeat(40), head_branch: "main", event: "push",
    run_attempt: 1, status: "completed", conclusion: "failure" };
  const job = { run_id: run.id, head_sha: run.head_sha, status: "completed", run_attempt: 1 };
  const arm = { ...job, name: "Native Manyan and Z3 (macos-26)", id: 456,
    labels: ["macos-26"], conclusion: "cancelled", steps: [], runner_id: 0, runner_name: "",
    created_at: "2026-12-24T09:01:02Z", completed_at: "2026-12-24T09:16:06Z" };
  const check = { ...job, id: 455, name: "check", conclusion: "failure" };
  const result = { total_count: 2, jobs: [arm, check] };
  const pull = { state: "open", base: { ref: "main" },
    head: { repo: repository, ref: "feature/x", sha: run.head_sha } };
  const posts = [], calls = [];
  const annotations = [{ annotation_level: "failure",
    message: "The job was not acquired by Runner of type hosted even after multiple attempts" }];
  const f = { run, arm, check, result, pull, posts, main: run.head_sha, after: run, calls, annotations,
    intelAnnotations: annotations };
  const api = async (path, method) => {
    calls.push(path);
    if (method === "POST") return posts.push(path);
    if (path === "actions/workflows/check.yml") return { id: 1 };
    if (path === "actions/runs/123") return calls.length === 1 ? run : f.after;
    if (path === "branches/main") return { commit: { sha: f.main } };
    if (path === "pulls?state=open&base=main&head=toiroakr%3Afeature%2Fx") return [pull];
    if (path === "actions/runs/123/attempts/" + run.run_attempt + "/jobs?per_page=100") return result;
    if (path === "actions/runs/123/attempts/1/jobs?per_page=100") return f.previous;
    if (path === "actions/runs/123/attempts/2/jobs?per_page=100") return f.intermediate;
    if (path === "check-runs/456/annotations?per_page=100") return f.annotations;
    if (path === "check-runs/457/annotations?per_page=100") return f.intelAnnotations;
    if (path === "check-runs/459/annotations?per_page=100") return f.retryIntelAnnotations;
    assert.fail(path);
  };
  f.api = api;
  f.execute = () => recover({ ...run }, api, () => {});
  return f;
}

test("retry the isolated job, including the historical label, on current main or PR", async () => {
  for (const pr of [false, true]) {
    const f = fixture();
    if (pr) {
      Object.assign(f.run, { event: "pull_request", head_branch: "feature/x" });
      Object.assign(f.arm, { labels: ["macos-15"], name: "Native Manyan and Z3 (macos-15)" });
    }
    await f.execute();
    assert.deepEqual(f.posts, ["actions/jobs/456/rerun"]);
  }
});

test("ignore cancelled workflow, other failures, assigned jobs and ambiguous or stale data", async () => {
  for (const change of [
    f => f.run.conclusion = "cancelled",
    f => f.run.conclusion = "success",
    f => f.run.path = ".github/workflows/other.yml",
    f => f.run.event = "workflow_dispatch",
    f => f.run.head_repository = { full_name: "fork/chisel" },
    f => f.main = "b".repeat(40),
    f => { Object.assign(f.run, { event: "pull_request", head_branch: "feature/x" }); f.pull.state = "closed"; },
    f => { Object.assign(f.run, { event: "pull_request", head_branch: "feature/x" }); f.pull.head.sha = "b".repeat(40); },
    f => f.after = { ...f.run, run_attempt: 2 },
    f => f.after = { ...f.run, status: "in_progress" },
    f => f.arm.conclusion = "failure",
    f => f.arm.runner_id = 42,
    f => f.arm.runner_name = "Mac",
    f => f.arm.labels = ["macos-15-intel"],
    f => f.arm.steps = [{}],
    f => f.annotations = [],
    f => delete f.arm.steps,
    f => f.arm.completed_at = f.arm.created_at,
    f => f.arm.run_attempt = 2,
    f => f.result.total_count++,
    f => { f.result.total_count++; f.result.jobs.push({ ...f.arm, conclusion: "failure" }); },
  ]) {
    const f = fixture();
    change(f);
    await f.execute();
    assert.deepEqual(f.posts, [], change.toString());
  }
});

function pairedFixture() {
  const f = fixture();
  f.intel = { ...f.arm, id: 457, labels: ["macos-15-intel"],
    name: "Native Manyan and Z3 (macos-15-intel)" };
  f.result.jobs.push(f.intel);
  f.result.total_count++;
  return f;
}

test("retry only Intel first when both macOS jobs have confirmed queue expiries", async () => {
  const f = pairedFixture();
  await f.execute();
  assert.deepEqual(f.posts, ["actions/jobs/457/rerun"]);
});

test("reject a lone Intel expiry or a pair with missing evidence or another failure", async () => {
  for (const change of [
    f => f.arm.conclusion = "success",
    f => f.arm.labels = undefined,
    f => f.intelAnnotations = [],
    f => f.intel.runner_id = 42,
    f => f.intel.created_at = f.intel.completed_at,
    f => f.intel.id = f.arm.id,
    f => f.intel.conclusion = "failure",
    f => f.run.conclusion = "cancelled",
  ]) {
    const f = pairedFixture();
    change(f);
    await f.execute();
    assert.deepEqual(f.posts, [], change.toString());
  }
});

function inheritedFixture() {
  const f = pairedFixture();
  f.previous = { total_count: f.result.total_count, jobs: f.result.jobs.map(job => ({ ...job })) };
  Object.assign(f.run, { run_attempt: 2, conclusion: "cancelled" });
  for (const job of f.result.jobs) job.run_attempt = 2;
  const created = "2026-12-24T10:00:00Z";
  Object.assign(f.arm, { id: 458, runner_id: null, runner_name: null, created_at: created, started_at: created });
  Object.assign(f.intel, { id: 459, runner_id: 18, steps: [{ name: "Set up job" }], conclusion: "success",
    created_at: created,
    started_at: "2026-12-24T10:00:10Z", completed_at: "2026-12-24T10:02:10Z" });
  Object.assign(f.check, { id: 460, runner_id: 19, steps: [{ conclusion: "failure" }],
    started_at: "2026-12-24T10:02:15Z", completed_at: "2026-12-24T10:02:18Z" });
  return f;
}

test("retry the current ARM64 job ID after Intel passes and GitHub carries over a proven expiry", async () => {
  for (const conclusion of ["cancelled", "failure"]) {
    const f = inheritedFixture();
    f.run.conclusion = conclusion;
    const api = (path, method) => path.startsWith("actions/workflows/check.yml/runs?")
      ? { total_count: 1, workflow_runs: [f.run] } : f.api(path, method);
    await scan(api, () => {});
    assert.deepEqual(f.posts, ["actions/jobs/458/rerun"]);
    assert.ok(f.calls.includes("check-runs/456/annotations?per_page=100"));
    assert.ok(!f.calls.includes("check-runs/458/annotations?per_page=100"));
  }
});

test("retry Intel again only with both proven expiries and budget for ARM64", async () => {
  for (const annotation of [false, true]) {
    const f = inheritedFixture();
    Object.assign(f.intel, { conclusion: "cancelled", runner_id: 0, runner_name: "", steps: [],
      completed_at: "2026-12-24T10:15:10Z" });
    Object.assign(f.check, { started_at: "2026-12-24T10:15:11Z", completed_at: "2026-12-24T10:15:12Z" });
    f.retryIntelAnnotations = annotation ? f.annotations : [];
    await f.execute();
    assert.deepEqual(f.posts, annotation ? ["actions/jobs/459/rerun"] : []);

    f.intermediate = { total_count: f.result.total_count, jobs: f.result.jobs.map(job => ({ ...job })) };
    f.posts.length = 0;
    f.run.run_attempt = 3;
    for (const job of f.result.jobs) job.run_attempt = 3;
    Object.assign(f.arm, { id: 461, created_at: "2026-12-24T10:30:00Z", started_at: "2026-12-24T10:30:00Z" });
    Object.assign(f.intel, { id: 462, conclusion: "success", runner_id: 18, steps: [{}],
      created_at: "2026-12-24T10:30:00Z", started_at: "2026-12-24T10:30:02Z", completed_at: "2026-12-24T10:32:00Z" });
    Object.assign(f.check, { id: 463, started_at: "2026-12-24T10:32:02Z", completed_at: "2026-12-24T10:32:03Z" });
    await f.execute();
    assert.deepEqual(f.posts, annotation ? ["actions/jobs/461/rerun"] : []);

    f.posts.length = 0;
    f.intermediate.jobs.find(job => job.id === 459).id = 457;
    await f.execute();
    assert.deepEqual(f.posts, []);
  }
});

test("do not reuse an earlier job ID for an Intel retry", async () => {
  for (const id of [456, 457]) {
    const f = inheritedFixture();
    Object.assign(f.intel, { id, conclusion: "cancelled", runner_id: 0, runner_name: "", steps: [],
      completed_at: "2026-12-24T10:15:10Z" });
    Object.assign(f.check, { started_at: "2026-12-24T10:15:11Z", completed_at: "2026-12-24T10:15:12Z" });
    await f.execute();
    assert.deepEqual(f.posts, []);
  }
});

test("do not treat a workflow cancellation as an inherited ARM64 expiry without matching history", async () => {
  for (const change of [
    f => f.check.conclusion = "cancelled",
    f => f.check.runner_id = null,
    f => f.check.steps = [],
    f => f.check.started_at = f.intel.started_at,
    f => f.check.completed_at = f.intel.started_at,
    f => f.arm.runner_id = 0,
    f => f.arm.started_at = undefined,
    f => f.arm.id = 456,
    f => f.arm.id = f.intel.id,
    f => f.intel.steps = [],
    f => f.previous.jobs[0].completed_at = "2026-12-24T09:16:10Z",
    f => f.previous.jobs[0].head_sha = "b".repeat(40),
    f => f.previous.jobs[0].runner_name = "Mac",
    f => f.previous.jobs.find(job => job.id === 457).conclusion = "success",
    f => f.annotations = [],
    f => f.after = { ...f.run, run_attempt: 3 },
  ]) {
    const f = inheritedFixture();
    change(f);
    await f.execute();
    assert.deepEqual(f.posts, [], change.toString());
  }
});

test("signal exhaustion without posting", async () => {
  for (const [f, attempt] of [[fixture(), 5], [pairedFixture(), 4]]) {
    f.run.run_attempt = attempt;
    for (const job of f.result.jobs) job.run_attempt = attempt;
    await assert.rejects(f.execute(), /Retry limit/);
    assert.deepEqual(f.posts, []);
  }
});

test("a newer run prevents stale recovery and a successful retry is reported", async () => {
  const { run } = fixture();
  const logs = [];
  const api = async path => {
    assert.match(path, /^actions\/workflows\/check\.yml\/runs\?/);
    return { total_count: 3, workflow_runs: [
      { ...run, run_number: 3 },
      { ...run, run_number: 4, id: 125, conclusion: "success", run_attempt: 2 },
      { ...run, run_number: 5, head_repository: null, id: 126 },
    ] };
  };
  await scan(api, line => logs.push(line));
  assert.deepEqual(logs, ["Run 125 aggregate passed on attempt 2."]);
});

test("fail before talking to individual runs when GitHub truncates the window", async () => {
  const calls = [];
  const api = async path => {
    calls.push(path);
    return { total_count: 101, workflow_runs: [fixture().run] };
  };
  await assert.rejects(scan(api, () => {}), /truncated/);
  assert.equal(calls.length, 1);
});

const disconnected = () => new TypeError("fetch failed", { cause: { code: "UND_ERR_SOCKET" } });

test("a disconnected preflight restarts from the original attempt and never repeats a POST", async () => {
  for (const changed of [false, true]) {
    const f = fixture();
    let interrupted = false;
    const delays = [];
    await recover({ ...f.run }, async (path, method) => {
      if (path === "branches/main" && !interrupted) {
        interrupted = true;
        if (changed) f.after = { ...f.run, run_attempt: f.run.run_attempt + 1 };
        throw disconnected();
      }
      return f.api(path, method);
    }, () => {}, ms => delays.push(ms));
    assert.deepEqual(delays, [1000]);
    assert.equal(f.calls.filter(p => p === "actions/runs/123").length, changed ? 3 : 4);
    assert.deepEqual(f.posts, changed ? [] : ["actions/jobs/456/rerun"]);
  }
});

test("a dropped rerun response is never retried", async () => {
  const f = fixture();
  await assert.rejects(recover(f.run, async (path, method) => {
    const result = await f.api(path, method);
    if (method === "POST") throw disconnected();
    return result;
  }, () => {}, () => assert.fail("retried a write")), /fetch failed/);
  assert.deepEqual(f.posts, ["actions/jobs/456/rerun"]);
});

test("only transient reads receive a bounded backoff", async () => {
  for (const [error, expected] of [[disconnected(), [1000, 2000]], [new SyntaxError(), []],
    [Object.assign(Error(), { status: 503 }), [1000, 2000]], [Object.assign(Error(), { status: 403 }), []]]) {
    const delays = [];
    await assert.rejects(recover(fixture().run, async () => { throw error; },
      () => {}, ms => delays.push(ms)), err => err === error);
    assert.deepEqual(delays, expected);
  }
});

function firstPage(run) {
  return [run, ...Array.from({ length: 99 }, (_, i) => ({ id: 1000 + i, head_repository: null }))];
}

test("a delayed scan considers the second page and suppresses superseded failures across pages", async () => {
  for (const superseded of [false, true]) {
    const f = fixture();
    const pages = [];
    const api = async (path, method) => {
      if (!path.includes("/runs?")) return f.api(path, method);
      const query = new URLSearchParams(path.split("?")[1]);
      assert.equal(query.get("created"), ">=2026-12-24T00:00:00.000Z");
      const page = Number(query.get("page"));
      pages.push(page);
      const newer = { ...f.run, run_number: 20, id: 999, status: "queued" };
      if (!superseded) newer.head_sha = "b".repeat(40);
      return { total_count: 101, workflow_runs: page === 1
        ? firstPage(newer) : [{ ...f.run, run_number: 10 }] };
    };
    await scan(api, () => {}, Date.parse("2026-12-24T12:00:00Z"));
    assert.deepEqual(pages, [1, 2]);
    assert.deepEqual(f.posts, superseded ? [] : ["actions/jobs/456/rerun"]);
  }
});

test("a changed count, repeated run, missing last page or capped search prevents all retries", async () => {
  for (const last of [
    { total_count: 102, workflow_runs: [{ id: 20 }, { id: 21 }] },
    { total_count: 101, workflow_runs: [{ id: 1002 }] },
    { total_count: 101, workflow_runs: [] },
    { total_count: 1001, workflow_runs: firstPage(fixture().run) },
  ]) {
    const f = fixture();
    const api = async path => {
      assert.match(path, /^actions\/workflows\/check\.yml\/runs\?/);
      if (last.total_count === 1001 || path.endsWith("&page=2")) return last;
      return { total_count: 101, workflow_runs: firstPage(f.run) };
    };
    await assert.rejects(scan(api, () => {}), /truncated|inconsistent/);
    assert.deepEqual(f.posts, []);
  }
});

test("a stale head avoids individual run reads and a moving head still prevents a retry", async () => {
  for (const initiallyCurrent of [false, true]) {
    const f = fixture();
    let reads = 0;
    const api = async (path, method) => {
      if (path.includes("/runs?")) return { total_count: 1, workflow_runs: [f.run] };
      if (path === "branches/main") {
        reads++;
        return { commit: { sha: initiallyCurrent && reads === 1 ? f.run.head_sha : "b".repeat(40) } };
      }
      return f.api(path, method);
    };
    await scan(api, () => {});
    assert.equal(reads, initiallyCurrent ? 2 : 1);
    if (!initiallyCurrent) assert.deepEqual(f.calls, []);
    assert.deepEqual(f.posts, []);
  }
});
