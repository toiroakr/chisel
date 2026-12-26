import { appendFileSync } from "node:fs";
import { setTimeout as delay } from "node:timers/promises";
import { pathToFileURL } from "node:url";

const repo = "toiroakr/chisel";
const maxAttempts = 5;
const isId = n => Number.isSafeInteger(n) && n > 0;
const elapsed = (start, end) => (Date.parse(end) - Date.parse(start)) / 1000;

function eligible(run, trigger, workflowId) {
  return isId(workflowId) && run.workflow_id === workflowId &&
    run.path === ".github/workflows/check.yml" &&
    run.repository?.full_name === repo && run.head_repository?.full_name === repo &&
    run.id === trigger.id && run.run_attempt === trigger.run_attempt &&
    run.head_sha === trigger.head_sha && /^[a-f0-9]{40}$/.test(run.head_sha) &&
    run.status === "completed" && run.conclusion === "failure" &&
    isId(run.run_attempt) && !!run.head_branch &&
    (run.event === "pull_request" || (run.event === "push" && run.head_branch === "main"));
}

async function current(run, api) {
  if (run.event === "push")
    return (await api("branches/main")).commit.sha === run.head_sha;
  const head = encodeURIComponent("toiroakr:" + run.head_branch);
  const pulls = await api("pulls?state=open&base=main&head=" + head);
  return pulls.length === 1 && pulls[0].state === "open" &&
    pulls[0].head.repo?.full_name === repo && pulls[0].head.ref === run.head_branch &&
    pulls[0].head.sha === run.head_sha && pulls[0].base.ref === "main";
}

// Only a completed failed run with the observed queue-expiry signature.
// In particular, a cancelled *workflow* or a started test is never retried.
export function stranded(run, { jobs, total_count }) {
  if (!Array.isArray(jobs) || jobs.length !== total_count ||
      jobs.some(j => j.status !== "completed" || j.run_id !== run.id ||
        j.head_sha !== run.head_sha || j.run_attempt !== run.run_attempt)) return;
  const bad = jobs.filter(j => !["success", "skipped"].includes(j.conclusion));
  if (bad.length !== 2 || !bad.some(j => j.name === "check" && j.conclusion === "failure")) return;
  const job = bad.find(j => j.conclusion === "cancelled");
  if (!job || !isId(job.id) || job.labels?.length !== 1 ||
      !["macos-15", "macos-26"].includes(job.labels[0]) ||
      job.name !== "Native Manyan and Z3 (" + job.labels[0] + ")" ||
      job.runner_id !== 0 || job.runner_name !== "" ||
      !Array.isArray(job.steps) || job.steps.length !== 0 ||
      !(elapsed(job.created_at, job.completed_at) >= 840)) return;
  return job;
}

async function retryRead(read, log, pause = delay) {
  for (let attempt = 0; ; attempt++) {
    try {
      return await read();
    } catch (error) {
      const transient = ["UND_ERR_SOCKET", "ECONNRESET", "ETIMEDOUT", "EAI_AGAIN"].includes(error?.cause?.code) ||
        error?.name === "TimeoutError" || [502, 503, 504].includes(error?.status);
      if (!transient || attempt >= 2) throw error;
      const ms = 1000 * 2 ** attempt;
      log("Transient GitHub read failure. Rechecking in " + ms + " ms.");
      await pause(ms);
    }
  }
}

async function inspect(trigger, api, log) {
  if (!isId(trigger.id)) throw Error("Invalid run ID");
  const path = "actions/runs/" + trigger.id;
  const run = await api(path);
  if (run.run_attempt !== trigger.run_attempt || run.status !== "completed")
    return void log("Superseded or active attempt.");
  log("Run " + run.id + ", attempt " + run.run_attempt + ": " + run.conclusion);
  if (run.conclusion !== "failure") return;
  const workflow = await api("actions/workflows/check.yml");
  if (!eligible(run, trigger, workflow.id)) return void log("Out of scope.");
  const result = await api(path + "/attempts/" + run.run_attempt + "/jobs?per_page=100");
  const job = stranded(run, result);
  if (!job) return void log("No isolated ARM64 queue expiry.");
  const annotations = await api("check-runs/" + job.id + "/annotations?per_page=100");
  if (!annotations.some(annotation => annotation.annotation_level === "failure" &&
      annotation.message === "The job was not acquired by Runner of type hosted even after multiple attempts"))
    return void log("No hosted runner acquisition failure annotation.");
  log("Unassigned for " + elapsed(job.created_at, job.completed_at) + "s. No test steps started.");
  if (!eligible(await api(path), trigger, workflow.id) || !await current(run, api))
    return void log("Ref or attempt changed.");
  if (run.run_attempt >= maxAttempts)
    throw Error("Retry limit reached. Inspect the queue and follow docs/native-ci.md.");
  return job;
}

export async function recover(trigger, api, log, pause) {
  const job = await retryRead(() => inspect(trigger, api, log), log, pause);
  if (!job) return;
  await api("actions/jobs/" + job.id + "/rerun", "POST");
  log("Requested job " + job.id + " and its dependents. Check the next attempt for the result.");
}

async function recentRuns(api, log, now) {
  const since = new Date(now - 12 * 3600_000).toISOString();
  const path = "actions/workflows/check.yml/runs?per_page=100&created=" + encodeURIComponent(">=" + since);
  const runs = new Map();
  let total;
  for (let page = 1; ; page++) {
    const result = await retryRead(() => api(path + "&page=" + page), log);
    total ??= result.total_count;
    if (!Number.isSafeInteger(total) || total < 0 || total > 1000 || total !== result.total_count ||
        !Array.isArray(result.workflow_runs) || result.workflow_runs.length !== Math.min(100, total - runs.size))
      throw Error("GitHub truncated or changed the check run list; no retries were requested.");
    for (const run of result.workflow_runs) {
      if (!isId(run.id) || runs.has(run.id))
        throw Error("GitHub returned inconsistent check IDs; no retries were requested.");
      runs.set(run.id, run);
    }
    if (runs.size === total) return [...runs.values()];
  }
}

export async function scan(api, log, now = Date.now()) {
  const runs = await recentRuns(api, log, now);
  const seen = new Set();
  const errors = [];
  const ordered = runs.sort((a, b) => b.run_number - a.run_number || b.id - a.id);
  for (const run of ordered) {
    if (run.head_repository?.full_name !== repo ||
        !["push", "pull_request"].includes(run.event)) continue;
    const key = JSON.stringify([run.event, run.head_branch, run.head_sha]);
    if (seen.has(key)) continue;
    seen.add(key);
    if (run.status !== "completed") continue;
    if (run.conclusion === "success" && run.run_attempt > 1)
      log("Run " + run.id + " aggregate passed on attempt " + run.run_attempt + ".");
    if (run.conclusion !== "failure") continue;
    try {
      if (!await retryRead(() => current(run, api), log)) continue;
      await recover(run, api, log);
    } catch (error) {
      errors.push(error);
    }
  }
  if (errors.length) throw new AggregateError(errors, "Inspect failed recoveries");
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const log = line => {
    console.log(line);
    appendFileSync(process.env.GITHUB_STEP_SUMMARY, line + "\n\n");
  };
  const api = async (path, method = "GET") => {
    const response = await fetch("https://api.github.com/repos/" + repo + "/" + path, {
      method, redirect: "error", signal: AbortSignal.timeout(20000),
      headers: { Authorization: "Bearer " + process.env.GH_TOKEN },
    });
    if (!response.ok) {
      const error = Error("GitHub " + method + " failed: " + response.status);
      error.status = response.status;
      throw error;
    }
    if (method === "GET") return response.json();
  };
  try {
    await scan(api, log);
  } catch (error) {
    log("Recovery stopped. Inspect the original check and docs/native-ci.md.");
    throw error;
  }
}
