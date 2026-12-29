import { appendFileSync } from "node:fs";
import { setTimeout as delay } from "node:timers/promises";
import { pathToFileURL } from "node:url";

const repo = "toiroakr/chisel";
const maxAttempts = 5;
const armLabels = ["macos-15", "macos-26"];
const intelLabel = "macos-15-intel";
const isId = n => Number.isSafeInteger(n) && n > 0;
const elapsed = (start, end) => (Date.parse(end) - Date.parse(start)) / 1000;

function eligible(run, trigger, workflowId) {
  return isId(workflowId) && run.workflow_id === workflowId &&
    run.path === ".github/workflows/check.yml" &&
    run.repository?.full_name === repo && run.head_repository?.full_name === repo &&
    run.id === trigger.id && run.run_attempt === trigger.run_attempt &&
    run.head_sha === trigger.head_sha && /^[a-f0-9]{40}$/.test(run.head_sha) &&
    run.status === "completed" && run.conclusion === trigger.conclusion &&
    ["failure", "cancelled"].includes(run.conclusion) &&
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

function cancelledNativeJobs(run, { jobs, total_count }) {
  if (!Array.isArray(jobs) || jobs.length !== total_count ||
      jobs.some(j => !isId(j.id) || j.status !== "completed" || j.run_id !== run.id ||
        j.head_sha !== run.head_sha || j.run_attempt !== run.run_attempt) ||
      new Set(jobs.map(j => j.id)).size !== jobs.length) return;
  const bad = jobs.filter(j => !["success", "skipped"].includes(j.conclusion));
  const cancelled = bad.filter(j => j.conclusion === "cancelled");
  if (bad.length !== cancelled.length + 1 ||
      !bad.some(j => j.name === "check" && j.conclusion === "failure")) return;
  const arm = cancelled.find(j => armLabels.includes(j.labels?.[0]));
  const intel = cancelled.find(j => j.labels?.[0] === intelLabel);
  if (!arm || cancelled.length !== (intel ? 2 : 1) ||
      cancelled.some(j => j.labels?.length !== 1 ||
        j.name !== "Native Manyan and Z3 (" + j.labels[0] + ")" ||
        !Array.isArray(j.steps) || j.steps.length !== 0)) return;
  return intel ? [intel, arm] : [arm];
}

function queueExpired(job) {
  return job.runner_id === 0 && job.runner_name === "" &&
    elapsed(job.created_at, job.completed_at) >= 840;
}

async function acquisitionFailed(job, api) {
  const annotations = await api("check-runs/" + job.id + "/annotations?per_page=100");
  return annotations.some(annotation => annotation.annotation_level === "failure" &&
    annotation.message === "The job was not acquired by Runner of type hosted even after multiple attempts");
}

function copiedCancellation(job) {
  return job.runner_id === null && job.runner_name === null &&
    elapsed(job.completed_at, job.created_at) > 0 && job.started_at === job.created_at;
}

async function inheritedArm(run, arm, jobs, api) {
  const intel = jobs.find(job => job.name === "Native Manyan and Z3 (" + intelLabel + ")" &&
    job.labels?.length === 1 && job.labels[0] === intelLabel &&
    (job.conclusion === "cancelled" ? queueExpired(job) :
      job.conclusion === "success" && isId(job.runner_id) && job.steps?.length > 0) &&
    elapsed(job.started_at, job.completed_at) > 0 && elapsed(arm.created_at, job.completed_at) > 0 &&
    elapsed(arm.completed_at, job.created_at) > 0);
  const aggregate = jobs.find(job => job.name === "check" && job.conclusion === "failure");
  if (!intel || !isId(aggregate.runner_id) || !aggregate.steps?.some(step => step.conclusion === "failure") ||
      !(elapsed(intel.completed_at, aggregate.started_at) >= 0) ||
      !(elapsed(aggregate.started_at, aggregate.completed_at) >= 0)) return;

  // GitHub remints the skipped sibling's job with a new ID and creation time.
  // Only the original pair can establish that its cancellation was a queue expiry.
  const seen = new Set([arm.id, intel.id]);
  for (let attempt = run.run_attempt - 1; attempt > 0; attempt--) {
    const previous = { ...run, run_attempt: attempt };
    const history = await api("actions/runs/" + run.id + "/attempts/" + attempt + "/jobs?per_page=100");
    const pair = cancelledNativeJobs(previous, history);
    if (pair?.length !== 2 || pair[1].name !== arm.name || pair[1].completed_at !== arm.completed_at ||
        history.jobs.some(job => seen.has(job.id)) || !queueExpired(pair[0]) ||
        !await acquisitionFailed(pair[0], api)) return;
    const priorArm = pair[1];
    if (queueExpired(priorArm)) return await acquisitionFailed(priorArm, api) ? priorArm : undefined;
    if (!copiedCancellation(priorArm)) return;
    seen.add(pair[0].id);
    seen.add(priorArm.id);
  }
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
  const workflow = await api("actions/workflows/check.yml");
  if (!eligible(run, trigger, workflow.id)) return void log("Out of scope.");
  if (run.run_attempt > maxAttempts) return void log("Past the retry limit.");
  const result = await api(path + "/attempts/" + run.run_attempt + "/jobs?per_page=100");
  const jobs = cancelledNativeJobs(run, result);
  if (!jobs) return void log("No eligible macOS queue expiry.");
  const arm = jobs.at(-1);
  const copied = copiedCancellation(arm);
  if (copied) {
    const original = await inheritedArm(run, arm, result.jobs, api);
    if (!original) return void log("No verified inherited ARM64 queue expiry.");
    log("Inherited ARM64 job was unassigned for " + elapsed(original.created_at, original.completed_at) + "s.");
  } else if (run.conclusion === "cancelled") {
    return void log("No inherited ARM64 cancellation.");
  }
  for (const job of copied ? jobs.slice(0, -1) : jobs) {
    if (!queueExpired(job) || !await acquisitionFailed(job, api))
      return void log("No hosted runner acquisition failure for " + job.name + ".");
    log(job.name + " was unassigned for " + elapsed(job.created_at, job.completed_at) + "s. No test steps started.");
  }
  if (!eligible(await api(path), trigger, workflow.id) || !await current(run, api))
    return void log("Ref or attempt changed.");
  if (run.run_attempt + jobs.length > maxAttempts)
    throw Error("Retry limit reached. Inspect the queue and follow docs/native-ci.md.");
  return jobs[0];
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
    if (!["failure", "cancelled"].includes(run.conclusion)) continue;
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
