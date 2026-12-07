import type { Explanation } from "./explain.js";

export interface Overclaim {
  readonly sentence: string;
  readonly phrase: string;
  readonly reason: string;
}

const absolute = /\b(no bugs?|bug[- ]free|zero bugs?|correct for all inputs|guarantees? correctness)\b/i;
const universal = /\b(always|never|every|all|any input|for all|whenever|no matter)\b/i;
const bounded = /\b(reached|searched|sampled|explored|so far)\b|\b(within|up to) \d+ states?\b/i;

const namedIn = (sentence: string, name: string): boolean =>
  name !== "" && new RegExp(`(?<![\\w-])${name.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}(?![\\w-])`, "i").test(sentence);

const sentencesOf = (text: string): string[] => text.split(/(?<=[.!?])\s+|\n+/).map(sentence => sentence.trim()).filter(sentence => sentence !== "");

// Flags wording that claims more than a bounded search showed; a sentence is read on its own, and the law it names carries the evidence.
export function lintOverclaims(text: string, explanation?: Explanation): Overclaim[] {
  const findings: Overclaim[] = [];
  for (const sentence of sentencesOf(text)) {
    const bug = absolute.exec(sentence);
    if (bug !== null) {
      findings.push({ sentence, phrase: bug[0], reason: "a search checks the states it reached, never the absence of bugs" });
      continue;
    }
    const lower = sentence.toLowerCase();
    const weak = explanation?.claims.find(claim => claim.evidence !== "exhausted" && namedIn(sentence, claim.name));
    const word = universal.exec(sentence);
    if (weak !== undefined && word !== null) {
      findings.push({ sentence, phrase: word[0], reason: `${weak.name} has evidence ${weak.evidence}, which does not cover ${word[0]} state` });
    } else if (weak !== undefined && !bounded.test(sentence) && !lower.includes(weak.evidence)) {
      findings.push({ sentence, phrase: weak.name, reason: `${weak.name} has evidence ${weak.evidence}: say so, or say which states the search reached` });
    } else if (weak === undefined && word !== null && !bounded.test(sentence)) {
      findings.push({ sentence, phrase: word[0], reason: "universal wording with no bound: say which states or starts the search reached" });
    }
  }
  return findings;
}
