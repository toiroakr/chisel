import type { Explanation } from "./explain.js";

export interface Overclaim {
  readonly sentence: string;
  readonly phrase: string;
  readonly reason: string;
}

const absolute = /\b(no bugs?|bug[- ]free|zero bugs?|correct for all inputs|guarantees? correctness)\b/i;
const universal = /\b(always|never|every|all inputs?|any input|for all|whenever)\b/i;
const bounded = /\b(reached|searched|sampled|explored|within|up to|so far|assum\w*)\b/i;

const sentencesOf = (text: string): string[] => text.match(/[^.!?\n]+[.!?]?/g)?.map(sentence => sentence.trim()).filter(sentence => sentence !== "") ?? [];

// Flags wording that claims more than a bounded search showed; a sentence is read on its own, and the law it names carries the evidence.
export function lintOverclaims(text: string, explanation?: Explanation): Overclaim[] {
  const findings: Overclaim[] = [];
  for (const sentence of sentencesOf(text)) {
    const bug = absolute.exec(sentence);
    if (bug !== null) {
      findings.push({ sentence, phrase: bug[0], reason: "a search checks the states it reached, never the absence of bugs" });
      continue;
    }
    const word = universal.exec(sentence);
    if (word === null) continue;
    const weak = explanation?.claims.find(claim => claim.evidence !== "exhausted" && sentence.includes(claim.name));
    if (weak !== undefined) {
      findings.push({ sentence, phrase: word[0], reason: `${weak.name} has evidence ${weak.evidence}, which does not cover ${word[0]} state` });
    } else if (!bounded.test(sentence)) {
      findings.push({ sentence, phrase: word[0], reason: "universal wording with no bound: say which states or starts the search reached" });
    }
  }
  return findings;
}
