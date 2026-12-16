---
"@toiroakr/chisel": patch
---

Add `site<Context>(name)` and `mutant(site, replacement)`: a mutation site is declared once with the type of its context, used both where the machine names the place and where the mutant replaces it, so a mutant's argument is typed by the declaration instead of an interface written beside each mutant. `mutationSite` is unchanged.
