# An entry point for coding agents

Issue #229 asked which is smaller: the same three lookups (a function by name, what a verdict means, how to run a replay) as a skill file or as MCP tools. Measured on this repository:

| | skill file | MCP server (`doc_search`, `doc_read`) |
| --- | --- | --- |
| New code in `src/` | none | a stdio JSON-RPC loop, a README splitter, a search, a CLI command |
| New dependency | none | the MCP SDK, or a hand-written protocol |
| Size | `skills/chisel/SKILL.md`, about 60 lines | the above, plus tests that spawn a process |
| Profiles `a` to `e` | unchanged (not code) | must be kept behind its own entry |
| Read by | any agent that reads a file | only an agent configured with the server |

The README alone is about 130 KB of dense paragraphs; the lookups an agent needs are answered by a short file that points at it. So the skill ships and the MCP server does not. A lookup of diagnostic codes is not part of this change. If a search over the README is wanted later, `chisel mcp` can be added behind its own entry without touching the skill.
