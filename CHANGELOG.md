# @toiroakr/chisel

## 0.9.50

### Patch Changes

- 4d4161c: `checkMachine` checks a machine that `terms` read off functions several times faster. Names bound one after another whose values are chosen by the same condition ask it once, a value already as its schema answers it is not parsed into another, and a large update is read once for all of the commands instead of once for each. The verdicts, counts and counterexamples are the same.
- 7ccfd24: `checkMachine` searches a machine written with `@toiroakr/chisel/plain` many times faster: a command that is refused, or that leads to a state found already, runs its function once. `c.among(schema, values)` holds a schema to a few of its values, which a search lists instead of the product of its fields.
- 8d7fc31: `terms` reads what a machine written as functions asks of JavaScript's own functions of a value of the state: the length of a text and its other methods, regular expressions, `sort`, `Set`, `Map`, records read and written by any text, `%` and rounded quotients, products, decimals, Temporal values, and loops as long as a number within 64 turns. It also reads lists of unlike values (`[...byId.entries()]`), a key taken from the command (`{ ...state, [command.of]: moved }`), lists of characters, and functions held in an object the source makes. The terms call the very functions the source calls, so they mean the same. TLC checks such terms, and the Lean backend proves laws that turn on a remainder, a rounded quotient or the same question asked of a text. A refusal returned from inside a loop no longer stops `terms`.

## 0.9.49

### Patch Changes

- 58a3f13: `proveMachine` with Lean reads a law whose `fold` counts (a whole number that grows by a constant a step), so a model written as plain functions that takes an element out of a list with `filter` and `findIndex` can be proved through `terms`. A list compared with `[]`, and an object taken for, or compared with, one that may leave out a field it always has, are read too
- 6bd5e88: `checkMachine` works out a part that a law or an update repeats once for each state, so models read from functions with `terms` are checked several times faster. `checkMachineTla` no longer needs a bounded state: where the state schema cannot be listed, TLC checks the states the machine reaches. It also reads optional fields a choice found or leaves out, and gives the checker a much shorter module.

## 0.9.48

### Patch Changes

- d5950c8: `proveMachine` with Lean now proves machines whose state holds a list of records with text: `append`, and a `bind`, `map` or `fold` of values that hold text, are translated, and what a fold keeps of its list is proved by induction on the list. A law worked out by an expression (`matchValue`, `bind`, `fold`) is read too, and is refused only where it may throw. An invariant the translation does not read no longer leaves the other obligations open. A field that may be left out is read in an update under a choice that found it there
- 890c2b9: A machine can decide what a command records: declare `event` with a schema and write `{ state, events: [...] }` in the update, and `decideMachine` answers the events beside the state. `specifyMachine` takes laws of them, `events: { "…": ({ before, command, after, events }) => … }`, which `checkMachine` and `simulateMachine` hold at every step. Machines written with `@toiroakr/chisel/plain` take both, `terms` reads them, and `replayMachine` hands them to `answers`.
- 388278d: `terms` reads functions that loop over a list of the state and change what they made on the way: `for … of`, `break`, `continue` and `return` in a loop, a variable given another value, `push`, a field written, deleted or counted up, `slice`, and an error thrown while a list is walked, which comes out as an assumption. The `chisel` command reads a machine written with `@toiroakr/chisel/plain` by itself: `model-check --mutate` and `--engine tla`, `tla`, `prove-machine` and `explain --mutate` take such a file as it is, and `--mutate` names each mistake by its file and line. The TLA+ translation takes a fold that carries an object or a list, and a list worked out before.

## 0.9.47

### Patch Changes

- 0e69677: Add `followRuns` to `@toiroakr/chisel/verification`: hold code that goes through many steps in one call, such as a deploy, to drawn runs of a machine. Add the Vitest matchers `toHavePassed`, `toFindNoViolation` and `toReachEveryGoal`, which print where the code differs for `followRuns`, `replayMachine`, `checkRecovery`, `checkConcurrency`, `replayRecording` and `simulateMachine`.
- f989216: Split the README into a short start and one guide for each subject, shipped with the package under `docs/guide/`.
- f989216: `mutants` no longer refuses a machine because of a goal (`reaches`) it cannot read as terms: a goal notices no mistake, so each mutant keeps the goals as they were written.

## 0.9.46

### Patch Changes

- 238ae04: Add `checkConcurrency` to `@toiroakr/chisel/verification`: run two operations of the real code at the same time, one held between two of its steps while the other runs, and report every end that running them one after the other does not give. It needs no model.

## 0.9.45

### Patch Changes

- c272f92: `checkMachine` no longer falls back to its general comparison for a state holding a `Rational`: about two to four times faster on a machine whose state keeps a list of amounts.
- f21c76b: `terms` reads `map`, `filter`, `flatMap`, `find`, `findIndex`, `reduce`, `concat` and spreads of a list the state holds, and callbacks of `some` and `every` that take an index.

## 0.9.44

### Patch Changes

- 0075363: A machine and its laws can be written as ordinary functions of the values, with `===`, `&&` and `?:`, through the new entry `@toiroakr/chisel/plain` (`machine`, `specify`). `checkMachine`, `simulateMachine`, `replayMachine` and `checkInterleavings` run such a machine as any other; what reads a model (`proveMachine`, the TLA+ translation, `mutate`) refuses it. `keep(state, names)` with the type `Whole<State>` writes the next state from scratch, so that a field left out does not compile.
- 8f49697: A machine written with `@toiroakr/chisel/plain` can be proved, translated to TLA+ and mutated: `terms(specification)` from the new entry `@toiroakr/chisel/lift` reads the source of its functions as terms, given by the Vite plugin `source()` from `@toiroakr/chisel/source`, and refuses what it does not read with the file and the line. `mutants(specification)` makes one mistake at a time in that source. The Lean and SMT proofs now read whether a field that may be left out is there (`$hasKey`), and Lean comparisons through such a field. Lean no longer proves a condition to fail on an optional object, list or sum that is left out, nor on a field of another case of a sum: such a condition holds when it runs, and a proof could say otherwise.

## 0.9.43

### Patch Changes

- f1abe83: `checkMachine` reads an invariant or a goal that walks a list (`map`, `fold`) once into a program, as it reads the update, and no longer parses a value again where its type shows the schema would answer it as it is. It also no longer answers `held` for a machine whose update binds a field of a sum's case while the state is another case: that run fails, as `runMachine` says.

## 0.9.42

### Patch Changes

- 974add2: `simulateMachine` chooses the values of a command that takes any id or amount: from the constants the update and the laws write and their neighbours, a wide range at random, the state it is run in, and the place where the machine's answer changes. `report.tried` says what was looked at. `checkMachine` reads the constants of the update too. A seed draws other runs than before where the commands cannot be listed.
- 974add2: `decideMachine(machine, state, command)` answers the state to write or the reason the machine refuses the command for. A reason may be an expression over the state and the command, `{ refused: c.concat("already ", state.status) }`, and `/runtime` exports the `Rule` type.
- 643047e: `checkRecovery` takes `writeErrors: { refused, lost }`, which fails each write while the process lives on, refused or applied with its answer lost, so the command's own error handling is tried too, and `groupBy: "outcome"` (or a function), which lists the first failure of each group and counts the rest.

## 0.9.41

### Patch Changes

- 396cc5b: A condition can be written where a template holds a boolean (`{ ...state, late: state.day.$gt(state.due) }`), in `c.bind`, `model` and `initialFrom.derive` as in an update, and a helper that answers `c.WrittenUpdate` can answer a `c.bind`. A spread of a place with a field of the wrong type, which `c.bind` used to accept, no longer compiles.
- 396cc5b: A start drawn from a schema with an invariant is drawn again under the same values of its boolean and enum fields, or the same case of a sum, for a bounded number of attempts, so an invariant that leaves a choice few values makes it much less rare than before. A seed draws other starts than before.
- 396cc5b: `c.set(["read", "write"])` is a set of a few known names, with `of`, `union`, `intersection`, `difference`, `where`, `has`, `isEmpty`, `isSubset`, `isSame`, `every` and `some`. Its value is an object with a boolean for each name.

## 0.9.40

### Patch Changes

- d51c330: `$eq` and `$ne` are typed on lists, records, objects and sums (`state.lines.$eq([])`, `state.doc.$eq({ is: "none" })`), and refuse a value that holds a place, which was never read. A condition written in a case of a match, a bind or a choice that a law answers is read as the boolean it holds as, where `checkMachine` used to stop with "An invariant answers a boolean".
- d51c330: `checkMachine` is much faster on a machine with many commands. The update is read once for each command, so a command that leaves the state as it is, or leads to a state already found, costs a few comparisons, and the invariants are read once for each state. The first 1,500 states of a model with 402 commands took 29 seconds and take 2.
- d51c330: Add `coveringSequences`, `recordRuns`, `replayRecording` and `recordingOf` to `@toiroakr/chisel/verification`: run few command sequences against a real service once, keep what it did as JSON, and hold a mock to it.
- d51c330: A machine's update can refuse a command and say why, `{ refused: "only an open order is paid" }`, in place of a state. The state stays, and the step `runMachine` and `driveMachine` return carries `refused`, which tells it from a command accepted without changing anything. `replayMachine` holds the code to throwing where the machine refuses, or hands the reason to `answers`.
- d51c330: `simulateMachine` takes `traces: n` (`model-check --simulate --traces n`), which keeps the first `n` runs that broke nothing as inputs for a test, and `draw: "accepted"` (`--draw accepted`), which leaves commands the machine refuses out of the runs. `--out-itf` and `--mbt` now work with `--simulate`.
- d51c330: A value a builder is handed spreads the fields its schema declares: the case `c.matchValue` settled (with its discriminant), what `c.bind` binds, the element and accumulator of `c.map` and `c.fold`, and an element picked with `$at`. It used to bring nothing without a word. A value with no fixed fields (a sum, a list, a record, a value that may be left out) is refused where it is spread.

## 0.9.39

### Patch Changes

- 6524152: Say in the packaged `licenses/README.md` that Chisel's own Windows build of Z3 was never distributed. Windows uses the official build.

## 0.9.38

### Patch Changes

- 43c63a4: Use Manyan 0.38.2 on Linux, on macOS and in the WebAssembly fallback too, as on Windows. The author's `LICENSE` and `THIRD-PARTY-NOTICES` are checked and kept beside the executable. The first check after the update downloads the new release (about 4 to 5 MB).

## 0.9.37

### Patch Changes

- d30e528: On Windows x64 and ARM64, Chisel downloads the official Manyan 0.38.2 from PyPI in place of an executable of its own build, and keeps the library it needs and its third-party notices beside it. Neither Python nor Cygwin has to be installed. Windows on ARM64 runs the x64 executable in emulation.
- c7b5144: `--backend smt` downloads and verifies the official Z3 on Windows x64 and ARM64 on first use, as it does on Linux and macOS. The Visual C++ runtime libraries it needs are taken from the same official wheel and kept beside it, so neither Python nor the Visual C++ redistributable has to be installed.

## 0.9.36

### Patch Changes

- 92e8a61: Update the CLI dependency `@politty/zod` to 0.10.2.

## 0.9.35

### Patch Changes

- cd4397d: Include 47 more glibc source notices with Linux Manyan in the npm package and download cache. The additional credits cover Linux system interfaces and related POSIX, x86 and ARM64 implementations.

## 0.9.34

### Patch Changes

- 92be15f: Include 20 glibc notices for x64 assembly and header files used to reproduce string and memory functions in Linux Manyan.

## 0.9.33

### Patch Changes

- 7aaefaa: Preserve 174 additional glibc source notices in the Linux Manyan download cache and npm package, including individual libio linking exceptions.

## 0.9.32

### Patch Changes

- d2f1bd6: Preserve the MinGW source attributions, disclaimers and pthread grant for 21 Windows Z3 runtime headers, including the status code reference in ntstatus.h.

## 0.9.31

### Patch Changes

- b9f0896: Preserve glibc source credits for Linux Manyan locale data, standard streams, thread state and other data objects. Both Linux caches can refresh the notices offline.
- 03e6d11: Include credits for the glibc error table generator and its headers with both Linux Manyan caches.
- 91fac24: Identify the Microsoft credit and LLVM license terms for floating-point character conversion separately from the Ryu notices in the Windows Z3 supplement.

## 0.9.30

### Patch Changes

- 75c3057: Include Go 1.16 and Wuffs credits for the decimal conversion references in the Windows Z3 candidate notices. Windows Z3 distribution remains disabled.

## 0.9.29

### Patch Changes

- 95afb1f: Preserve individual math source notices for the Windows Z3 candidates, including the earlier musl exp2 table. Windows Z3 distribution remains disabled.

## 0.9.28

### Patch Changes

- 17148c6: Preserve individual math source notices alongside the Windows Manyan executable. Existing verified caches can install the additional file offline.

## 0.9.27

### Patch Changes

- 3c655ae: Preserve the source credits for Linux Manyan math, network, stream allocation and exit routines in both Linux caches. Existing verified installations can update these notices offline.

## 0.9.26

### Patch Changes

- 45a40d8: Include the GCC notices for ARM64 atomic helpers and x64 floating-point exceptions in both Linux Manyan caches. Existing verified installations can receive the new notices offline.

## 0.9.25

### Patch Changes

- 5eb0988: Install MinGW WIDL source notices alongside managed Windows Manyan executables and include the same notices in Windows Z3 candidates.
- 356ec51: Preserve the Windows Imaging Component and DXGI source notices in the Windows Z3 header supplement.

## 0.9.24

### Patch Changes

- 12c95b6: Include 13 additional GCC header and definition notices with Linux Manyan. Existing verified x64 and ARM64 installations can receive the updated notices offline.

## 0.9.23

### Patch Changes

- 9910ad0: Preserve the libc++ license alongside managed Z3 executables on macOS. Existing verified caches can add the file offline without downloading Z3 again.

## 0.9.22

### Patch Changes

- 5299497: Include 88 additional glibc notices with Linux Manyan, including the resolver and DNS source credits. Verified offline caches can receive the new notices without downloading the executable again.

## 0.9.21

### Patch Changes

- d6831cb: Preserve 50 more glibc and GCC notices in the Linux Manyan cache, including thread cancellation, exception handling and process startup routines. Verified executables can receive the new notices offline.

## 0.9.20

### Patch Changes

- 0bd78ff: Include 53 additional glibc source notices in the Linux Manyan cache. Existing verified executables receive the new notices offline.

## 0.9.19

### Patch Changes

- ab8f3ec: Preserve 42 additional glibc notices in the Linux Manyan cache, including numeric conversion, ARM64 memory tagging and thread-local storage. Existing verified executables receive the new notices offline.

## 0.9.18

### Patch Changes

- db54c46: Include 36 additional glibc source notices in the Linux Manyan cache. Existing verified executables can receive the updated text offline.

## 0.9.17

### Patch Changes

- 6e5554c: Preserve 38 additional glibc notices in the Linux Manyan cache, including the sources of the Name Service Switch tables. Verified executables receive the notices offline.

## 0.9.16

### Patch Changes

- 626cb08: Include four glibc notices for character conversion aliases and locale category names in the Linux Manyan cache. Existing verified executables can receive the new notices offline.

## 0.9.15

### Patch Changes

- 1997a8f: Report invalid nonempty Manyan and Z3 caches before downloading a replacement. This keeps the recovery instructions available offline and leaves the existing files untouched.

## 0.9.14

### Patch Changes

- 9816efe: Include 23 more glibc source notices in the Linux Manyan cache. Both architectures can update the notices offline while retaining the verified executable.

## 0.9.13

### Patch Changes

- 6238564: Include the glibc notices for eight ARM64 string and memory functions in the Linux Manyan cache. Existing verified executables can receive the new notice file offline.
- 3648f2f: List all ten Windows Manyan notices and explain how to restore a damaged notice from the installed Chisel package.

## 0.9.12

### Patch Changes

- 48dff4d: Preserve six more glibc stream I/O notices in the Linux Manyan package and refresh the notice cache for existing installations.

## 0.9.11

### Patch Changes

- bc6103e: Include additional glibc credits and ARM64 software floating-point notices in the Linux Manyan supplement and refresh cached notices without replacing verified executables.

## 0.9.10

### Patch Changes

- e095913: `c.check` inside `c.pipe` reads the fields of the schema it is piped onto, without a type argument or a cast, and a rule whose type the schema's value does not fit is now a type error: one reading a field the schema does not declare always held, and one written for a narrower type than the schema answers is refused too. Nested `c.choose` calls in a model no longer need type arguments. The error for an `ensures` clause that reads only one side now says which schema that law belongs on. The root also exports the `RuleOn` and `InferShape` types, which name what `check` answers.

## 0.9.9

### Patch Changes

- 4ad1b3f: Include the LLVM compiler-rt notices credited by Zig's floating-point ports with managed Windows Manyan downloads. Older verified caches can restore the additional notice offline from the package.

## 0.9.8

### Patch Changes

- bede104: Preserve the GNU Toolchain Authors credits and glibc stream I/O exception text in the Linux Manyan notices distributed with Chisel and cached beside the executable.
- 92922b4: Preserve GCC and glibc static startup notices in the Linux Manyan notices shipped with Chisel and cached beside the executable.
- f1fa047: Include glibc regular expression and time conversion credits in the Linux Manyan notices shipped with Chisel and saved beside the executable.
- 1bf80d6: Include the full upstream winpthreads COPYING file alongside the existing Windows Z3 candidate notices. Windows Z3 distribution remains disabled.
- bc3ce6d: List both Rust-derived math ports in the Windows Z3 candidate notices. Windows Z3 distribution remains disabled.
- 6973eb6: Include selected glibc and GCC runtime notices next to the managed Z3 executable on Linux ARM64. Verified existing caches can acquire the supplement offline without replacing the executable.
- 6973eb6: Include supplementary runtime notices for the Linux x64 Z3 executable and restore them in existing managed caches offline.

## 0.9.7

### Patch Changes

- ec0ca4b: Build Chisel with TypeScript 7.1.2. The generated source maps omit the empty sourceRoot field.
- 54e3297: Include the original LLVM 8 compiler-rt terms referenced by two Zig runtime inputs in the Windows Z3 candidate notices. Windows Z3 downloads remain disabled.
- 1eee8fc: Include the glibc locale and math table notices with Linux Manyan and check their packaged and cached copies against the reviewed source texts.
- b931f02: Keep the file change time stable when reusing verified Manyan and Z3 executables with the expected Unix permissions. Missing execute permissions are still repaired.
- 0cc00af: Include the glibc decimal conversion and networking notices in the Linux Manyan package and verify them when reusing the native cache.
- 29a332a: Include the glibc plural grammar credit and the Bison parser notice and exception with Linux Manyan. Verify the cached copy against the packaged text.
- 3539821: Preserve source notices for the inputs used to regenerate the Windows Z3 candidate’s MSXML header. Windows Z3 downloads remain disabled.
- f53aeb4: Preserve the MinGW-w64 runtime credits and disclaimers from the Windows Z3 candidate's pinned toolchain. Windows Z3 downloads remain disabled.

## 0.9.6

### Patch Changes

- 97f75c8: Keep the packaged glibc and GCC notices beside managed Linux Manyan executables. Existing verified caches can acquire the notices offline without replacing the binary.
- 155193c: Include the original copyright and exception notices from eight GCC runtime source files associated with Linux Manyan and verify them against the pinned Ubuntu source archives.
- 16eff75: Fix links in the packaged native solver notices and document which Zig 0.17.1 library sources match the Windows Manyan build wheel.

## 0.9.5

### Patch Changes

- b979b47: Check the entire selected notice list before downloading or reusing a managed Z3 or Windows Manyan executable. Missing or changed notice entries now stop preparation and leave the cache untouched.

## 0.9.4

### Patch Changes

- 51c84d5: Include supplemental glibc and GCC notices for the Linux Manyan 0.33.2 executables and verify them against the pinned Ubuntu source archives.
- 493e1cc: Check effect plans, failure and crash endpoints, bounded array maps and keyed array transitions with the optional Z3 prover. The prover checks every declared write against its schema and verifies key uniqueness before relying on it.

## 0.9.3

### Patch Changes

- 6e6de5c: Extend the optional Z3 backend to check whole-state transitions, tagged command preconditions, optional object fields, bounded array indexing, variant matches, local contracts and exact bigint division. Unsupported structural comparisons and partial arithmetic remain inconclusive.

## 0.9.2

### Patch Changes

- fc92df2: Include the observed Emscripten, musl, compiler-rt, and generated-JavaScript attribution corpus for the pinned Manyan WASM fallback. Verify the exact corpus and archive/source/header evidence during the read-only reproduction audit.
- df37fbd: Include the observed Windows Manyan header notices and referenced MinGW-w64 terms in the npm package. Require both files and the Windows Z3 header supplement during package verification.
- cccd973: Keep the packaged Manyan and toolchain notices alongside managed Windows executables. A verified existing installation can recover missing notices offline without replacing the executable.
- 6b67134: Prepare managed Windows Z3 caches to preserve and validate all audited notices alongside the exact executable, including offline repair of missing notices without replacing a verified binary. This change does not enable an unpublished Windows target.

## 0.9.1

### Patch Changes

- 8d531cc: Add `checkRecovery` to `@toiroakr/chisel/verification`: run a command again after its process died at any of its writes, any number of times, and report the fewest deaths after which a rerun does not end where the uninterrupted run does. It runs the code itself, with no machine to write.
- 67251c4: Include the Chisel MIT license text in the repository and published npm package, alongside existing third-party notices.
- edab598: Preserve the existing Z3 source copyright and license notice next to each verified managed Z3 executable, including safe migration of binary-only caches.
- a847e6b: Preserve and verify the supplemental Zig 0.15.2 per-file notices identified for the reproducible Windows Z3 build. Add an immutable, attested release gate that leaves the production manifest unchanged until exact published assets pass independent verification.

## 0.9.0

### Minor Changes

- 29fcc5a: feat: compare a model with code that answers a promise, list the inputs and values of a schema, and name the sides of a mismatch
  
  - `compareWithAsync(implementation, { reference, project?, where?, deps?, limit? })` is `compareWith` for code that answers a promise: `reference` and `project` may answer one, `deps` are taken as `perform` takes them, and the inputs are run one at a time, in order. `compareWith` still refuses a promise, and now names `compareWithAsync` (its message said to await in the callback, which answers a promise again).
  - `inputsOf(implementation | behavior, { where?, limit? })` lists the inputs `compareWith` runs, in its order, and `valuesOf(schema, { where?, limit?, negativeZero? })` (also from `@toiroakr/chisel/verification`) lists every value of a finite schema, such as the commands of a machine as `checkMachine` and `replayMachine` list them. Both throw where the schema cannot be listed whole. The README named an internal `domainOf` for this; it names `valuesOf` now.
  - A mismatch of `compareWith` names what each side answered as `model` and `reference`, since either may be the one held to be right. `expected` (the reference's answer) and `actual` (the model's) are kept.
  - `compareWith` no longer ends in `RangeError: Maximum call stack size exceeded` over a schema of more than about 100000 inputs: it compares them when `limit` allows, and otherwise throws the error naming `limit`. A `limit` that is no positive integer is refused by name.
  
  - Finite-domain enumeration streams candidates through refinements, with separate bounds for candidate work and retained values; replay preserves signed-zero initial states and commands.
- 18e84d8: Use Manyan for finite TLA+ model checks, translation validation, and replay. Signed 64-bit integer literals and bigint arithmetic can be checked without rounding counterexamples to JavaScript numbers. Download and cache only the matching native Manyan release by default (Linux/macOS x64/arm64, native Windows x64/arm64 without extra DLLs), use WASM if unavailable, or configure CHISEL_MANYAN explicitly. Remove tla-ts entirely. Induction now chooses a completely validated finite Manyan check or the existing Lean theorem backend for open domains. The old backend name tla is an alias for auto; a Lean installation may now be required for open-domain proofs that previously used tla-ts. Successful proof results identify the actual engine.
- 29fcc5a: fix: type a machine's state and command by its schemas, and its reports by their status
  
  - `c.machine` took its `State` from the `initial` literal and from what `update` writes as well as from the `state` schema, so a field declared `c.enum(["new", "paid"])` became `string` in `Machine<State, Command>`: `replayMachine` then refused a subject typed by the schema, and `runMachine` answered a `string`. `State` and `Command` now come from the schemas alone. `{ ...state, status: "paid" }`, a `c.choose` or `c.cond` between such values, a function of `initialFrom.derive` and an emitted `commands: ["finish"]` are read as values of the schema with no `as const`.
  - **Breaking, in types only.** A start or an update writing a value the schema does not declare no longer compiles (it failed when the machine was built or run before). That includes a start kept in a variable whose type has widened, `const start = { status: "new" }` for an enum field: write `as const`, or type it `c.Infer<typeof State>`. Code that read the widened state (a `perform` that assigns to `effect.before`, a subject typed `{ status: string }`) now sees the schema's type, whose fields are `readonly`. An `update` that names no parameter is read by TypeScript before the schemas and can still widen the state; name the parameter (`_state => …`).
  - The reports of `checkMachine`, `simulateMachine`, `checkInterleavings` and `explore` hold their `counterexample` once `report.status === "broken"`, that of `checkRefinement` its `failure`, and that of `replayMachine` its `failure` once `report.status === "failed"`, with no `!` and no second check. Reading the fields as optional keeps working. **Breaking, in types only:** `MachineReport`, `SimulationReport`, `InterleavingReport`, `RefinementReport`, `MachineReplayReport` and `ExploreReport` are unions now, so `interface Mine extends MachineReport<S, C>` extends `MachineReportFields<S, C>` instead (each report has a `…Fields` interface), and an object written as a `broken` or `failed` report must hold what was found.

### Patch Changes

- 29fcc5a: Allow wider choices in comparisons and reject detached comparison methods and unsupported expression operands. Linear numeric terms work with the runtime entry without registering decimals, and invalid enum values report a declaration error.
  
  Replay reports reach steps at their model depth when resetting directly to states, accepts an explicit start reset with recorded traces, and gives clearer disagreement messages.
- 29fcc5a: feat: compare a value chosen with `choose` or `cond`
  
  - What `c.choose` and `c.cond` answer takes `$eq` and `$ne`, and `$lt`, `$lte`, `$gt` and `$gte` where its type is ordered: `c.choose(state.lock.$ne("none"), state.lock, state.config).$ne("none")` is the choice between the comparisons of its branches, a rule like any other. It threw a bare `TypeError: ….$ne is not a function` from inside the update.
  - A place takes a chosen value on its other side (`state.limit.$gte(chosen)`), which was held as a comparison with the node itself and never held.
  - A value the model computes (`c.arithmetic`, `c.concat`, a `c.bind`) compared as it stands, or as a branch of a chosen value, is refused where it is written, naming what computes it and `c.bind`.
  - `Chosen<T>`, the type of such a choice, is exported from the full entry and `/runtime`.
- a61e8c2: Check pure behavior contracts against examples, find contradictions or ambiguous answers, mutate clauses and report changes to allowed answers with `contract` and `diff`.
- 2750339: Provision native Z3 5.5.0 on demand on Linux/macOS x64 and arm64, verifying the pinned archive and executable without a Python runtime or bundled binary. Extend symbolic induction to small bounded arrays, all/any rules, and tagged variants with shared scalar/object layouts. Try an explicitly configured Z3 after finite Manyan in automatic proof selection, without implicit downloads or silently overriding a SAT result. Windows managed distribution still requires a separately verified static-runtime build.
- b9574e3: Add an opt-in native Z3 backend for symbolic induction with `proveMachine(spec, { backend: "smt" })` and `chisel prove-machine --backend smt`. Prove the supported scalar and nested-object fragment over the full signed-64-bit and safe-integer domains, including state contracts, invariant preservation and emitted commands. Configure the executable with `z3`, `--z3`, or `CHISEL_Z3`. Unsupported constructs, missing solvers, timeout, SAT and unknown return undetermined. Default Manyan/Lean selection and package dependencies are unchanged.
- 29fcc5a: feat: go on past the first disagreement in `replayMachine` and the first violation in `checkMachine`
  
  - `replayMachine` takes `maxFailures`: it goes on after a disagreement and lists up to that many in `report.failures` (`report.failure` is the first). Nothing is replayed through a step the code disagreed at, and `report.unreplayed` counts the states no agreeing step led to. Without the option the replay ends at the first disagreement and the report is as before.
  - `replayMachine` takes `where: ({ state, command }) => boolean`, which leaves out the steps it answers `false` for (a command, or one known disagreement) and the states only they lead to; `report.leftOut` counts them.
  - `replayMachine` takes `mayThrow: ({ state, command }) => boolean`, which says where the code may refuse a command the machine runs. A `requires` written only for that made the same specification `broken` for `checkMachine`, which also holds the command to change the state wherever the precondition holds.
  - `replayMachine` takes `depth: n`, which replays every sequence of at most `n` commands instead of one shortest way to each state, so code that answers differently after another way to the same state of the model is found.
  - `checkMachine` takes `counterexamples: "each law"` or `"each state"` (`chisel model-check --counterexamples each-law|each-state`): the search goes on through the states that broke a law and `report.counterexamples` lists the shortest run that breaks each law, or that reaches each state breaking one, up to `maxCounterexamples` (default 100, `--max-counterexamples`).
  - `checkMachine` takes `where: ({ state, command }) => boolean` too: the steps it answers `false` for are left out of the search, `report.leftOut` counts them, and a stuck state is one no command left in changes, so "is this state ever left by `deploy` alone" needs no second machine over fewer commands.
  - `checkMachine` takes `faults: false` (`chisel model-check --no-faults`), as `replayMachine` does: each command is run only with every effect succeeding and the process alive, and the report says `faults: false`.
  - `runMachineOutcomes` (every way one command can end, each effect succeeding or failing) and its `MachineOutcome` type are exported from `@toiroakr/chisel/verification`, with `ReplayFailure`, `ReplayedStep` and `SearchedStep`.
  
  - `explainMachine` discloses excluded steps and fault outcomes. Held claims limited by these exclusions carry `restricted` evidence, not `exhausted`.
- 23662c8: Enforce root protocols on full behaviors. Reject empty protocol checks and optionally count inputs that exercise each rule. Use `model-check --mutate --strict` in CI to require a complete mutation run.
- e0a50c8: Declare pure decisions with `decision`, read typed results with `decide` and distinguish rejected inputs with `InvalidInputError`. Use `always` for constant cases and inspect first-match table coverage with `verify`.
- 89c172d: fix(deps): update dependency tla-ts to ^0.0.21
- 70793e9: fix(deps): update dependency @politty/zod to ^0.10.0
- b43f5ae: fix(deps): update dependency tsx to ^4.23.16
- 29fcc5a: feat: `replayMachine` says what was issued and what was read, compares what a command answers, and can reset straight to each state
  
  - Failure reasons now show each command as issued—its case followed by its fields (`After create, find {"name":""} the machine reaches …`), truncated to 120 characters. Previously, they showed only the case, so a failure of `find ""` read like one of `find "dev"`.
  - Where the code answers a state the machine's schema refuses, the step holds it as `read` and the reason writes it before the schema's issues. It was dropped.
  - Where the `requires` precondition of a command is false and the machine's update changes the state all the same, a disagreement on the state says so. The update always runs and its resulting state is compared; a throw is additionally permitted where `requires` is false.
  - `answers: ({ state, command, next, faults }) => answer` says what a command answers, compared with what the subject's `run` returned, so an exit code or an error code needs no field in the machine's state. `run` may now return a value (`AnsweredStep` is exported from `/verification`).
  - `resetTo: "state"` runs each command from a reset straight to the state before it, so `run` is called once for each replay. It never builds up what the code keeps outside its state, which the default replay does; with `maxFailures` it lists disagreements up to the configured limit.
  
  - Reports from direct resets carry `resetTo: "state"`, and verification evidence distinguishes the individual commands from replayed command sequences.
- 29fcc5a: fix: type `choose`, `cond` and `bind` by what they are written for
  
  `c.choose`, `c.cond` and `c.bind` inferred their type from their branches alone, so a branch that was an object or a list holding a place of the input matched nothing and needed a cast or a type argument. Where a type is expected they now read their branches as templates of it:
  
  - a model's result, or the answer of a `model:` function, may be `c.choose(input.total.$gt(input.limit), { shown: input.limit, truncated: true }, { shown: input.total, truncated: false })`, and a `c.cond` likewise;
  - a machine's whole update may choose between `{ state }` and `{ effects: [c.effect(…)] }`, or between two states holding terms, through `c.choose` or `c.cond`;
  - `c.bind(schema, value, bound => …)` as a machine's next state or update takes the type of the state.
  
  A branch of another type is still refused. Where nothing expects a type (the choice is kept in a `const` first) the type comes from the branches as before, and a branch that is an object holding a place still needs it named: `c.choose<Shown>(…)`.
- 439e121: Collect machine, proof and implementation checks with their assumptions. Use `chisel trust` to detect new or changed assumptions relative to a reviewed baseline.
- 29fcc5a: fix: reject invalid expressions where they are written instead of evaluating them incorrectly or failing later
  
  - `rule.$and(field)` and `rule.$or(field)` with a `boolean` field, and `list.$all(item => item.done)`, were held as rules that never hold, so a model silently took the other branch and an invariant read `broken`. They are now read as `field == true`, as `c.and`, `c.or` and `c.choose` read a boolean field, and typed so (`Rule | Term<boolean>`). Values that are not conditions (including malformed rules) are refused at construction; the method APIs require conditions or boolean fields, while `c.and`, `c.or` and `c.not` also accept booleans and choices between conditions, and a value that is no condition throws when held instead of reading as false. In the package root a place given as a condition throws `$.ok is a place, not a condition: write eq(place, true)` instead of `Cannot convert object to primitive value`.
  - `c.machine` with a state field named `kind` whose next value is a term no longer throws `A list is indexed by a term with $at(index), not with the index operator`.
  - `{ ...state.inner }` in a machine update brings the fields the nested object declares, as `{ ...state }` does, and so does a command that is an object. A spread of a record, a list, a sum, an optional value or a value that is no object is refused by `c.machine` (`Machine deploy spreads state.byName, but it is a record, whose keys are not fixed: …`) where it used to bring nothing and fail later as `Command 1 next state: $.inner.x: Expected a boolean`.
  - `verify`, `check`, `generate`, `test`, `evaluate`, `perform` and `performSync` handed another of Chisel's values than the one they take throw a `SpecificationError` saying so (`verify takes an implementation (what implement returns; of a specification, its implementation), not a specification`) instead of a `TypeError` from inside.
- 29fcc5a: feat: export `WrittenUpdate`, the type a machine's `update` answers
  
  A helper that writes one branch of an update (`{ state }` in one, `{ effects }` in another, chosen between with `c.choose`) had no name for what it returns. `WrittenUpdate<State, Command>` is exported from the full entry and `/runtime`, beside `MachineCommand`.
- e8c7bed: Rebuild the Windows Manyan executables with Zig 0.17.1, preserving non-SEH error handling and independently verifying both architectures. Use a separate release and cache namespace so existing binaries remain unchanged.

## 0.8.5

### Patch Changes

- dae73db: `verify` runs a decision written as a function (`{ kind: "callback", id, run }`, which `implement` takes as a case or as `model` where the input is one object) on every input of its case when they can all be listed, and holds each answer to what `perform` holds it to: the result's schema, the clauses and the protocol. It is `verified` where every input was run, `refuted` with the input it broke a clause or threw on, and `undetermined` where the inputs cannot all be listed, where the function answers a promise, or where the behavior declares a dependency it must call; it was `undetermined` in every case before. A `model` option written as such a function now type-checks without a cast.

## 0.8.4

### Patch Changes

- 1b03691: Restore support for Vitest 5.0 and 5.1.0–5.1.1 in the optional Vitest peer dependency.

## 0.8.3

### Patch Changes

- 7bc6d32: Say an ensures clause in fewer lines. `clause.only(name, answer, c.is({ ... }))` says the answer is given only when the condition holds (the other way round from `clause.never`), `clause.never` and `clause.only` take a `c.oneOf([...])` for several answers, and `c.is` of a list, `c.is([{ ... }, { ... }])`, holds when any of its conditions does, so a rule that needs "either of" stays out of `clause.always`.

## 0.8.2

### Patch Changes

- 943109f: A machine whose state holds a value shaped like a rule, such as `{ kind: "compare", operator: "==", left: 3, right: 4 }`, no longer fails with `$.saved: Expected an object` when its update writes that value back. The update template reads a copy of a rule as a condition only where the copy holds a term (a comparison with a term on one side, a quantifier over a term, a relation on a term, a connective of rules); a value without one is state data and is kept as written.
  
  A hand-written object with no term in it, such as a comparison of two constants or an empty `and`, cannot be told from state data and is read as data; write the condition with the term operators to have it read as one.
- d297a91: A behavior whose input is one object may write `input: c.object({ ... })` without wrapping it in `c.variants`, and `c.implement` then takes `model: input => ...` in place of `cases`: the function answers the result itself where the behavior declares no effects, and `{ result, effects }` where it does, and `model: c.todo(...)` leaves it to be decided. Values stay the plain object (no discriminant) in `perform`, example rows, generated rows and JSON; the analyses read it as a sum of one case named `input`. A behavior that takes a sum of cases is unchanged. Both the full and the lean entry take it.

## 0.8.1

### Patch Changes

- d5ae26e: A behavior may leave out `effects`. `perform` and `performSync` then answer the result itself instead of `{ result, effects }`, a model may answer `{ result }`, an example row writes `expect` as the result, and a conformance subject answers the result. A behavior that writes `effects` is unchanged; `performExecution` and `performExecutionSync` answer `{ result, effects }` for either. Both the full and the lean entry take it.
- 0df5308: `verify`, `explore` and `chisel equivalent` now refuse an implementation built by an older version (a case whose kind is `"rules"` or `"decision"`) with a `SpecificationError`, as every other entry that takes an implementation already does. Before, `verify` answered `undetermined` with the misleading reason "Use model() to make all constructions and decisions inspectable", `explore` reported the operation as one it could not run, and `chisel equivalent` said a case was not proved.
- 86bcb38: `wayTable` and `diagramFlow` now refuse an implementation built by an older version (a case whose kind is `"rules"` or `"decision"`) with a `SpecificationError`, as `perform`, `check` and `generate` already do, instead of drawing it as a hand-written callback.
- 59209c9: fix(deps): update dependency tla-ts to ^0.0.20
- 99cf0b2: fix(deps): update dependency @politty/zod to ^0.8.1

## 0.8.0

### Minor Changes

- 0335b08: Name what decides a case for what it is, so that "decision" stops meaning four things. The same inputs give the same answers and reports for an implementation rebuilt with this version.
  
  Implementations built with an older version are not supported: `perform`, `performSync`, `check`, `generate` and `modelChanges` refuse a case whose kind is `"decision"` or `"rules"` with a `SpecificationError` that asks for a rebuild, instead of running it as a callback or reporting its ways as complete.
  
  - The hand-written case body (`Decision`, `kind: "decision"`) is a `Callback`, `kind: "callback"`.
  - What `model()` (and `action()` with guards) builds (`RulesDecision`, `kind: "rules"`) is a `ModelBody`, `kind: "model"`.
  - `chisel diagram --kind decision` is `--kind flow`, and `diagramDecision`, `DecisionDiagram` and `DecisionDiagramOptions` of `@toiroakr/chisel/verification` are `diagramFlow`, `FlowDiagram` and `FlowDiagramOptions`.
  - The table `chisel diagram --kind table` writes is a way table: `decisionTable`, `DecisionTable`, `DecisionRow` and `DecisionTableOptions` are `wayTable`, `WayTable`, `WayRow` and `WayTableOptions`.
  
  The fields `decision` and `rules` of the JSON report keep their names.

### Patch Changes

- 88a9f68: Read a `c.choose` between conditions or booleans as the condition it chooses where a condition is expected: as the condition of another `c.choose`, or an argument of `c.and`, `c.or`, `c.not`, `c.implies`, `c.iff` and `c.ite`. It used to be taken for a rule that nothing satisfies, so the run always took the `no` branch (or, under `c.not`, always the `yes` one) without an error. A branch that is neither a condition nor a boolean is now refused where the model is written. A choose nested so deep that its condition would hold more than 256 comparisons is refused as well, and so is a place of the input as one of its branches (write `.$eq(true)`).
- 8918343: Add `c.compareWith(implementation, { reference, project?, where? })`, which runs a model and an existing function on every input of the behavior's schema and reports the inputs they answer differently. A schema that cannot be listed whole is refused rather than skipped; `where` narrows the inputs, `deps` fixes the model's dependencies and `limit` bounds the inputs.
- 688d68c: Add `c.is`, a condition written as the values it expects (`c.is({ owner: "application", appId: "other" })`; fields it leaves out may hold anything, a value may be `c.not("absent")` or `c.oneOf([...])`), which stands in the place of a rule in `c.cond` and `c.choose`, and `clause.never(name, condition, answer)`, which says an answer is never given when the condition holds of the input. `c.not` of a string, number or bigint now makes the value to avoid instead of being refused. `c.is` and `c.oneOf` are exported from the full entry and `@toiroakr/chisel/runtime`.
- b7fbd78: Listing the values of an array (`domainOf`, used by `check`, `generate`, `world` and the machine checks) no longer takes time in proportion to the cube of the longest length: an array of at most 4000 elements took 10.6 s to list and now takes under a second.
- 4e22c20: Export `SchemaTerms<typeof Schema>`, the type of the terms a `refine` callback is handed for a schema, so a helper that builds a rule from them types its parameter instead of using `any`. `TermOf<T>` (one field) was already exported.
- e7e449e: `c.fields(keys, schema)` takes the names and one schema they share and keeps the names in the type (`Record<"A" | "B", T>`), so a state with one entry per name is read as typed terms (`state.tables.A.here`) and `c.Infer` gives the state of a trace without a hand-written interface or casts. The form that takes a shape of different schemas is unchanged.
- 6675e1a: A machine update can spread the state (`{ ...state, step: "y" }` keeps every field it does not name), a condition written where a value is expected is read as the boolean it holds as (a `boolean` field takes `state.a.$gte(2)` without `c.choose(…, true, false)`), and a `boolean` field given as it stands to `c.not`, `c.and`, `c.or`, `c.implies`, `c.iff` and `c.choose` is read as the condition that it is true, where it answered wrongly without an error before.
- 2ffbe72: `simulateMachine` takes `collect: "reached"`, which lists in each goal's `traces` the trace of every run that entered it (not only the first), and a string `seed`, folded into the 32-bit seed so a model can be named by its own text.
- 6f5d036: Add `site<Context>(name)` and `mutant(site, replacement)`: a mutation site is declared once with the type of its context, used both where the machine names the place and where the mutant replaces it, so a mutant's argument is typed by the declaration instead of an interface written beside each mutant. `mutationSite` is unchanged.
- 148d2bf: `verify` takes `mutants`: changes written by hand to the places of a model named with `mutationSite`, each reported as `killed` (with the input that breaks the answer's schema, a clause or the protocol), `survived` or `undetermined`, over the same inputs the model itself is verified on. `model` keeps a place's name on the copy it makes.
- 9867ffe: Add Vitest matchers `toBeVerified`, `toBeHeld` and `toKillAllMutants` (`@toiroakr/chisel/vitest`) that print the decision, the failing clause and the counterexample one field per line, and the plain functions they are made of (`@toiroakr/chisel/matchers`). Vitest 5 or later is an optional peer dependency.

## 0.7.1

### Patch Changes

- df21d3a: `c.implies` and `c.iff` are typed as returning a rule when both sides are rules, as `c.and`, `c.or` and `c.not` already were, so `clause.always` takes them without a cast. A `true` or `false` on either side keeps the wider type.

## 0.7.0

### Minor Changes

- fa7cfc4: Explore repeatable external writes in native and TLA+ interleaving checks and CLI declarations. Native counterexamples identify each external write by index. Lean safety certificates now prove that resetting the version after an external write preserves replay.
- 79962a6: Pass `faults: true` to native or TLA+ interleaving checks to explore effect failures and crashes between shared writes. Lean safety certificates now compare fault schedules across individual effects, including guard refusals and lost emissions.

### Patch Changes

- c50a88f: Draw the explanations a specification already carries. `machine` takes a `description`, drawn as the title of the state diagram and written under the heading of `chisel docs`. The description of the state object goes first in the legend, and each described command that has an arrow is listed with its text beside the figure. A law (`invariant`, `transition`, `reach`) takes a `description` among its notes, written by `chisel docs` and `chisel explain` and carried by a counterexample beside `authority` and `limits`. The flowchart of a model takes the behavior's description as its title.
- 97a8ac6: Extend Lean interleaving safety certificates to compare external writes mixed with failures, crashes and guarded writes. Check replay from fixed queues and weak fairness for copies.
- b868fe4: Extend Lean interleaving safety certificates to check failure and crash traces when copies switch at command boundaries. Replay preserves the state, pending queues and outcome history.
- 210a552: Keep distinct interleavings and terminal states when their JSON representations coincide. Include negative zero when enumerating interleaving starts and proof inputs. Preserve the sign in CLI counterexamples for replay. Safety certificates now prove that every translated successful-effect prefix replays from the same start, even for cyclic emissions.

## 0.6.0

### Minor Changes

- ccd38fc: Word state diagram arrows in the specification's own names and say whether they are exclusive and exhaustive. `specifyMachine(machine, { conditions: { "stock is missing": state => … } })` names a condition once; an arrow is worded by the names that tell the arrows of one box and command apart, and the figure carries a table of definitions (`Diagram.definitions`, `// definition` comment lines). A condition of several members is printed as a structure, a heading `all of` / `any of` and one line per member with nested groups indented, on the arrow and in the `// guard` comment, and `--guard-limit` cuts it at a group boundary and ends a cut group with `…` (replacing `and …` / `or …`). `Diagram.checks` and `// check` comment lines count, for every box and command with several arrows, the states, how they split, and the overlap and gaps of the conditions as drawn, with an example state in a `// note:` warning. The legend gains the `groups` and `definitions` keys (`legendText`, `--legend-words`), and the `chisel-explain` skill now prefers the specification's names over per-arrow summaries.
- 6def9d2: Add `proveInterleavingSafety` to check invariants for any finite number of copies in Lean, including interruptions between writes, declared failure states and explicit environment changes. Compare compiled expressions with native answers across the finite domains.
- a3fa545: Add `proveInterleavingCompletion` to the verification entry point. It generates and checks a standalone Lean proof of weakly fair completion for any finite list of commands from a small enumerated machine.
- db22005: Extend `proveInterleavingCompletion` to plans that vary by state and recursive emissions with a finite bound that holds under concurrent updates.

## 0.5.1

### Patch Changes

- 3f303b0: Compare reachable interleaving configurations and transitions with the TypeScript model for the specified copies. Return `undetermined` if a successful TLC run lacks a complete graph comparison. Validate multiline laws and report an inconclusive result when a native value contains negative zero.
- 9e363e1: A double quote in the DOT output of `chisel diagram` is kept as `\"` in an arrow's label, a box's label and the legend, instead of being turned into a single quote, so a label reads the same as the `// guard` line of its arrow (`$.state.phase == "issued"`, not `'issued'`).
- 9deb05f: The `chisel-explain` skill no longer tells the agent to label its plain-language sentences as its own ("in my words", "say which wording is yours"), and no longer has it translate or reword the figure: the figure and its legend are drawn as chisel prints them, in the language of the specification's own `describe` and `labels` texts (AI-translated arrow labels were found overlapping or ambiguous). A state diagram is drawn with `dot -Tsvg` (the skill explains the amber loop arrow that lists the commands leaving a box as it is), and `mmdc` is kept for the decision, data and sequence diagrams. The per-arrow summaries stay beside the figure, cover all alternatives with their count and use only the specification's terms.

## 0.5.0

### Minor Changes

- 2f8145b: Breaking: the state diagram (`chisel diagram`, kind `state`; `diagramMachine`) is now Graphviz DOT only, drawn with `dot -Tsvg`. The Mermaid output is removed together with `--format` and the `format` option (`--format` is now an unknown option that the CLI warns about and ignores), and so are the yellow note boxes and the `%% stays` lines; a command that leaves a box where it is is one loop arrow on that box, one command to a line. The comment lines the command writes after the figure (`note:`, `violated:`, a machine's heading, `guard …`) start with `//` instead of `%%`, since `%` starts no comment in DOT. The legend's `loops` wording key is replaced by `loop`, and `initial` and `terminal` keys are added.
  
  A box is coloured by what the model says of it: blue where the machine starts, grey for a state it passes through, green for an end no command leaves, red for a box that breaks a law, and a dashed outline for a box also reached when a write fails. The legend has a row for each colour the figure uses, and the fonts are monospaced, a list from IBM Plex Mono through JetBrains Mono, SF Mono and Menlo to the generic monospace. The decision, data and trace diagrams stay Mermaid.

### Patch Changes

- f7afd44: Compare the initial configurations, effect outcomes, transitions, preconditions, goals and terminal predicates in the generated TLA+ with TypeScript before checking a machine. Limited validation now samples across commands as well as states. For enumerable interleavings, check that the scheduler offers both actions for each copy when all actions are enabled.
  
  Report an effectful goal as `unreached` after exhaustive exploration when full validation also rules out a witness hidden between effects. Keep uncertain goals `undetermined`.
  
  Check each effect's failure state before any write, including in interleavings. Preserve the command and its arguments when exporting a TLA+ precondition counterexample as ITF.

## 0.4.35

### Patch Changes

- 6d1fabb: `chisel diagram` writes the raw value after the label in the `%% guard` lines (`field (unique) [s10100]`), so a condition can be matched to a counterexample or a `chisel docs` table; the arrow text keeps the label alone.

## 0.4.34

### Patch Changes

- 338cb72: `chisel diagram` words a nested field a condition reads (for example `h0.A`) by its enum labels or its `describe` text, or by the nearest described parent, in the arrows and in the `%% guard` lines, instead of by its path and raw values.
- 46f4793: `replayMachine` now answers `undetermined`, with the reason `checkMachine` gives, when `initialFrom` holds more candidate starts than `domainLimit`, instead of throwing a `SpecificationError`.

## 0.4.33

### Patch Changes

- 051b6aa: The `chisel-explain` skill now has the agent say what each arrow's condition means in words (the whole set of alternatives and their count), decoding codes such as `s10100` from the specification or saying the specification does not describe them, beside the whole condition.

## 0.4.32

### Patch Changes

- eb89718: Stop treating one language specially. The CLI help, errors and report text (the `check`, `generate`, `run`, `verify` and machine commands, the "before measuring" advice, the reasons rows carry, progress lines and the generated rows' comments) are English, the class names of an optional field are `absent` and `present`, and the `chisel-explain` skill states what each certainty word (`proved`, `exhausted`, `sampled`, `assumed`, `refuted`, `unestablished`) means and asks the agent to write them in the language of the conversation with one fixed word per meaning.

## 0.4.31

### Patch Changes

- adad19d: `chisel diagram --guard-limit` now keeps on a cut condition the field that takes the fewest values (a plain either/or field such as a flag) before a field with many values, so sibling arrows read `[a flag = false and …]` instead of two fields that merely happen to rule the other arrow out.
- 021bbbb: `chisel diagram --legend-words` prints the English wording of the legend as a JSON object under the keys `--legend-text` takes, so it can be translated into any language and passed back. The package no longer ships `skills/chisel-explain/legend.ja.json`. `{fields}` in the `fields` line stands for the list of the box's fields.

## 0.4.30

### Patch Changes

- 2ae2aec: `chisel diagram --guard-limit` now cuts a long condition at its first connective: it keeps the first field of the shortest condition and writes `and …` where more fields of that condition follow, or `or …` where it is complete and other conditions of the arrow follow. The whole condition stays in the `%% guard` line, and the legend sample is `command [a = b and …]`.

## 0.4.29

### Patch Changes

- 41a198b: `chisel diagram --guard-limit` now writes what a cut condition hides: `and …` where more fields of the condition shown are left out, `or …` where other conditions of the arrow are, and both where both are. A condition the limit would cut but that is whole as shown gets no marker. The legend's cut row shows both forms, and the Japanese legend set in `skills/chisel-explain` says what each means.

## 0.4.28

### Patch Changes

- 9ceec07: `chisel diagram` writes a condition on an arrow whole by default, with only the fields that tell the arrow from the others, and adds a `%% guard` line with the whole condition for every guarded arrow; `--guard-limit <n>` brings back the cut (keeping the fields that decide). The yellow-box legend now has one row per form the figure uses (`command`, `command, effect failed`, `command, died after effect N`, `command (no change)`), and the `chisel-explain` skill reads the whole condition from the `%% guard` lines. The yellow box now lists the form of what stays in a box (`command, effect failed`) once, not each command's name; the names are in `%% stays` lines. A yellow box shared by several boxes has no heading any more, so the `shared` legend key is removed (a `--legend-text` file naming it is refused as an unknown key).

## 0.4.27

### Patch Changes

- 5d833f5: A state diagram's legend can be drawn as a separate image: `legend: "only"` (or `chisel diagram --legend only`) makes the text the legend alone, as a flowchart whose rows line up as samples and meanings, and `chisel diagram --legend-out <file>` writes it beside the figure; `--legend-text <json file>` words it. The skill `chisel-explain` now says how to make the output readable for the person and in their language (edit a copy, keep the raw output, compare the arrows, look at the images), and ships `mermaid.json` (also exported as `diagramStyle`) and a Japanese `legend.ja.json`.

## 0.4.26

### Patch Changes

- 642ab6f: The legend of a state diagram is now a key: one entry per mark the diagram uses (box, arrow with a command name, `command [field = value]`, `…`, `counterexample N -`, the box that lists commands that stay, dashed box, red box), each drawn as itself with its meaning beside it, and an entry for the arrow whenever the diagram has one. The commands that leave a box as it is are listed in a yellow box joined by a plain arrow instead of a `note`, whose text Mermaid 11 draws outside its box, and the arrows of a counterexample are labelled `counterexample 1 -` because a second colon made Mermaid refuse the diagram. `legendText` gains `arrow`, `cut` and `counterexample`.

## 0.4.25

### Patch Changes

- 7369af6: `chisel diagram` now words the condition on an arrow by the `describe` text of the state or command field and the `labels` of the enum value (`advance [migration 1 ships a script = true]`, `advance [not restricted]`) instead of the raw field name and value, and the function root gains `describe(schema, text)` so a model written against it can describe its fields and the cases of its input, which a decision table then shows as the condition.

## 0.4.24

### Patch Changes

- b3031ee: `chisel diagram` now writes the legend lines that need no sample of a style (what a box, a note and a guard mean) in one box, one line under another, instead of one box per line side by side, so a legend with several lines no longer widens the figure and shrinks the diagram.

## 0.4.23

### Patch Changes

- e86cc8e: `chisel diagram` (state kind): the guard legend no longer holds a double quote, which Mermaid could not read inside a state name, so the diagram is drawn again. A guard longer than the limit is cut to the first two fields of its shortest condition and an ellipsis instead of an `or N more` count. Boxes that leave the same commands where they are share one note headed `the same in <boxes>:`. `legendText` takes `guards` and `shared` to word the new text.

## 0.4.22

### Patch Changes

- 9f7fd31: `diagramMachine` and `chisel diagram` write a command that returns to the same box (and, with `showRefusals`, one that changes nothing) in a note beside the box instead of as an arrow back to it, which Mermaid draws as a line cut off from the box. A new `legendText` option replaces the English wording of the legend.

## 0.4.21

### Patch Changes

- 6e1e4b8: `chisel diagram` writes a guard after a command when two arrows leave one box with the same command, naming the fields of the whole state and command (including those the view hides) that decide between them, e.g. `advance [hasScript = true]`. A guard is left off where the state does not decide between the arrows, and one longer than 120 characters is cut to its shortest case and `or N more`; the legend explains the brackets.
- 12ebcff: The decision table words a case by its `.describe(...)` in the Condition column and writes the result as the answer's value without `result=` or empty `effects=[]`.

## 0.4.20

### Patch Changes

- 6d273e3: `chisel check` and `chisel diagram --kind examples` now use a bare exported `c.examples(...)` as the examples of its behavior when no specification names that behavior, instead of pairing the behavior with an empty example set.

## 0.4.19

### Patch Changes

- e0dafb9: Add `chisel diagram --kind examples` and `exampleTable` in `@toiroakr/chisel/verification`: the rows of `c.examples` as a Markdown table for each case of the input, with only the fields that change from row to row as columns, a field with one value in every row written once above the table, and the rows whose answer is still a `todo` named under it. Update the `chisel-explain` skill to use it.

## 0.4.18

### Patch Changes

- 8761337: Add `chisel diagram --kind table` and `decisionTable` in `@toiroakr/chisel/verification`: a Markdown decision table with one row per way of each case of the input (the condition that selects it, its result, and whether an example row takes it). A case the implementation does not write, a `todo` and a case decided by code that is not a `model()` are rows of their own, so an input no rule covers shows. Update the `chisel-explain` skill to use it.

## 0.4.17

### Patch Changes

- 088151f: `chisel diagram` (state diagrams) now draws a legend that explains only what the diagram contains (plain, dashed and red boxes, a loop arrow, and what the values in a box are), writes a box as its values alone instead of `field=value`, and uses an enum's `labels` for a value and a field's `describe` text in the legend. Pass `legend: false` to `diagramMachine` to leave the legend out.
- 4cfb2ab: The `chisel-explain` skill now says which form to show for which question (a decision table, a state diagram with a legend, a list of laws with how sure the check is, a table of the fields that change between examples, a timeline only for a real violation), never to paste identifiers as sentences, to read the definition before rewording it and mark the rewording as its own, and the fixed words for how sure a check is.

## 0.4.16

### Patch Changes

- eeef3d3: Teach the `chisel-explain` skill to draw: pick the diagram kind from the question, fold the states into a view the reader thinks in, change the view (not only the limit) when a diagram is refused, ask the reader whether each state and arrow is right, and always use the output of `chisel diagram` and `--out-sequence` instead of a hand-drawn picture.
- d9bc481: Add `diagramData` (in `@toiroakr/chisel/verification`) and `chisel diagram --kind data`: the objects and sums the schemas declare as a Mermaid entity-relationship diagram, with each field's constraint in words, nested objects, lists and sum fields as edges, invariants over several fields as notes, and a refusal above the node limit.
- 0d35dc7: Add `diagramDecision` (in `@toiroakr/chisel/verification`) and `chisel diagram --kind decision`: the choices of a `model()` as a Mermaid flowchart, with each condition a diamond, each result a box, ways no example takes drawn dashed and ways no input can take greyed out, and a refusal above the node limit.
- e8d59d6: Add `diagramTrace` (in `@toiroakr/chisel/verification`) and `chisel model-check --out-sequence`: a counterexample as a Mermaid sequence diagram, with each command an arrow, each effect a participant (a failure or a death marked), the changed state fields as notes and the broken law as the last note, and a refusal above the step limit.
- 96b079c: The translation validation of `checkMachineTla` and `checkInterleavingsTla` now compares each translated invariant with TypeScript, on the reachable states it walks. A translation that reads an invariant as broken where TypeScript holds it, or as held where TypeScript breaks it, is a `mismatch` naming the invariant and the state (`at state 2 TypeScript reads the invariant bounded as TRUE and the translation as FALSE`), where before only `Step` and the two domains were compared and such a fault gave a wrong `held` or `broken`. The walk stops at `validationLimit` states, and `checkInterleavingsTla` validates only where the commands can be enumerated; the report's `validation.status` says whether every reachable pair was compared (`validated`) or a spread of them (`sampled`).

## 0.4.15

### Patch Changes

- d8b5c68: Add `diagramMachine` (in `@toiroakr/chisel/verification`) and `chisel diagram`: the reachable states of a machine as a Mermaid state diagram, with the states folded by a `view` (`--view phase` on the command line), commands as arrows labelled with their preconditions, states that break a law styled apart with the shortest run to them, failed and died effects drawn as arrows, and a refusal above the node limit that names the way out.

## 0.4.14

### Patch Changes

- 440860e: `checkRefinement` keeps far less per state (the key and the way back, not the state and its steps; the trace of a counterexample is rebuilt by running its commands again) and takes `symmetry`, `fingerprint` and `sampleStarts` (with `seed`) as `checkMachine` does. With `symmetry` the map and the update are held to the declared symmetry on a sample of the states explored. `fingerprint` makes a `held` answer probabilistic (`report.fingerprint` gives the collision bound), and `sampleStarts` never answers `held`.

## 0.4.13

### Patch Changes

- e7df1f1: Ship an agent skill, `skills/chisel-explain/SKILL.md`, for explaining what a check guarantees: it starts from `chisel explain`, restates only the claims with their evidence level, asks which bug classes matter and which example cases are right, goes through the changes no law noticed, ends with what was not checked, and lints the written report with `chisel explain --lint`.
- f001fb1: `chisel explain <file> --lint report.md` (and `lintOverclaims(text, explanation)` in `@toiroakr/chisel/verification`) checks a written report against the explanation: it lists each sentence that says `no bugs`, `bug-free`, `zero bugs`, `correct for all inputs` or `guarantees correctness`, uses a universal word (`always`, `never`, `every`, `all`, `whenever`, …) without saying what the search reached, or names a law whose evidence is only sampled, assumed, refuted or unestablished without saying so, and exits 1 when there is one. With several machines in one file, `--name` picks the one the report is checked against.
- d5f9d1d: `checkMachine` now draws, for a command field whose domain is too wide to list, the numbers the machine's invariants, transitions, preconditions and goals compare with, and each one's distance from a number a start state holds (value minus it, value plus it, it minus value), capped at an eighth of `domainLimit` and drawn only when the plain domain is not already exhaustive. An invariant such as `x != 123456789` over a command field of 0 to 1e9 is broken by the one command that reaches it, where the search used to answer `undetermined` at `maxStates`.

## 0.4.12

### Patch Changes

- c2ba962: `chisel explain --mutate` now says, for each invariant, transition and precondition, which changes to the update it rejected (`Claim.noticed`), lists the changes only something else refused (`Sensitivity.noticedElsewhere`), and words each change no law noticed as a sentence: "if the guard `$.state.phase == "draft"` used `!=` instead of `==`, nothing would notice" (`Sensitivity.gapSentences`). A law that rejected none of the changes tried says so.

## 0.4.11

### Patch Changes

- da7ed1e: `chisel explain --examples` (and `explainMachine(specification, report, { examples: true })`) shows a concrete case of each invariant and precondition: a state an invariant allows with the commands that reach it, and for each precondition a command it accepts and one it refuses with the state before and after. A precondition no examined state accepts is reported as vacuity only when the search was complete (every state, every command value, every effect succeeding); otherwise the scope says what cut it.

## 0.4.10

### Patch Changes

- ca20414: Close two gaps with Quint's tooling. `toItf(trace, { mbt: { command } })` (`chisel model-check --out-itf <file> --mbt`) writes `mbt::actionTaken` and `mbt::nondetPicks` into every state of a counterexample, as `quint run --mbt` does, so a model-based-testing driver can follow it. Each entry of `simulateMachine`'s `reached` now carries `observedIn`, the number of runs that entered the goal, which `chisel model-check --simulate` prints as `entered in N of M runs`.

## 0.4.9

### Patch Changes

- e433605: Add `append(list, item)` to model expressions: it answers the array with one element added at the end, so a machine whose state holds a list can record a new element. The TLA+ translation writes it as `Append`.
- ebce7d2: Add `chisel explain` and `explainMachine`, which state what a machine check guarantees: each law in words with its evidence, goals never reached, mutation gaps and what was not checked.
- 5d8d63c: Add `scenario(machine, start).then(command).expect(name, condition).run()` to `@toiroakr/chisel/verification`: it runs a command sequence from a state and holds the state after a command to a condition, failing with a `ScenarioFailure` that names the command and the state.
- e2e7e1d: `proveMachine` with the default tla backend no longer answers `Invalid string length` for every obligation when an invariant is not inductive. It first looks for a state that keeps the invariants and a command that breaks one, and returns it as `induction` (as the Lean backend does) with a reason naming the invariant, instead of asking the prover for an obligation that has no proof. Where the prover itself runs out, the reason now says so instead of `Invalid string length`.

## 0.4.8

### Patch Changes

- 24c973b: Write the mutants of a machine by hand and accept the gaps of the automatic ones. `mutationSite(name, template, context?)` names a place in a machine (an expression, a record, a rule, in `update` or in the `where` and `derive` of `initialFrom`) without changing it, and `checkMachine(specification, { mutants: { name: { site: replacement } } })` replaces the named places and reports each mutant as killed, a gap, equivalent or undetermined, ahead of the automatic changes when `mutate` is also given. `checkMachine(specification, { mutate: true, accepted })` (`chisel model-check --mutate --accepted <file>`) records a reason for a gap that is fine as it is, keeps it reported as a gap with `accepted` set, and no longer fails the run for it.

## 0.4.7

### Patch Changes

- aa110b5: Add `select` to `@toiroakr/chisel/runtime` and `@toiroakr/chisel/full`, beside `cond` and the record form of `ite`, which the package root does not hold either: `select([[when, value], …], otherwise)` answers the value of the first condition that holds, where a value is a boolean, a rule, or a record of them nested to any depth (one record of flags per table, say), declared as a type alias or an interface. It chooses every field the way a chain of `ite` would, folding constants, and throws when the branches name different fields or join a record to a constant. `cond` stays for model expressions, since it cannot tell a record of booleans from a model that builds one.

## 0.4.6

### Patch Changes

- 6a61718: Add `and`, `or`, `not`, `implies`, `iff`, `ite` and `cond` to `@toiroakr/chisel/runtime` and `@toiroakr/chisel/full`, and let `and`, `or`, `not` and `choose` of the package root take `true` or `false` as well as a rule; the package root also newly exports `implies`, `iff` and `ite`, which fold constants the same way. A constant is folded away where the rule is built: `and(true, x)` is `x`, `and(false, x)` is `false`, `or(true, x)` is `true`, and `choose(true, a, b)` is `a`, so a machine that joins conditions in a loop no longer writes its own constant handling. `ite` of the runtime and full entries also chooses between two records of booleans field by field (the package root's `ite` takes single conditions only), and `cond` picks the result of the first condition that holds from a list of condition and result pairs. Called with rules alone, the root's `and`, `or` and `not` build the same rules as before, and the runtime and full entries type such a call as a rule, so `$all(item => and(...))` still type-checks; a rule made without the methods of a condition (a copy, or one a schema holds) is accepted anywhere a rule is, `ite` included, and comes back with them.
  
  Add `fields` and `at` to the same entries for a state whose field names are chosen at run time: `fields` builds the object schema from a record of schemas, and `at(state, "table", "here")` reads a field by name as a term that can be compared, without casting the state. A name the state does not hold reads as absent, also where `Object.prototype` has it (`toString`), in the interpreted and the compiled reader alike.
  
  Make a start of an `initialFrom` schema that carries many objects with an invariant of their own much less likely to be refused: each such object is drawn again where it stands, up to a number of times shared by one draw of the start that grows with the objects, array elements and record entries that carry an invariant, so a state of forty lawful shapes no longer fails with "drew no start that meets where" in practice. A schema whose invariant no value keeps still ends with that error after its bounded retries, as before.

## 0.4.5

### Patch Changes

- cfce7b3: `check` and `generate` combine classes of two input fields only where the body of the case can make their decisions meet. For a case implemented with `model`, each field of the answer is read for the input fields it turns on (through its choices, arithmetic, dependency calls and binds); fields read by one answer field, or by answer fields sharing an input field, form a group, and fields in different groups (a shipping fee and a tax rate written to different fields) owe no pair, so a row varying both adds nothing the rows varying each alone do not. Where the body cannot be read (a hand-written `action` run, a whole-input read, a construct or a choice at the top of the answer) the case owes exactly the pairs it owed before. `measures.pairs.groups` (in `check --json`, optional in schema version 2, and printed by `chisel check` as `pair groups`) lists the groups read per case and the cases that were not read.
- d329b5f: `abstracts(name, detailed, coarse, { map })` declares a coarse view of a detailed machine, and `checkRefinement` checks that it is sound: every start maps to a coarse start, every reachable state maps to a coarse state, every step is a stutter or a step of the coarse machine, and every terminal outcome of the coarse machine is reached. `broken` says which obligation failed and carries the shortest detailed trace (and, for an unsound step, the coarse step it breaks; for a missing terminal outcome, the coarse states no detailed state maps to); a cut-off search or a command domain not all enumerated is `undetermined`, never `held`.
  
  `specifyMachine(machine, { assumes: [assumes("approval", abstraction)] })` lets a larger machine hold the coarse machine in a state field instead of the detailed one, searched with the coarse machine's fewer states. `checkMachine` runs the refinement check and reports it in `report.assumes`; a result that held is `held` only if the refinement is `held`, otherwise `undetermined` with the reason (`refinements: false` leaves the check out and the report says `not run`). `chisel model-check` prints it, and `proveMachine`, TLA+, Lean and `checkInterleavings` refuse a specification with `assumes`. A machine without `assumes` answers exactly as before.
- 639fa9d: `checkMachine` takes `slice` (`chisel model-check --slice`), which leaves out of the search the state fields that no checked law can depend on. A field is left out when no invariant, goal or transition reads it, no guard or command choice reads it, and no kept field's update reads it. States that differ only in left-out fields then count as one state, so the search is smaller.
  
  `report.slice` is `{ kept, dropped }`. The answer and the shortest counterexample are the same, and the counterexample is a run of the full machine. A bounded field, or one computed by anything but a copy, a constant or a choice (a counter, say), is kept. Where a law or the update cannot be read, or the machine declares `requires`, `terminal`, liveness, columns, symmetry or interleavings, every field is kept and `slice.reason` says why. `proveMachine`, TLA+ and Lean output are not affected. It is off by default, and without it no answer or count changes.
- f7f2118: `checkMachine` takes `stateSpace` (`chisel model-check --state-space`): the report then carries `stateSpace`, which breaks the states reached down by field. For each field it gives the values the field took, how many times it multiplies the states, whether no command writes it but back as it was, and whether a rule reads it (an invariant, transition, requires, goal, terminal or liveness property, a column, the update of another field or the starts or the state schema's own invariants); a field nothing reads, and that took more than one value, gets a line of advice, such as `retries takes 10 values and no rule reads it, so it multiplies the states by 10: leave it out of the state or give it fewer values`. A field is `unread` only where every place that could read it was read; anything unreadable leaves it `unknown` and gives no advice. Off by default, and without it no answer, counterexample or count changes (with it the starts are searched in one queue, so a broken search of grouped starts can count fewer states).

## 0.4.4

### Patch Changes

- a86bf75: `initialFrom` takes `derive`, fields of the start computed from the drawn ones, so a relation between fields needs no rejection sampling; the rejection error names the fields `where` reads and how many starts were drawn.
- 707a722: `checkMachine` takes `sampleStarts` and `seed` (`chisel model-check --sample-starts N --seed S`): where the starts of `initialFrom` are too many to list, it draws that many with the draw `simulateMachine` makes and searches each exhaustively. A violation is `broken` with its shortest trace; otherwise the answer is `undetermined`, never `held`, and `report.sample` (starts searched, candidates, seed) and the reason name the sample size, the number of candidates, the states searched and the seed. Without the option nothing changes.
- 63d5c0d: `simulateMachine` and `checkMachine` step a transition that chooses among many leaves about 3.6 times faster: the compiled transition asks each guard once per scope of a run and finds the first guard of a `choose` chain once for every chain that shares it, instead of once per leaf. Answers, counterexamples and the step budget are unchanged.

## 0.4.3

### Patch Changes

- c2310e2: A machine reads a list element by a value of the state: `state.steps.$at(state.i).done.$eq(true)`, where only a constant index (`state.steps[0]`) worked and `state.steps[state.i]` threw `Cannot convert object to primitive value` while the machine was built (it now throws a message naming `$at(index)`). A machine that walks a list by a position in its state is checked to the same answer as the one written with one branch per index. An index outside the list reads as absent, as a constant index does: a comparison holds, and a value written into the next state fails its schema. `checkMachineTla` translates it to a sequence selection guarded by the range, and `proveMachine(specification, { backend: "lean" })` answers `undetermined` naming the construct. A term written with the index operator on a list kept failing, with the clearer message; everything else that did not use `$at` is unchanged.
- 7ae9c17: `checkMachine` keeps a state's key and the way back to it (parent, command, outcome) instead of the state and every step of its run: a state of plain data waits in the queue as its key only (with liveness the state objects are kept), and a counterexample's steps are rebuilt by running its commands again from the start, so every report is unchanged. On a deploy flow of 4 tables of 4 flags the heap in use falls from 1,693 to 153 bytes per state. `maxMemory` (bytes; `chisel model-check --max-memory <MB>`) answers `undetermined` with the states reached once the heap passes it, instead of running out of memory, and `fingerprint: true` (`--fingerprint`) keeps a 128-bit hash per state as TLC does, with `fingerprint: { bits, collisionBound }` in the report saying the answer is probabilistic. The default stays exact.
- ec848e0: `checkMachine` no longer overflows the stack when the starts form hundreds of thousands of groups (`Maximum call stack size exceeded` from a `Math.max` spread over the groups). It keeps only a small summary of each group and searches again the one group a counterexample or a goal's trace comes from, and finds a start's position in `initial` through a table, so a million groups answer in a few seconds. Every answer is unchanged.
- c913ee7: A machine can give its start as `initialFrom: { schema, where? }` instead of listing `initial`. `simulateMachine` draws a start from the schema for each run and reports it in the counterexample; `checkMachine`, `checkMachineTla` and `proveMachine` enumerate it within `domainLimit` and otherwise answer `undetermined` naming the number of starts (`toTla` throws that message). `replayMachine`, `checkInterleavings`, the ITF export and the REPL list the starts the same way and refuse a machine past `domainLimit`.
- 9535a10: `toItf` writes the status the run had (`status: "ok"` for a run that held, `violation` for a counterexample) and, given the state `schema`, Quint's `#map`, `{ tag, value }`, `#set` (`sets`) and `Some(...)` picks; `fromItf` reads them back (with `schema` for sums), so a trace from `quint run --mbt` replays in `replayMachine`. `chisel docs` lists at most 50 initial states and says how many it left out.
- 9b7f7f5: `specifyMachine` takes `symmetry`, a declaration of interchangeable names (the keys of an object in the state, a string in the state, a string in a command), and `checkMachine` then explores one state of each orbit: a deploy flow of 3 interchangeable tables went from 896 to 192 states (8,192 to 570 for 4 tables), with the same answer. A counterexample is replayed on the machine's own states and keeps its length. The declaration is checked on a sample of states and commands, not proved, so a `held` answer is conditional on it: a law that tells the items apart on the sample is refused where it is written, naming the item, and an update that does is reported by the check as `undetermined`, naming the command and the permutation. `liveness` and `columns` are refused together with `symmetry`, and `--jobs` is not used with it, since parallel groups of starts would count one orbit twice. A machine without `symmetry` is searched as before.
- 89339eb: `checkMachine` searches starts that differ in a field no command changes (a deploy flow's list of steps, its configuration) one group at a time and drops a group's states when it is done, so the search holds the largest group instead of the whole space: on 24 groups of 4,096 states the live heap peaks at 1.5 MB instead of 18.6 MB. A field is constant only when the machine's update provably writes back what it read; otherwise it is variable and the machine is searched in one queue as before, as it is with `liveness`, `columns`, a limit that cuts a group, or states past `maxStates`. The report is the one the single queue gives (the same counterexample, goal traces, and, when held, the same `states` and `transitions`; a `broken` report counts every group searched through) and adds `groups: { count, largest }` when there was more than one group. `chisel model-check --jobs <n>` (`checkMachineParallel`, `checkMachineGroup`) searches the groups in worker threads with the same report whatever `n` is.
- cb4d8f9: `checkMachine` steps a machine 3.6 times faster (a deploy flow of 102,400 states: 3,902 states per second before, 14,219 after), with every answer, counterexample and count unchanged. The update expression, the invariants and the preconditions are compiled into closures once, plain data is compared and keyed without the general path's bookkeeping, and a state that a command left as it was is neither parsed nor keyed again. A model that calls a dependency or walks a list, and a run with an observer, take the general path as before; a bundle that only runs a model carries none of the new code. `npm run bench:machine` prints the states per second so that a later slowdown is visible.

## 0.4.2

### Patch Changes

- a806f56: `checkMachineTla` and `checkInterleavingsTla` now take a `fold` whose accumulator is an integer or a boolean with invariants (such as `c.int().min(0).max(100)`): the check is written inside the recursive operator on every value it is handed, so a step that leaves the range is an evaluation error and the result is `undetermined`, never `held`.
- d3a9886: `checkInterleavingsTla` (and `chisel model-check --engine tla` for declared interleavings) now takes a machine with an optional command field, as `checkMachineTla` does: it was `undetermined` (`TLA+ translation does not support optional command fields`) and is now `held` or `broken`. It also compares its translation of the machine's step with the TypeScript evaluation, like `checkMachineTla`: a translation that disagrees is `mismatch` (with `validation` and `mismatches` in the report), one that could not be compared is `undetermined`, and it takes the same `validationLimit` and `validate` options. Machines whose commands cannot be enumerated within `domainLimit` are checked as before, without the comparison.
- c74909d: `chisel model-check --out-itf` now writes the counterexample of a liveness property: `toItf` writes the lasso's loop as ITF's `loop` (the state it returns to, `counterexample.loopState`), and `fromItf` reads it back. A finite counterexample is written as before.
- bdfd86c: `chisel model-check --engine tla --out-itf <file>` writes the TLC counterexample as an ITF trace instead of refusing the flag. The commands of the trace are replayed through the native evaluator to get typed states (`itfTraceOfTla`, from `@toiroakr/chisel/verification`); a trace the replay does not reproduce is reported and nothing is written. Object states carry `mbt::actionTaken` / `mbt::nondetPicks`, and a trace whose commands cannot be named that way is refused. A machine with effects or an interleavings check is still refused with a message, since TLC does not name the outcome of an effect and the TLA+ report holds no trace for an interleavings check. The chisel engine's `--out-itf` is unchanged.
- 52ce361: The Lean backend of `proveMachine` reads a command whose `update` writes `effects` (an invariant, a transition or a `requires` is a theorem over the state after every effect succeeds, after each failing effect and, with `crashes`, after each effect) and a transition over the records of a field (`each`, as three obligations: distinct keys initially, a step keeps them, and the pairs of records with one key satisfy the condition). What it still does not read is refused naming the construct.
- be39e10: `proveMachine(spec, { backend: "lean" })` now attaches `induction` to an `undetermined` result whose invariant obligation stayed open: a state that satisfies every invariant, a command, and the state it ends in that breaks the invariant, found by the bounded checker (`reached: false` when no explored run reaches the state, `"unknown"` when the search was cut off or skipped). `chisel prove-machine` prints it. The answer is never turned into `proved` or `broken` by it; the invariant may need strengthening.
- 46afb12: The Lean backend of `proveMachine` reads a state with a record field (`stock: record(int().min(0))`): the record is the list of its entries, `hasKey` and `length` are read, and a record written out in an update or chosen between is its entries. A guarded decrement is `proved`, the unguarded one `broken` with the trace of `checkMachine`. `checkMachine` also reads a relation (`hasKey`, `startsWith`, …) written as an invariant or a transition, which it refused before.
- 4e78cbd: The Lean backend (`proveMachine` with `backend: "lean"`, plus `proveEquivalent` and `proveProperty`) now reads `<`, `<=`, `>` and `>=` on `string` and `enum` values: chisel orders NFC code points and so does Lean's `String` order, as a recorded `lean` run over astral characters, combining marks and prefixes shows. An invariant `a < b` on two string fields is `proved`, or `broken` with a trace. The order of a `rawString` is still refused with the reason, and a `relation` property over text is still refused.
- c56c200: `proveMachine` (both backends) now proves a machine that carries an `instant()`, `time()` or `jsDate()` field, which answered `undetermined` (`Inductive proof does not support instant schema`, `Lean has no translation of a constructed instant`). The value is one whole number held to its range, so invariants that compare two of them and `plus`/`minus` of an instant by hours to milliseconds are read; `date()`, `datetime()` (their calendar would be lost), `between` and moves with no fixed length stay `undetermined`, naming the kind. Machines proved before answer as before.
- 6d67c85: `simulateMachine` (and `chisel model-check --simulate`) now reads `reaches` and `terminal` instead of throwing on `terminal` and ignoring `reaches`. A goal a walk enters is `reached` in the report's `reached`, with the commands of that walk; one no walk enters is `undetermined`, never `unreached`. A walk into a state that is not terminal and that no command changes is `broken` with its trace, when every command was enumerated. A machine with neither answers as before.
- 11f1d6c: `checkMachineTla` and `chisel model-check --engine tla` now read `reaches` and `terminal` instead of refusing them. Each goal is one TLC run with the goal negated as an invariant: a counterexample is the shortest path to it (`reached`, with `trace`), and a run that finds none over the whole listed state space is `unreached`. A non-terminal state no command changes is `broken` with the trace to it. Where the translation cannot settle it (a machine with effects, a cut-off search, or for `terminal` a command that emits commands) the answer is `undetermined`, never `held` or `unreached`.

## 0.4.1

### Patch Changes

- 0bc02a2: The package ships `skills/chisel/SKILL.md`, an agent skill that tells a coding agent which function declares an invariant, what the `held`, `broken` and `undetermined` verdicts of `chisel model-check` mean and how to replay a machine against code. It adds no code to any entry, so no usage profile grows.
- 29549f2: `chisel check --level light|full` (and `check(specification, { level })`): `light` skips the stages that search or prove (the disregards check, pairs, ways, fold rewrites, construction proofs, stops), names them in `skipped` and never answers `satisfied`, so an editor can get a quick answer and CI keeps the default `full`. Without a level nothing changes. The `e` profile grows by 894 characters.
- 021beb7: `chisel check --to-the-end` (`toTheEnd: true` in `CheckOptions`) lifts the limit on the ways listed, so a decision with more ways than `--feasibility-ways` is measured as written instead of being left in `toBeChangedFirst`, and the report names it in `measuredPastLimit`. It is bounded only by `--timeout`: a run cut by it prints that the measurement is undetermined and exits 1, never satisfied. Without the flag nothing changes, and `--strict` still fails on the unmeasured decision.
- 7c813dd: `chisel doc <code>` explains a diagnostic code (`CHISEL001`, `CHISEL002`): its meaning, a minimal example that triggers it and the usual fix. `chisel doc --search <term>` lists the codes that match, and an unknown code exits 2 naming the known ones. The table of codes is data in `src/diagnostics.ts`, imported by the CLI only, and a test fails when a code is printed without an entry. Diagnostic lines are unchanged.
- 1128978: `chisel docs <file>` writes Markdown for each machine specification in a file: the state fields with their type and allowed values, the initial states, each command with its fields and precondition, and the invariants, transitions, goals, liveness properties, terminal condition and fairness by name with their conditions and notes. It reads only what the declarations already hold and is a CLI command, imported by no library entry.
- 826eb29: `chisel repl <file>` keeps the current state of a machine in a session and reads `init`, `step <command>`, `back`, `state`, `commands`, `invariants` and `reach <goal>` from standard input, printing the states `chisel run-machine` prints. It is CLI code only: the library entries and their bundles are unchanged.
- 1dd5f47: Document in the README how to check a machine against an independent implementation with `replayMachine`, how each kind of failure is reported, and why a model's `fold` always stops.
- 4589c1b: `invariant`, `transition` and `reach` take an optional `{ authority, limits }` (the decision that established the law, and what it does not claim). A broken law's counterexample carries both from `checkMachine`, `simulateMachine` and `explore`, and a `reach` goal's entry in `checkMachine`'s `reached` does too; `chisel model-check` prints them under the counterexample and `--json` includes them. A law declared without them reports exactly as before.
- b850e46: `proveMachine(specification, { backend: "lean" })` and `chisel prove-machine <file> --backend lean` prove a machine's invariants, transition properties and preconditions for every value of its schemas as Lean theorems (opt-in, needs a `lean`; `proved` only on Lean's standard axioms, `undetermined` naming the obligation that did not close, `broken` with the trace the bounded checker finds). No range is cut, and integers are not limited to 32 bits.
- 2c1199d: `specifyMachine(machine, { liveness: [leadsTo(name, premise, conclusion)], fair: ["retry"] })` states that whenever the premise holds, the conclusion holds then or later. `checkMachine` reports a violation as `broken` with a lasso: a run that never reaches the conclusion, made of the commands leading to a state where the premise holds and the conclusion does not, then commands that repeat forever. The counterexample's `loop` marks where the repetition begins. `fair` names commands that a run may not put off forever while they could change the state, with every effect succeeding (weak fairness). A search cut off by a limit that found no lasso is `undetermined`. `leadsTo` is exported from the verification entry. `checkMachineTla` and `simulateMachine` refuse a machine that declares `liveness`; `model-check --engine tla`, `--simulate` and `--out-itf` refuse it while a liveness property is still selected. Without `liveness` nothing changes.
- 9489f9c: `checkMachine(specification, { mutate: true })` and `chisel model-check <file> --mutate` change the machine's guards one at a time (a comparison flipped, a whole-number constant moved by one, a conjunct left out, a guard deleted) and classify each change in `report.mutants`: `killed` (a property fails), `equivalent` (the same reachable states and outcomes as the original over the same finite domain), `gap` (it differs and every property still holds, with the shortest commands that show it) or `undetermined` (a limit cut the search; never a gap). `--mutate` is chisel-engine only and exits 1 on a gap. Without it nothing changes.
- e109777: `replayMachine(machine, subject, { traces, calibrate: true })` checks the comparison itself: for each state of each trace that replayed it resets the subject to that state with one value changed (a number by one, a boolean flipped, a string or enum replaced by another value of the machine, a field dropped, only changes that are still a state of the machine) and requires the state read back to differ. A change read back equal is a `report.calibration.gaps` entry with the trace, step and field (`path`), so a subject whose read-back ignores a field is named; a trace that is undetermined is not calibrated and is listed in `calibration.skipped` with the reason, leaving `calibration.status` `undetermined`. `calibrate` needs `traces`; without it nothing changes.
- f0f3f24: `replayMachine` adds `report.reached` when the machine declares `reaches`: for each goal, `reached` with the `trace` and `step` of the first state the subject was read back to that held it (without `traces`, the explored sequences are read: `trace` is omitted and `step` counts the commands in the sequence), `unreached` when the replay ran to its end without one, and `undetermined` when the replay failed or stopped early. It never changes `status`, a machine without goals is answered exactly as before.
- c34cee4: `simulateMachine` shrinks the counterexample it finds: it drops commands from the walk, one and then two at a time, and keeps a shorter trace whose replay breaks with the same reason. The report carries `shrunk: { from, to }` (and `exhausted: true` when `shrinkLimit` cut the search off), `shrink: false` keeps the walk as drawn, and `chisel model-check --simulate` prints the lengths. A counterexample of `checkMachine` is not shrunk.
- 954ecbf: `specifyMachine` accepts `always`, `eventually` and `infinitelyOften` beside `leadsTo` in `liveness`, all from `@toiroakr/chisel/verification` and read by `checkMachine` on the settled states, and `strongFair` beside `fair`. A violated `eventually` or `infinitelyOften` is a lasso, an `always` one a finite run, and a lasso that exists only for want of fairness says which `fair` or `strongFair` declaration removes it. `checkMachineTla` and `simulateMachine` refuse every formula with a reason, as they refused `leadsTo`. The commands of the machine check, not the runtime entry, carry the change.

## 0.4.0

### Minor Changes

- b76f773: `@toiroakr/chisel/full` no longer exports the machine verification tools: `specifyMachine`, `isMachineSpecification`, `checkMachine`, `reach`, `simulateMachine`, `checkInterleavings`, `replayMachine`, `toTla`, `checkMachineTla`, `checkInterleavingsTla` and `proveMachine`, with their types (`MachineSpecification`, `MachineReport`, `MachineTrace`, `Reach`, `SimulationReport`, `InterleavingReport`, `InterleavingStep`, `InterleavingTrace`, `MachineSubject`, `MachineReplayReport`, `ReplayFault`, `ReplayStep`, `TlaModule`, `InductiveProof`). Import them from `@toiroakr/chisel/verification`, which now also exports `replayMachine` and its types. The full entry bundle shrinks from 739,834 to about 625,000 characters.

### Patch Changes

- 48f8cad: `specifyMachine(machine, { terminal: state => … })` names the states a machine may rest in, and `checkMachine` then reports as `broken`, with the shortest commands to it, a reachable state that is not terminal and in which no command changes the state. Without `terminal` nothing changes. `checkMachineTla`, `simulateMachine`, `model-check --engine tla` and `--simulate` refuse a machine that declares it.
- 6615acc: `checkMachineTla` and `checkInterleavingsTla` now translate a `fold` over an array field of the state or command as a `LET RECURSIVE` operator. The accumulator must be an integer or a boolean with no invariant of its own (a bounded accumulator stays undetermined), and `checkMachineTla` compares the translation with TypeScript by translation validation (`checkInterleavingsTla` does not, as for every other expression). `proveMachine` still reports a fold as undetermined, since TLAPS has no recursive operators.
- 01c3d13: The TLA+ translation writes `-0` as `0` where it is an operand of a comparison, and a text not in NFC in its NFC form where it is not inside an array, a record, a `map` body or a `hasKey`/`includes` constant, where it used to refuse them. `-0` as a state, inside an array or a record or as such a constant, and non-NFC text in those places, are still refused, since TypeScript tells them apart there.
- 1881c6a: The TLA+ translation writes `round` and `divide` into a decimal field of a scale, in every rounding mode, and `divide` of two whole numbers where the quotient is exact. A rounding is a floor division and a remainder of the sign-normalised numerator and denominator, which TLC computes as `roundedAt` does; a zero divisor, an inexact whole-number division and an intermediate past 32 bits stay `undetermined`. `quotient` on its own is still refused, with a message that says to write it as the operand of `round` or as `divide`.

## 0.3.10

### Patch Changes

- 076a704: `specifyMachine` takes `reaches: [reach(name, state => …)]`, states the machine must be able to reach, and `checkMachine` reports each as `reached` (with the shortest commands to it), `unreached` (only after an exhaustive search) or `undetermined` (for example a `maxStates` or `maxDepth` cut-off, or a violation that ended the search first). `chisel model-check` prints each goal, exits 1 unless every goal is reached, and selects goals by name with `--only` / `--except`. `checkMachineTla`, `--engine tla` and `--simulate` refuse a machine with goals.
- a9bc1c9: `replayMachine(machine, subject, { traces })` replays recorded runs (what `fromItf` reads from an ITF document: a Quint `--mbt` counterexample, a log) against the subject instead of the machine's own runs. The command of a step is named by `mbt::actionTaken` and `mbt::nondetPicks`. A trace the machine does not take, or after which the code reads another state, is `failed` (`failure.trace` is the trace, `failure.reason` names the step); a state or command the machine does not have is `undetermined`.
- 857db0c: `proveMachine` (and `chisel prove-machine`) now reads a state or command field that is an array of objects, instead of answering `undetermined` with `Inductive proof cannot quantify an array of object`. The elements are quantified over the set of their records (`Seq([n: Int, tag: {"a", "b"}])`; a sum is a union of such sets, a nested object or array is written the same way). An element object with a field that may be left out, or a field name that is not an identifier, still answers `undetermined`, now with a reason that says so.

## 0.3.9

### Patch Changes

- ec42846: `checkMachineTla`, `toTla` and `checkInterleavingsTla` now take a state whose fields are all optional, and `checkMachineTla` and `toTla` a command whose fields are all optional (`checkInterleavingsTla` still refuses an optional command field). The state with no field is written as the empty function `<<>>` instead of the set `{{}}`, which TLC could not compare with a record, so such a machine is checked and no longer answers `undetermined`. A comparison of such an object (or of a record) with an array still answers `undetermined`, since `<<>>` is also the empty array; a read of a field the state does not hold still answers `undetermined` with the explanation of an absent field.
- 5149f31: `checkMachine` takes `maxDepth` (and `chisel model-check --max-depth`): a violation within that many commands is `broken` with the shortest trace, a violation among the successors of the states at that depth is still `broken`, a search with new states left past it is `undetermined` ("No violation within N commands"), and a state space no deeper than the bound is `held`.
- f74b8fe: `toItf(trace, { vars?, source?, description? })` writes a `checkMachine` counterexample (or an interleaving one) as an Informal Systems Trace Format document (`#meta.format` is `ITF`, one more state than the trace has steps, integers as `{"#bigint": "…"}`), `fromItf` reads one back, and `chisel model-check --out-itf <file>` writes each counterexample of the chisel engine. A value ITF has no tag for (a decimal, a non-integer number, null, a temporal value) throws instead of being written as something close. Both are exported from `@toiroakr/chisel/verification`.
- b451903: Add `simulateMachine(specification, { runs, steps, seed })` and `chisel model-check <file> --simulate [--seed N] [--runs N] [--steps N]`: a seeded random simulation for machines too large to enumerate. It answers `broken` with a trace or `undetermined`, never `held`, and prints `Use seed=<n> to reproduce`.
- 3339fe2: `chisel model-check` takes `--only <name>` (repeatable) and `--except <name>` (repeatable, not together with `--only`) to check just some of a machine's invariants and transitions, or all but some, with either engine. A name no selected machine declares exits 2 and lists the known names, and a machine that holds none of the `--only` names is left out of the report.

## 0.3.8

### Patch Changes

- f0b5947: `proveMachine` takes a state with `c.record(...)` fields and proves a transition that pairs the entries of a record by their key (`each: "items"`). A record with no entry is written as the empty function, and `each` with `by` over a record is refused, because the entries of a record are paired by their key.

## 0.3.7

### Patch Changes

- cc48e7a: `checkInterleavingsTla` and `interleavingsToTla` now accept a state with fields that may be left out, instead of reporting `undetermined`. A write is read against the state the copy last saw: a field the effect changes is removed where it leaves the field out and added where it leaves it in, a field it does not change keeps the value the shared state holds now (so a field another copy added or removed in between is kept), and a declared `writes` may name a field whether or not the state holds it now, as `checkInterleavings` does. An optional field of the command is still refused, and a state schema whose fields are all optional stays `undetermined`, since TLC cannot compare the empty record with a record that has a field.

## 0.3.6

### Patch Changes

- 19b6b08: `checkInterleavingsTla` now follows the commands a command emits: each copy keeps a queue of the commands it still has to run, as `checkInterleavings` does, instead of reporting `undetermined`. A copy that runs past `maxCommands` leaves the result `undetermined`, and an emitted value that is not a command of the machine is `broken`.
- 4f1d6d1: The TLA+ translation now takes `<`, `<=`, `>` and `>=` on strings, enums and booleans: text is ordered by its place in a `Rank` table of the strings the module writes, sorted by code point as `compareText` orders them (NFC text, not the UTF-16 order of a native `<`), and a boolean has no order (`<` and `>` never hold, `<=` and `>=` hold when the two are equal). Values of two kinds are still refused, and `prove-machine` still orders integers only.

## 0.3.5

### Patch Changes

- 824c057: `proveEquivalent` and `proveProperty` translate decimals and rationals into Lean as exact fractions (`Rat`), with `quotient`, `arithmetic("divide", …)`, sums and products of them, comparisons of a decimal with whole numbers and written decimals (a rational is compared with a rational), and the places of a decimal of a scale as a hypothesis the proof cuts at each written constant. The counterexample search also tries the constants the models write.
- a7b777e: The TLA+ module of a machine with effects now checks the whole plan of every command it takes, as TypeScript reads it: every state an effect leaves, every state it leaves on failure and every command it emits must be in the domain. Before, only the outcome TLC chose was checked, so a state the first of two effects leaves (when the second declares its own failure state) could be outside the domain without TLC noticing, while TypeScript refuses the plan. `checkMachineTla` reports it as broken.
- 6d24be8: The TLA+ translation writes decimals in updates: a decimal constant, a decimal field, and the sum, difference, product or choice of such are counted in units of the scale of the field that stores them, and a result with more places than its field is kept only where its trailing digits are zero. Lean proves the sum, the difference, the product and the storing of a result agree with the exact decimal arithmetic. Where the trailing digits are not zero, TLC meets an evaluation error and the check is `undetermined`, while `checkMachine` reports `broken`.

## 0.3.4

### Patch Changes

- efabe34: `proveEquivalent` and `proveProperty` now translate fields of every kind with a Lean type of its own (booleans, enums, strings, nested objects, optionals, sums, arrays, any depth of place), `length`, `all`/`any`, string relations, `concat` and `construct`, hold integers to the safe range, and report what a proof covers in `scope`.
- ef99f89: Write a negative literal operand of a product in parentheses in the TLA+ translation: `x * -2` is a precedence conflict that tla-ts and TLC refuse, so a model multiplying by a negative constant was reported `undetermined`.
- afb2cd6: The TLA+ translation writes null as a TLC model value (`CONSTANT Null`), so a sequence or a record can be compared with null as in TypeScript. The Lean model and its agreement theorems cover it. `prove-machine` has no model value and still refuses that comparison.
- 5335897: The TLA+ translation takes decimals in comparisons: a `decimal(scale)` state or command field is written as the integer count of units of its last digit, and a comparison is written in units of the finest scale on its two sides. Lean proves that this comparison agrees with the exact decimal comparison (`dec_cmp_agree`), and translation validation checks the encoding of each state.

## 0.3.3

### Patch Changes

- c5ccd78: `chisel equivalent <file> --left <export> --right <export>` compares two exported implementations case by case with `proveEquivalent` and exits 1 unless every case is proved by Lean (`--lean`, `--timeout`, `--lean-timeout`, `--candidates`, `--json`), and refuses two implementations of different behaviors; Lean stays an optional external tool. `proveEquivalent` also takes models that answer an object or an array such as `{ result, effects: [] }`, proving it part by part and refusing answers of different shapes.
- a95fab6: Add `proveProperty` to `@toiroakr/chisel/verification`: a relation between two models (algebraic laws, with an optional condition), an invariant of a `fold` by induction on the list and a bound on every element of a `map` are checked by an optional external Lean 4 without a proof written by the user. The answer is `proved`, `refuted` with an input chisel ran, or `undetermined` (for example when no Lean executable is available).
- 6628c90: `proveMachine` (and `chisel prove-machine`) now takes a state whose object has a field that may be left out, as `checkMachineTla` does: each state with the field and without it is a record of its own, and a transition may carry the field or leave it out.

## 0.3.2

### Patch Changes

- b8b3d1b: `proveEquivalent(left, right, schema, options)` in `@toiroakr/chisel/verification` writes the question "do these two model expressions answer alike for every input the schema takes" as a Lean 4 theorem (the schema's invariants become hypotheses) and asks a `lean` the caller has. It answers `proved` only when Lean accepts it and `#print axioms` shows no `sorryAx`, `refuted` only with an input chisel itself ran both models on, and `undetermined` otherwise, with the reason: no `lean` executable, a statement Lean did not prove, or a construct the translation does not cover. Lean is found through `options.lean` or `CHISEL_LEAN` and is never a dependency of the package.

## 0.3.1

### Patch Changes

- d76d0c8: The TLA+ translation takes a machine whose state or command has a field that may be left out, as long as every object holding it has a field that is always there: each state or command with the field and without it is a record of its own, and a transition that leaves the field out or carries the whole state is checked against all of them. Where the field is read while it is absent, or an object has only fields that may be left out (so that its value without them is the empty object, which TLA+ writes as `{{}}` and cannot compare with a record), `checkMachineTla` says so and what to change, instead of refusing the machine up front.
- d76d0c8: The TLA+ translation takes `arithmetic` of `add`, `subtract` and `multiply` where both sides are whole numbers of the kind `number` holds (an integer field read from the state or the command, an integer constant, the length of an array, a linear term of integer fields, or arithmetic and a choice of such), written as `+`, `-` and `*`. An integer read through a `bind` local is taken under the schema it was bound under, and so is a numeric literal field. A number with a bigint, a decimal or a rational is still refused, as is every other operator, with a message that says what is translated. TLC reads 32 bits, inside the 53 bits a number holds exactly, so TLA+ answers only what TypeScript answers; an answer past 32 bits stays `undetermined`. The translation also refuses text not in NFC (TypeScript compares text as NFC, TLC as written) and negative zero (TLA+ has one zero, `deepEqual` two) wherever it writes a value.

## 0.3.0

### Minor Changes

- 1845696: Make the package root a small runtime written with functions (`c.string()`, `c.pipe(c.string(), c.minLength(1))`, `c.lte(a, b)`, `c.choose(rule, yes, no)`), so a bundle of `@toiroakr/chisel` holds only the functions it calls. A bundle that runs one decision with `performSync`, validating its input and answer and holding an `ensures` clause, is 12,764 bytes unminified (7,018 minified, 3,048 gzipped), against 54,737 (29,227, 10,031) written with the methods.
  
  Breaking: the package root is no longer the method-based runtime. It has `string`, `rawString`, `jsDate`, `boolean`, `number`, `int`, `literal`, `enum`, `optional`, `object`, `variants`, `array`, `record`, `pipe`, `check`, `min`, `max`, `minLength`, `maxLength`, `lt`, `lte`, `gt`, `gte`, `eq`, `ne`, `and`, `or`, `not`, `all`, `any`, `length`, `model`, `choose`, `bind`, `map`, `fold`, `arithmetic`, `concat`, `behavior`, `protocol`, `given`, `registerKind`, `implement`, `perform`, `performSync` and `todo`. `v.$gt(x)` becomes `c.gt(v, x)`, `c.string().min(1)` becomes `c.pipe(c.string(), c.minLength(1))` and `x.optional()` becomes `c.optional(x)`, `list.$all(f)` becomes `c.all(list, f)`. What the new root lacks (decimals, rationals, Temporal, dependencies and `call`, `round`/`divide`, `plus`/`minus`/`between`, `decode`/`encode`, machines) is in the method-based runtime of earlier versions, now `@toiroakr/chisel/runtime`. A declaration made with the root is read by `check`, `verify` and `generate` from `@toiroakr/chisel/full`.
  
  Breaking: the method-based runtime (`@toiroakr/chisel/runtime`) tree-shakes too: it no longer loads decimal.js, runs the declaration checks or builds a model's analysis form until asked. `decimal()`, `round`, `divide` and decoding a `decimal` field throw `Decimals need decimal.js, which the runtime entry leaves out: import from "@toiroakr/chisel/full" or "@toiroakr/chisel/decimal"` unless `/full`, `/verification`, the `chisel` CLI or the new `/decimal` entry (a side-effect import that only loads decimal.js) has been loaded; `implement`, `behavior` and `refine` do not throw for a guard comparing a decimal with a value off its grid, a read of a field that may be left out, a `match` that misses a case, a dependency used without being declared, an `ensures` clause or a `refine` rule breaking those laws, a construction missing from `constructs`, a callback in a model or an `ensures` clause named twice, and `placeholder()` of a schema with invariants returns the value of its kind, unless `/full`, `/verification`, the CLI or the new `/checks` entry (a side-effect import) has been loaded. To keep the errors where either runtime is used, import `@toiroakr/chisel/checks` once, for example in a test setup file.
  
  Migration table of the entry points: `@toiroakr/chisel` (function-based runtime, new), `@toiroakr/chisel/runtime` (the old root, with the methods, machines, decimals, Temporal, dependencies and `decode`/`encode`), `@toiroakr/chisel/full` (analyses: `check`, `generate`, `verify`, `test`; also takes declarations made with the root), `@toiroakr/chisel/verification` (machine invariants and `checkMachine`), `@toiroakr/chisel/decimal` (loads decimal.js), `@toiroakr/chisel/checks` (runs the declaration checks) and `@toiroakr/chisel/isolated`. Condition methods become functions (`v.$gt(x)` to `c.gt(v, x)`), schema modifiers become `pipe` (`c.string().min(1)` to `c.pipe(c.string(), c.minLength(1))`), and code that imported the old root moves to `/runtime`.
  
  Breaking: the root no longer recognises `Decimal`, Temporal and `Rational` values by their method names. `c.lt`, `c.gt`, `c.eq` and the like order numbers, bigints, strings, `Date`s and compare plain objects and arrays, and throw `Cannot order Decimal against Decimal: register their type with registerKind, …` for any other class instance. A type is registered with `c.registerKind({ name, is, order, same })` (the first registration whose `is` accepts either side is used; a second one under the same `name` replaces the first). `@toiroakr/chisel/decimal` registers `Decimal`, the new `@toiroakr/chisel/temporal` registers the Temporal types (it needs no `Temporal` global to load), and `@toiroakr/chisel/full` registers both and `Rational`. A value of another library that happens to have `comparedTo`, `equals` or a static `compare` is not mistaken for one of these.
- 0a0ee64: Run a machine in production with `driveMachine`, measure and prove the independent parts of a model apart, and report what to change in a model whose ways are past the limit.
  
  - `driveMachine(machine, state, command, { perform })` follows the transition the checks explored and hands each effect to `perform`; a throw or rejection fails the effect exactly as `runMachine`'s `fails` does.
  - The fields of a model's answer that read nothing another field computes are listed, counted, traced and proved part by part, so their ways add up instead of multiplying, and a way whose steps pin one value to two constants is no longer listed.
  - `==`/`!=` between two finite values or two unconstrained strings, a field of a sum's case, and a quantified condition written negated are settled instead of left `undecided`.
  - `toBeChangedFirst` (and `chisel check`'s `計測の前に:`) says how to split a decision whose ways are past `feasibility.ways`; `walks` and `stops` report folds whose rewrites no row tells apart and operations a run may stop at.
  - Relations (`$startsWith`, `$endsWith`, `$contains`, `$hasKey`, `$includes`), `decimal()` of any scale with `round`/`divide`, `step()` for walks, and suggested rows from a called behavior's recorded rows.
  - The TLA+ translation reads `null`, empty objects, any field name, an array's `$length()`, and a `matchValue` or `map` over a nested state or command field.
  
  Breaking: `walks` and `stops` can make a specification that was `satisfied` before `not_satisfied` or `undetermined`, so `chisel check --strict` may now fail on it.
- 1845696: Breaking (migration note): `==` and `!=` on objects, arrays and null now compare what they hold in TypeScript (`checkMachine`, `evaluateCommand`, `holds`), where two equal objects or arrays were never equal (`$eq` was false and `$ne` true). A machine with an invariant, guard or transition condition that compares two objects, two arrays or a value with null can therefore give a different result, so run `checkMachine` again on every machine that does, and read again a result that was `broken` or `held` only because two equal objects counted as different. `checkMachineTla` also reports a new status, `mismatch`, and refuses more of what TLA+ cannot take (listed below), so a machine it checked before may now be `undetermined` or `mismatch`.
  
  Check the TLA+ translation of a machine against the TypeScript it came from, and make the two agree where they did not.
  
  `checkMachineTla` (`chisel model-check --engine tla`) now compares the translated `Step` with `evaluateCommand` for every reachable state and every command (and the `StateDomain` and `CommandDomain` with the ones TypeScript enumerates), through a renderer of its own, before it checks the machine. A translation that disagrees is reported as `mismatch`, with the state, the command, what TypeScript gives and what the translation gives, instead of a verdict taken from it. The report carries `validation` (`{ status: "validated" | "sampled", pairs, of }`); `validationLimit` (`--validation-limit`, 20000 pairs by default) bounds the pairs, and a spread over more is sampled.
  
  `==` and `!=` on objects, arrays and null now compare what they hold in TypeScript (`checkMachine`, `evaluateCommand`, `holds`), as they did in TLA+: `invariant("eq", s => s.a.$eq(s.b))` over two equal objects was broken in the first and held in the second. A state or command that holds a field `kind: "effect"` is no longer taken for one of the machine's own effect records, which made `TypeOK` false and the translation raise a false alarm.
  
  What TLA+ cannot take is refused before the check, with what to change: an integer of 2^31 or more, a string with a control character TLA+ has no escape for, a sequence or a record compared with null, an ordering of an enum, a boolean or a string, and a field of a command that may be left out (as for the state).

### Patch Changes

- 1845696: Declare the order and the conditions of a behavior's calls, and read a union's fields without a cast.
  
  `c.behavior(name, { effects, protocol: c.protocol(rule => [rule.before("recheckExpiry", "deleteWorkspace"), rule.only("deleteWorkspace", read => c.lte(read.recheckedExpiry, read.now)), rule.atMostOnce("deleteWorkspace")]) })` says which declared call must come before another, which may be made only when the input says so, and which at most once. `performSync`, `perform` and the answered rows of `check` refuse effects that break it, `verify` proves it over every way through a model (a behavior with a protocol is `verified` only when every way is proved, and `refuted` with an input when a run breaks it), and `checkProtocol(behavior, (api, input) => …, { inputs, answers })` from `@toiroakr/chisel/full` runs code that makes its own calls through an `api` that records them, refusing a call the behavior does not declare, and reports `{ status, checked, exhaustive, failures }`.
  
  The terms an `ensures` clause is handed now expose the fields of every case of a sum, typed by the cases that declare them, so no cast is needed to read a field one case declares. `c.given(name, inputCases, rule)`, which `ensures` takes beside `clause.when` and `clause.always`, writes a clause of some input cases, with the input typed as those cases; `clause.when` no longer types the case terms as `never`. `c.protocol` and `c.given` are functions of their own, so a bundle that writes neither is as large as before them (12,764 bytes unminified, 7,018 minified, 3,048 gzipped for the decision in `test/fixtures/lean/a.ts`).
  
  `verify` now proves comparisons of two `jsDate` values together (`lte(a, b)` against `gte(b, a)`, `not(gt(a, b))`, `gt(a, b)` and the other equal forms), where it answered `undetermined`, and the inputs it samples for a `jsDate` now include the date's neighbours a millisecond and a day either side and the dates the rules write, so a model that compares them wrongly is `refuted` instead of left `undetermined`.
- 1845696: Add `jsDate()`, a schema carrying a JavaScript `Date` that works without `Temporal` on every supported Node.js, and `rawString()`, a string schema that is neither normalized to NFC nor refused for an unpaired surrogate.
  
  - `jsDate()` is ordered like the other time types: `min`/`max`/`gt`/`lt` and rules draw borders a millisecond apart, a guard comparing two of them is read on their difference in milliseconds, and `generate` writes `new Date("…")`. JSON carries exactly what `toISOString()` writes and `decode` refuses any other string, which `new Date` would read in the time zone of the machine. A Date written in a rule or a model is copied and described as `toISOString()` writes it.
  - `rawString()` returns the string it was given, so a recorded answer holding `"e\u0301"` is not read as `"\u00e9"`. A rule, guard, `ensures` clause, model condition or `concat` that reads one is refused where it is written, since rules and models compare text as NFC; pass it through instead. A text constant of a model is no longer normalized to NFC or refused for an unpaired surrogate.
  - A `string()` answer may be composed into a `rawString` input.
  - A `Date` handed across a dependency boundary is copied instead of refused as an unsupported host object, and a `Date` may be a model constant.
