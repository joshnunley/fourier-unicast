# Fourier unicast on one Lean toolchain

The construction, the high-girth extension and the converses in *All-pairs network coding from exact Fourier circuits* have been checked on Lean 4.34.1. The [original preprint](https://hexagonmath.org/2612.04518v1) reported a gap in local verification. The build now supplies the proof of the spectral-plane theorem directly, with no spectral assumption in either final statement. The [earlier software release](https://github.com/joshnunley/fourier-unicast/tree/v0.1.0) covers the original construction.

See the [build summary](evidence/summary.txt), [project axiom reports](evidence/project.log), [independent import of the archived objects](evidence/reimport.log) and [dependency diagnostics](evidence/dependencies.log). There were 581 project reports on 579 distinct names and no project warnings. The three imported linter warnings concern an automatically generated lemma name, an unused simplification rule and a redundant tactic combinator.

## Statements to check

| Entry point | Mathematical content |
|---|---|
| [`ShiftNet.Orders.delivery_theorem`](../extensions/orders/DeliveryTheorem.lean) | A common graph and integer schedule for every sufficiently large order. Includes rational traffic and execution on unit links. |
| [`ShiftNet.Long.high_girth`](lean/LongTheorem.lean) | The disjoint-leaf construction with a bound on ordinary cycle length, a causal code, a periodic execution and a comparison against every fractional routing. |
| [`ShiftNet.full_result`](../extensions/native/EveryField.lean) | The converse, permutation counts, rare families and optimal logarithmic exponents for total and maximum load. |
| [`ShiftNet.permutation_quotas`](../extensions/native/EveryField.lean) | The logarithmic limit for the [quota model](../extensions/joint/Quota.lean). |

The two converse statements in the final module apply [the original spectral-plane proof](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean#L67-L70) to the [combined theorem](../extensions/joint/Combined.lean) and the quota theorem. Inspect their actual statements and axiom reports when evaluating the formalization. The intermediate theorems that take an explicit spectral hypothesis are useful for inspecting the mathematical reduction.

## The leaf-terminal corollary

For each $0<\epsilon<1/2$ and all sufficiently large even $n$, take $n/2$ requests with distinct leaf endpoints. The [finite witness](lean/LongLift.lean) fixes the graph, the requests and the execution before quantifying over fractional routings. With $k$ as in [the subdivision estimate](lean/LongGrowth.lean), each old edge has $k+2$ hops. The graph has $M=2n+(3n/2)(k+1)$ vertices, is simple and bipartite and has maximum degree at most three.

* [Cycles](lean/LongGirth.lean). Every nonempty vertex set that gives each of its members two distinct neighbors inside the set has at least $k+2$ elements. [The conversion](lean/LongCycles.lean) gives the bound on Mathlib's extended girth. For every $\delta>0$ the same family eventually has $k+2\ge M^{1-\delta}$.
* [Capacity](lean/LongFlow.lean). Contract the old vertices' clusters. Each old edge has a unique crossing link, so the original capacity bound is preserved. [Rescaling](lean/LongRescale.lean) covers positive common rates on unit links.
* [Payloads](lean/LongCode.lean). Each transmitted symbol has a derivation using local inputs, previously received symbols, zero and integer linear combinations. The derivation works simultaneously over all abelian groups. [Decoding](lean/LongServe.lean) uses two exchanges with zero padding.
* [Timing](lean/LongClock.lean). A message traverses an actual simple path. Opposite directions compete for the same link. Blocks start one period apart, the startup allowance is fixed for each instance, and every block finishes. The achieved rate tends to $n/q$ for period $q$.

Every fractional routing of common rate $R>0$ on these unit links satisfies
$$
R(\log M)^{1/2-\epsilon}\le C_\epsilon n/q.
$$
The constant is uniform in the routing and the order. This concerns the specified family of requests. The converse for linear all-pairs coding does not determine the largest possible gain of arbitrary nonlinear codes on arbitrary traffic.

## Reproduce

Use Python 3.9 or later, Git, elan, Lake and a POSIX environment. Start from the repository root. Choose an empty directory outside the repository. Budget at least a day on a laptop and allow extra space for the Mathlib cache, proof objects and swap. During development on an 18 GiB Mac one dependency group alone took nearly three hours, with a reported process footprint around 22 GiB. A machine with at least 32 GiB of memory is preferable.

```sh
build=$(mktemp -d)
python3 -B version2/scripts/verify.py "$build" --fetch
cmp "$build/evidence/generated.sha256" version2/evidence/generated.sha256
cat "$build/evidence/summary.txt"
cat "$build/paper/Final.log"
```

The [checkout script](scripts/checkout.py) fixes OpenAI's repository, Lean 4.34.1, Mathlib and its transitive package revisions. It applies the two compatibility patches distributed with that upstream revision. Mathlib uses its normal binary cache. The other dependencies are built from source. No earlier Fourier proof object is used.

[Assembly](scripts/assemble.py) checks the [manifest](evidence/upstream.sha256) against 7,496 imported source files. Each row gives the SHA-256 of one file, the compilation unit and a logical source path. Sources with ordinary imports are combined in named sections, with imports moved to the header. The Lemmata modules retain their individual boundaries. Grouping can give a declaration a larger import environment than in the upstream per-file Lake build. The 750 `open private … from …` commands refer to original modules by name. The assembler points these to their compilation units and omits redundant openings inside a single unit.

The [compatibility edits](scripts/scopes.py) have explicit source guards. The following changes account for the wider import environment.

* In 28 BorderVNP modules, narrow namespace openings or spell out the intended name. For instance, `PackedTerminalCandidate` uses `PublicEndpoints.Represents` in a local proof, matching the type of the corresponding field. Also qualify the two references to permutation support in `RecordReplacementDisk`.
* Quote the identifier `as` in eight modules and `arguments` in seven. Change the literal token `fields` to `hostCircuitFields` in the syntax of `exactHostGeometry%` and at its unique call site, so other source files can still use `fields` as an identifier.
* In four HyperbolicGroups modules, remove the trailing tactics at five sites where `convert h0 using 1` already closes the goal.

The port also updates 24 library references in the earlier Fourier development, including renamed conditional lemmas and the nonnegative product inequality. The previous source files remain unchanged.

### Recorded build

The development build used a resumable scheduler on macOS and Linux. It compiled 400 dependency units and the first three project units on an Apple Silicon Mac. The remaining six dependency units and the final application were compiled on IU Big Red 200. Both systems ran Lean commit `5045d0056413266e57c625dcd7c365b10e377c52`. A fresh CPU allocation reloaded the archived objects, checked the library and module hashes and the dependency order, and ran the five [headline axiom queries](evidence/reimport.lean). A separate reconstruction checked all [generated source hashes](evidence/generated.sha256). The commands above give a single-machine reproduction. The development run used the same Lean commands in stages, with jobs distributed across machines. The combined fresh checkout and build command has not been run again from scratch.

The [verifier](scripts/verify.py) compiles the four project units in order. It checks each requested axiom report against the standard Lean list of `propext`, `Classical.choice` and `Quot.sound`, rejecting missing reports or extra axioms. It records a source manifest and separate project and dependency logs. To resume **your own** interrupted build after fetching, use `--resume` instead of `--fetch`. To check those local receipts and logs without compiling, use `--audit-only`. A receipt binds the source and dependency digests to the local object, module companion files and log. Only a rebuild checks the proofs again. Use a fresh directory for an independent reproduction.

### Parallel builds

The default is one Lean process. With `--jobs 4`, up to four independent units can run together, each using up to six Lean workers. Dependencies finish before their consumers run. The verifier always writes its evidence in manifest order. Independent modules can overlap, though a long chain of dependent modules still has to run in sequence.

For a Slurm allocation with 24 CPU cores and enough memory for four Lean processes, run the following from the repository root on a compute node with the toolchain available. Set `BUILD` to a new directory on storage that survives the job if you want to resume it.

```sh
python3 -B version2/scripts/verify.py "$BUILD" --fetch --jobs 4
```

Choose the worker count for the node. After the source checkout and Mathlib cache download, a subsequent job can use `--resume --jobs 4` with the same build directory. Each build directory should have one writer. A published statement that a proof has been checked is useful provenance. For the final import Lean also needs the corresponding compiled declarations. When reusing binaries, trust their origin and ensure that the Lean commit, library versions, source hashes and compilation units match.
