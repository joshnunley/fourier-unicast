# Checking the original v0.1.0 proof

For the expanded preprint, see the [Lean 4.34.1 verification guide](version2/README.md).

[Main.lean](lean/Main.lean) ends with `ShiftNet.all_pairs_exponent`. The only numerical hypothesis is that the exponent is larger than one half. In the first conclusion the vertex count is $n$. In the second it is $20n$ by [population_size](lean/Regular.lean). The external lower bound of Wang and Wu is used only for comparison in Section 2 of the paper. The throughput and subdivision arguments in Section 10 are also outside Lean.

## Full verification

Use Bash, Git, elan, Python 3.9 or newer, `patch`, and either `sha256sum` or `shasum`. Allow several GB for the Lean toolchain and Mathlib. From the repository root run

```sh
lake exe cache get
bash scripts/verify.sh --fetch
```

The [toolchain](lean-toolchain) specifies Lean 4.33.1. The [manifest](lake-manifest.json) pins Mathlib v4.33.1 at `0df444a360eaa60ab8c11dca51a86af692955474` and fixes its transitive dependencies. The [wrapper](scripts/verify.sh) checks [source hashes](evidence/lean.sha256), then runs [lean/check.sh](lean/check.sh) under Lake. A plain `lake build` skips these checks.

The full command downloads 162 **source files** from [openai/math at the pinned commit](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean). It checks [the SHA-256 of every file](scripts/upstream.sha256) before the compatibility patch is applied. No upstream compiled proofs are downloaded. To avoid the source download, provide an existing copy of the upstream Lean directory at this commit, with LF line endings.

```sh
bash scripts/verify.sh --source /path/to/openai-math/lean
```

For the finite reduction, scheduling, routing and conditional asymptotic theorem alone, use `bash scripts/verify.sh --core`. This runs 41 local modules and 220 reports. It skips the upstream dependency and the two local files that import it. The core theorem [exponent](lean/Exponent.lean) takes the two [Fast](lean/Growth.lean) hypotheses, which the full build discharges.

## What the checker establishes

The [full log](evidence/lean.log) records a run using `bash scripts/verify.sh --env --fetch` with a preinstalled matching compiler and Mathlib environment. The optional first argument `--env` uses the supplied `PATH` and `LEAN_PATH` instead of starting Lake. The build uses fresh temporary output for all 43 local modules and the Fourier source. The released run used macOS on arm64. It has 230 axiom reports. A saved log by itself cannot establish correctness.

* Warnings are errors for local modules. The script compares the name and order of every requested `#print axioms` report to the output. Only `propext`, `Classical.choice`, `Quot.sound` and empty lists are accepted. Both the upstream circuit bound and the final theorem are included.
* [Schedule](lean/Schedule.lean) specifies a single optional time per packet. [Recipe](lean/Recipe.lean) can read only local data and received packets. The send expressions refer only to earlier packets at their own receiver. The same integer expressions must work in every abelian group. [Links](lean/Links.lean) counts every available label in both directions, including collisions between channels.
* [Routing](lean/Routing.lean) and [Sessions](lean/Sessions.lean) quantify nonnegative real flows with support, balance and undirected capacity constraints. [Partners](lean/Partners.lean) uses two runs of one schedule. The demand endpoints are disjoint and exhaust the vertices. Its code sends a full vertex-indexed block, while the routing inequality is for one unit per pair.

## Fourier dependency and port

The upstream commit is `d8a83e95f2784780115951f4e26343f0de305676`. Its [Lean sources](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean) target Lean 4.34.1. This release checks a source port to 4.33.1. The [preparation script](scripts/upstream.py) uses dependency order, puts each file in a separate section and groups them into four temporary compilation units with Mathlib imports. The order and grouping reduce repeated library loading. The [patch](scripts/compatibility.patch) records the changes, including renamed lemmas, more explicit rewrites, small direct proofs for polynomial degree and nontriviality, and local evaluation lemmas for three-entry vectors. The upstream declarations of the uniform bound and its hypotheses are unchanged. One warning in the saved log concerns a generated match name in the port. It affects maintenance across versions. The checker rejects proof placeholders and verifies the downstream axiom reports.

For auditing, start with the [prime kernel bound](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/FiniteFourier/PrimeBound.lean) and its [quantified definition](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/FiniteFourier/PrimeKernelUniform.lean). Compare the upstream [circuit semantics](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/FiniteFourier/Circuit.lean) to [Programs.lean](lean/Programs.lean). The implementation keeps exactly the same number of gates. [Main.lean](lean/Main.lean) proves the required unit and geometric-sum conditions in the actual rings.

Upstream Lean sources and the portions reproduced in the compatibility patch are from OpenAI's math repository under the [Apache License 2.0](scripts/UPSTREAM-LICENSE.txt). The edits in this repository are compatibility changes by this project. This release has no implied endorsement by the upstream authors.

## Examples, paper and integrity

```sh
python3 scripts/examples.py
shasum -a 256 -c evidence/artifacts.sha256
```

Use `sha256sum -c` instead of `shasum -a 256 -c` where appropriate. [The example log](evidence/examples.log) comes from a deterministic simulation on integer inputs at 72 vertices. It tests the two dense transform layers and separately checks the topology of the cubic graph. The example is independent of the Lean proof.

For typesetting, use Python 3.11 or newer with [the listed packages](paper/requirements.txt), Pandoc 3 and TeX Live with TikZ. Run `python3 paper/render.py`. PDF metadata and typesetting can vary across machines. Verify the distributed PDF hash before rebuilding it.
