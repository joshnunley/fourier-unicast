# All-pairs network coding from exact Fourier circuits

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.1.0

[Paper (PDF)](paper/paper.pdf) · [Readable text](paper/paper.md) · [Verification](VERIFY.md) · [Machine-readable results](metadata/results.json) · [Citation](CITATION.cff)

**Every vertex has a separate message for every other vertex.** Even on a graph with only three neighbors per vertex, coding can beat fractional routing for this entire exchange by a factor of $\Omega_\epsilon((\log N)^{1/2-\epsilon})$. Both directions share the capacity of an edge. The same graph, schedule and integer instructions work over every abelian group, including bits.

**AI disclosure.** OpenAI Codex contributed substantially to the mathematical work, Lean proofs, software, manuscript and review. See [AI_USE.md](AI_USE.md). Independent human review is outstanding.

## The result

For each fixed $a>1/2$, one common capacity suffices on every edge of the constructed graph. The entries in a row below concern the same graph and requests.

| Requests | Graph on $N$ vertices | Coding load | Routing needs |
| --- | --- | --- | --- |
| All ordered pairs | Degree at most twenty | $O_a(N(\log N)^a)$ | $\Omega(N\log N)$ |
| All ordered pairs | Cubic bipartite | $O_a(N(\log N)^a)$ | $\Omega(N\log N)$ |
| Disjoint pairs covering all vertices | Same cubic graph | $O_a((\log N)^a)$ | $\Omega(\log N)$ |

The first row holds for every sufficiently large $N$, the other rows for sufficiently large multiples of twenty. Each entry is per symbol per request. All pairs use scalar messages. The matching sends blocks of $N$ symbols in two passes. Local operations, storage and latency are unrestricted.

### Why Fourier transforms help

A forward transform, a diagonal multiplier and an inverse transform implement a translation of the inputs. The wires are independent of the translation. We place the circuit on a graph and use every translation, spreading each computed value along cycles to keep degrees small. Even the vertices used for computation have independent demands.

Run two transforms with different radices. After clearing denominators, one gives a power of two times each message and the other gives a power of three times it. An integer combination recovers the original message. Both layers handle the full array. In the [small simulation](scripts/examples.py) this final identity is simply $4x-3x=x$.

## What is checked

* [Main.lean](lean/Main.lean) proves `ShiftNet.all_pairs_exponent` with no assumed circuit estimates. The [upstream Fourier proof](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/FiniteFourier/PrimeBound.lean) is rebuilt from pinned sources through a [compatibility patch](scripts/compatibility.patch).
* [Reduction.lean](lean/Reduction.lean) and [Regular.lean](lean/Regular.lean) give the finite transfer from circuit sizes. [Schedule.lean](lean/Schedule.lean) requires a single time per used transmission and fixed expressions over every abelian group. [Exponent.lean](lean/Exponent.lean) and [Partners.lean](lean/Partners.lean) define the two comparisons.
* [VERIFY.md](VERIFY.md) explains the clean rebuild, [230 axiom reports](evidence/lean.log) and example. The throughput and high-girth deductions are given on paper.

## How this fits the literature

[Afshani et al.](https://doi.org/10.4230/LIPIcs.ICALP.2019.10) linked cyclic shifts to multiple unicast. [Braverman and He](https://arxiv.org/pdf/2610.10108#page=2) already noted that Fourier speedups imply a refutation of the Li–Li conjecture. [Zhang, Li and Li](https://arxiv.org/pdf/2610.09367) obtained integer codes, leaf terminals and polylogarithmic advantages. [Chris Poole](https://github.com/chris1234555/ncc-certificate/blob/main/NccCert/UnboundedGap.lean) already proved an unbounded gap in Lean, using two Fourier circuits and a shift selected by averaging. An [AI research draft](https://github.com/breadslightlystale/network-coding-gap/releases/tag/v0.1) proposes a larger, nearly logarithmic gap for selected binary leaf pairs. Neither comparison is a premise of this proof.

We address the all-pairs problem and its quantitative transfer from [OpenAI's fixed-radix bound](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/build/kernel.tex).

Combined with [Wang and Wu, Theorem 2.1](https://hexagonmath.org/pdf/2612.02768v1#page=8), the upper bound determines logarithmic exponent $1/2$ for the infimum of the all-pairs linear capacity per symbol divided by $N$ in characteristic two, under the graph restrictions above. The lower bound from that preprint is external. It is unnecessary for the proved coding-versus-routing separation.

The greatest possible gap for general multiple unicast remains open. No priority claim is made. Please cite the [versioned preprint](https://github.com/joshnunley/fourier-unicast/blob/v0.1.0/paper/paper.pdf) and identify the tag or commit used.
