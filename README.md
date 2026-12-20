# All-pairs network coding from exact Fourier circuits

**Joshua Nunley** · Research preprint · 20 December 2026 · v0.2.0

[Version 2 manuscript](version2/paper/main.pdf) · [LaTeX](version2/paper/main.tex) · [Reproduce the proofs](version2/README.md) · [Five axiom reports](version2/evidence/reimport.log) · [Citation](CITATION.cff) · [AI disclosure](AI_USE.md)

Every vertex has a separate message for every other vertex. How much can coding save when each vertex has only three neighbors? We construct simple undirected graphs for every sufficiently large order $N$. One integer schedule works over every abelian group. Both directions share the capacity of a link. For even $N$ the graph is cubic and bipartite.

| Task | Upper bound for coding | Lower bound | Cost |
|---|---|---|---|
| All ordered pairs | $O_\epsilon(N(\log N)^{1/2+\epsilon})$ | $\Omega(N\log N)$ for fractional routing | Maximum edge load per symbol per pair |
| All ordered pairs | $O_\epsilon((\log N)^{1/2+\epsilon})$ | $\Omega(\sqrt{\log N})$ for causal linear codes over every field | Total scalar sends divided by $N^2$ and block length |
| Every permutation | $O_\epsilon((\log N)^{1/2+\epsilon})$ | $\Omega(\sqrt{\log N})$ for almost every permutation at fixed characteristic | Total scalar sends divided by $N$ and block length |

Here $\epsilon>0$ is fixed. The linear lower bounds hold on any graph of fixed bounded degree. The graph for the permutation count is fixed before choosing the permutation. The field within the specified characteristic, block length and code can vary with it. For every $0<\delta<1$, fewer than $N^{\delta N}$ permutations can cost at most $c\sqrt{\log N}$ for a sufficiently small $c>0$ depending on the degree bound and $\delta$.

The logarithmic exponent for optimal linear all-pairs cost is $1/2$. It remains open here whether the upper bound can attain the square-root scale with a constant factor. The argument also leaves open the largest possible advantage for unrestricted nonlinear codes and general demands.

## What changed since Hexagon v1

The [first preprint](https://hexagonmath.org/2612.04518v1) already stated the converse. The [final Lean module](extensions/native/EveryField.lean) now applies the upstream spectral-plane proof directly. The [high-girth theorem](version2/lean/LongTheorem.lean) verifies the leaf construction, scheduling and comparison with all fractional routings. The mathematical claims are unchanged.

[Version 2](version2/README.md) uses Lean 4.34.1. Its verification script assembles 7,496 pinned dependency source files into 406 units and builds four project units. The recorded run used two machines in stages, with cached Mathlib libraries and documented compatibility edits. We checked the five headline declarations again from the compiled objects in a fresh process. All five use only propositional extensionality, classical choice and quotient soundness. See the [full project log](version2/evidence/project.log) and [reproduction instructions](version2/README.md) for scope and limitations.

The root Lake project, [original guide](VERIFY.md), [example](scripts/examples.py), [paper](paper/paper.md) and [metadata](metadata/results.json) describe the [original software release](ORIGINAL.md). Use the version 2 instructions above for the expanded results.

OpenAI Codex contributed substantially to the mathematical work, Lean formalization, writing and review. Independent human verification and peer review remain outstanding. No claim of priority is made.
