# Contributions and use of AI

**All-pairs network coding from exact Fourier circuits**

Joshua Nunley · Research preprint · Version 0.2.0

Joshua Nunley directed the research program, set the priorities for complexity bounds, requested Lean verification and a separate review, and authorized public release. OpenAI Codex contributed substantially to the research. The work for this release used GPT-6.

## Version 0.2.0

Codex developed the extension to all sufficiently large orders, the converse and permutation estimates, and the Lean proofs and reproduction scripts. The manuscript credits earlier work, in particular the upstream Fourier and spectral results, the lower bound of Wang and Wu and the subdivision argument of Zhang, Li and Li. The [verification guide](version2/README.md) describes the grouped dependency build, compatibility edits, cached libraries and fresh import. The recorded build ran in stages. The combined one-command rebuild has not been repeated from an empty directory.

A separate fresh-context Codex reviewer inspected the high-girth argument, proposed source inventory and five reimport reports. The review led to clarifications about the fixed degree bound, the use of the construction for every sufficiently large even order, and comparing the generated sources with the published hashes. The reviewer did not rerun Lean or establish priority. No part of the paper has been reported as checked and understood by a human.

## Mathematical work in v0.1.0

Codex developed the network construction and formalization, wrote the manuscript and examples, adapted the verification scripts and prepared the compatibility patch. The research program drew on tensor methods, including the use of a tensor power of a small Fourier table. The typesetting and release conventions follow earlier repositories by the author.

The Fourier circuit estimate is due to OpenAI. This project rebuilds the relevant upstream Lean dependency, with [source and port details](VERIFY.md). The [Lean proof by Chris Poole](https://github.com/chris1234555/ncc-certificate/blob/main/NccCert/UnboundedGap.lean) already transfers Fourier circuits to an unbounded gap. This project does not use his code. The earlier connection between shifts and the network coding conjecture, previous counterexamples and amplification results, and the separate lower bound by Wang and Wu are described in [the manuscript](paper/paper.md). The comparison with that lower bound and the high-girth corollary are handwritten arguments outside the formal result.

## Review record for v0.1.0

A separate fresh-context Codex reviewer read the manuscript, the 43 local Lean modules and verification scripts. The reviewer checked causality, edge loads, routing, the quantifiers over groups, and whether the endpoints include every vertex. The reviewer independently fetched the 162 upstream files, checked the four compilation-unit hashes and 230 axiom reports, reproduced the simulation and tested small identities and bounds. The reviewer did not rerun Lean, check the proof of the external lower bound or validate the near-logarithmic claim in the separate AI draft.

The reviewer found no defect in the main result. The review led to added references, a precise degree bound, a corrected Lake project name and a clarification about the infimum over block lengths. Section 2 now includes the specialization argument for arbitrary characteristic-two fields. This is an AI review. Independent human verification and peer review remain outstanding. No claim of priority is made.
