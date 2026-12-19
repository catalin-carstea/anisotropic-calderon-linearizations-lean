# Third-party code and attribution

Original Lean code and packaging documentation use the [BSD 3-Clause License](LICENSE). The Lean development includes AI-assisted proof work. The manuscript retains its authorship and separate copyright.

## Earlier Calderón formalizations

The proof includes adaptations from Cătălin I. Cârstea and Lauri Oksanen's earlier one-patch Calderón formalization, including boundary layers, cap geometry, Carleman estimates, and the touching-ball argument. The adopted source locators appear in the Lean files. [Earlier Calderón formalization](https://github.com/catalin-carstea/openai-calderon-lean) · [Upstream BSD 3-Clause license](licenses/OpenAI-Calderon-BSD-3-Clause.txt)

The scalar boundary layer lineage includes material from the conformal Poisson formalization by Cătălin I. Cârstea, Tony Liimatainen, Yi-Hsuan Lin, and William Trad at revision `4cfcab036aedbb4f825a3aeb366da12fe5673ddd`. [Pinned source](https://github.com/catalin-carstea/arxiv-2610.13592-lean/tree/4cfcab036aedbb4f825a3aeb366da12fe5673ddd) · [Upstream BSD 3-Clause license](licenses/ConformalPoisson-BSD-3-Clause.txt) · [Boundary layer source notice](Proof/LocalCalderon/GlobalN1LayerProfiles.lean)

## Tau Ceti and Mathlib

Tau Ceti and Mathlib are pinned Lake dependencies. The proof tree also includes adaptations from both libraries and preserves the attribution in the checked files. The test-function formulation of `WeakPartial` in the Mathlib-only statement interface is adapted from Tau Ceti and carries an attribution in the source. The upstream Apache 2.0 licenses apply to the corresponding adapted portions. [Tau Ceti pin](https://github.com/TauCetiProject/TauCeti/tree/38eb8b2de5379f07b2aea8747ab644d8f6f3aef9) · [Tau Ceti license](licenses/TauCeti-Apache-2.0.txt) · [Mathlib pin](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) · [Mathlib license](licenses/Mathlib-Apache-2.0.txt)

Lean and the [other pinned build dependencies](lake-manifest.json) retain their own licenses.
