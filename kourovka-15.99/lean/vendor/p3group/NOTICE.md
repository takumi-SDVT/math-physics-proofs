# Third-party code: p3group (classification of groups of order p^3)

`P3Group.lean` and `P3Group/*.lean` in this folder are third-party code, kept separate from the rest of this development.

- Source: Li Xiang, "Classifying the Groups of Order p^3 in Lean", arXiv 2606.26141 (June 2026).
- Upstream: https://github.com/lixiang90/p3group, commit 822647a71aedace398cb886eb9a6b7993096e53b (2026-08-02).
- Copyright: Copyright (c) 2026 lixiang90 (file headers; Authors: P3Group contributors).
- License: Apache License 2.0, as stated in the upstream README (included as `README.upstream.md`) and in the headers of `AbelianCase.lean`, `Classification.lean`, `Defs.lean`, `NonAbelianCase.lean` and `Structural.lean`. `P3Group.lean` and `P3Group/Basic.lean` carry no header; they are treated as Apache 2.0 under the repository-wide statement in the upstream README. The upstream repository has no LICENSE file, so the full text of the Apache License 2.0 (sha256 cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30) is included here as `LICENSE`.
- Modification: one line of `P3Group/AbelianCase.lean`, for a change in the Mathlib API. `Finset.prod_le_prod (fun _ _ => by omega) (fun i _ => hn_ge_p i)` was replaced by `Finset.prod_le_prod' (fun i _ => hn_ge_p i)`, and a notice of the change was added to the top of that file. All other files are unchanged; compare `SHA256SUMS` with `SHA256SUMS.upstream`.
- Build: Lean 4.35.0 with Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679, as `lean_lib P3Group` with the upstream `leanOptions` (see `lakefile.upstream.toml`). `build.log` and `axioms.log` record the build; `P3Group.classification` and the other main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
- Content used here: `P3Group.classification` (every group of order p^3 is isomorphic to one of five standard groups) and the theorems that these five are pairwise non-isomorphic. The count `gnu (p ^ 3) = 5` in the sense of `Kourovka/Statement.lean` is proved separately in `Kourovka/P3Count.lean`.
