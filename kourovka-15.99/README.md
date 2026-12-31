# Kourovka Notebook Problem 15.99: an affirmative answer, with a Lean 4 formalization

Problem 15.99 of the Kourovka Notebook (W. J. Shi) asks whether, for every positive integer k, there is an n such that exactly k groups of order n exist up to isomorphism. This folder contains a paper that answers the question affirmatively, and the Lean 4 development in which the statement was checked.

**Status.** The mathematics, the programs and the Lean code were produced by AI systems (ChatGPT-based agents, Claude, Google Gemini and xAI Grok) under the direction of Takumi Ishii. No mathematician has yet checked the proof in detail. Under the Kourovka Notebook's current policy, such a solution is marked with ♯ until it has been verified by mathematicians.

## What was checked

The original statement of Problem 15.99, with no restriction that n be odd,

```lean
theorem Kourovka1599.original_closed_candidate : Kourovka1599.OriginalStatement
-- OriginalStatement : ∀ k : ℕ, 0 < k → ∃ n : ℕ, 0 < n ∧ gnu n = k
```

was accepted by Lean 4.35.0 in the pinned proof environment. Its axiom report lists only `propext`, `Classical.choice` and `Quot.sound`; in particular neither `sorry` nor `native_decide` is used. The transcripts of both runs are in `evidence/final-runs.md`.

`gnu n` is defined in `lean/Kourovka/Statement.lean` directly, as the number of group structures on `Fin n` up to isomorphism (`Nat.card` of a quotient), not through any library notion of "number of groups".

The stronger statement that n can always be taken odd,

```lean
theorem Kourovka1599.oddOrder_closed_candidate : Kourovka1599.OddOrderStatement
-- OddOrderStatement : ∀ k : ℕ, 0 < k → ∃ n : ℕ, 0 < n ∧ Odd n ∧ gnu n = k
```

was accepted in a second run in the same environment, with the same three axioms (`lean/drafts/WholeProofOddDraft.lean`).

## What was not checked

- Both final declarations were checked in a pinned environment assembled from the compiled files of the separate parts (`manifests/final-project-compiled-files-SHA256.tsv`, 35,935 files, about 63 GB). The whole development has not yet been rebuilt from source in a single run.
- An independent replay with `leanchecker` was done only for the analytic part (`R12AnalyticUpstreamV2`).
- `lean/CheckWholeProof.lean` is included as source only; it has not been run.

## Dependencies

Pinned, not redistributed:

| development | commit | license |
|---|---|---|
| Mathlib | 56a005855ea17e0b0958f73ec801ae140b0a1679 | Apache 2.0 |
| PrimeCert (B. Mehta), primality certificates | 5c55752a2fcdf49b8d67f93484414d5f79231295 | MIT |
| calr3/ternary-goldbach, explicit estimates for ternary Goldbach | 2301f04178cba29cd64c60633b0798bb71319612 | Apache 2.0 |
| lsernau/grh-lean, a formal proof of GRH for Dirichlet L-functions | 72fead102f663d5c7a407964a13dc0cf9d977207 | Apache 2.0 |

Vendored: `lean/vendor/p3group` (Li Xiang, classification of groups of order p³, Apache 2.0, one line changed; see its `NOTICE.md`).

GRH is not an additional axiom of the final declaration: the GRH formalization enters only as an imported theorem. The paper also describes a route that uses Platt's finite verification of GRH and the explicit bounds of Bennett, Martin, O'Bryant and Rechnitzer instead; that route has not been fully formalized.

## Layout

```
paper/                the paper (Markdown)
programs/             human-readable proof sources: programs, audits and logs listed in Appendix B.2 of the paper
lean/                 hand-written Lean sources, lakefile, the final file drafts/WholeProofClosedDraft.lean
lean/vendor/p3group/  vendored p3group
analytic/             the analytic part (five-prime representation for k ≥ 2·10^24) and its adapters to TG and GRH
generators/           programs that generate the certificate modules (R7, R8, F5, seed) and their fixed inputs
manifests/            SHA-256 lists: generated sources, F5 input chunks, the compiled files of the final environment
evidence/             the transcripts of the two final runs
data/                 the F5 production inputs (in two parts) and the generated R7 and R8 sources, as archives
```

Three archives are kept in `data/`. The F5 input archive is split into two parts because of GitHub's limit of 100 MB per file; join them with

```sh
cat data/f5-production-input.tar.part0 data/f5-production-input.tar.part1 > f5-production-input.tar
```

| file | bytes | SHA-256 |
|---|---:|---|
| `f5-production-input.tar` (joined) | 172,462,080 | fa2f236b2d9cffa28831ae700d10df24ddaf3289252c78602114ade7f047f9b7 |
| `data/f5-production-input.tar.part0` | 86,231,040 | f7732ce0469f75ef46ee04995e7631a3eccefdf4be77f75a198355965162e0a4 |
| `data/f5-production-input.tar.part1` | 86,231,040 | fed5f18448afe36a22b8efc92bc17ea0b16a2eb67094297e3ea1adbd5d9b4766 |
| `data/r7-generated-sources.tar.xz` | 24,484,268 | 34f48febae7e8b9dace6e57aed4608e04dd66588568ffd527de637da12a60bcb |
| `data/r8-generated-sources.tar.xz` | 87,696,328 | df89cdef9d2dad498a5a79594d9eeca6100806634575a3c59b6df3f152a61f24 |

## Generated certificate modules

Most of the development consists of generated certificate modules. The table says, for each part, whether its sources are in this bundle or are produced by a generator here, and how far the regenerated sources were compared with the sources used in the checked build (by SHA-256).

| part | files | sources | regenerated and compared |
|---|---:|---|---|
| hand-written modules, R4 seeds and ladder (`lean/`) | 265 | included | not needed (these are the checked sources, SHA-256 in `SHA256SUMS`) |
| analytic part (`analytic/`) | 319 | included | not needed |
| R7 prime ladders and seed shards | 619 | generator (`generators/r7`), also given as `data/r7-generated-sources.tar.xz` | all 619 match `generators/r7/full-generated/*.json` |
| R8 weighted-forest certificates | 794 | generator (`generators/r8`), also given as `data/r8-generated-sources.tar.xz` | all 396 joins and the top module match the build records; 11 of 396 range modules checked by sample, all match |
| F5 bridge offers (prime certificates and offers) | 23,694 | generator (`generators/f5`) from the production inputs in `data/f5-production-input.tar.part0` and `.part1` (1,397 chunks with 3,410,948 Pocklington certificates, the 11 lane configurations and results, `final.json`) | all 1,397 input chunks match `manifests/f5-input-chunks-SHA256SUMS.txt`; 4 chunks regenerated (36 source files, four lanes in all three stages), all match |
| seed residual intervals | 1,008 | generator (`generators/seed`); indices 0–264 use `seed_production_residual.py`, 265–1007 the same producer restricted to `subset-all1008.jsonl` | 9 of 1,008, all match `manifests/seed-residual-sources-SHA256.tsv` |
| seed base (p² and p³ prime certificates, bitmaps, super-blocks) | 3,787 | generator (`generators/seed`) | 21 sampled files with a recorded SHA-256, all match; source SHA-256 are recorded for 1,775 of the base files (`manifests/seed-base-sources-SHA256.tsv`) |

A sampled match means that the regenerated file is byte-for-byte the file that was compiled; it is not a separate check of the proof, which is what the Lean kernel does when the regenerated sources are built.

## Building

The final environment needs Lean 4.35.0 (`lean-toolchain`), Mathlib 56a00585 with PrimeCert 5c55752a (`lean/lake-manifest.json`), calr3/ternary-goldbach 2301f04 and lsernau/grh-lean 72fead1.

1. Regenerate the certificate sources, from the folder that holds `lean/`. Join the two parts of the F5 input archive as above and unpack it into `data/f5-run` first (`mkdir -p data/f5-run && tar -xf f5-production-input.tar -C data/f5-run`).
   - R7: in `generators/r7`, run `bash regenerate.sh` (about 2 minutes; it rebuilds its own inputs and checks both manifests), then copy `Kourovka/R7*` into `lean/Kourovka/`.
   - R8: in `generators/r8`, run `g++ -O2 -std=c++17 r8_dag_pilot.cpp -o r8_dag_pilot && ./r8_dag_pilot 1621131` (about 30 s; the table `r8-pilot.tsv` must have SHA-256 e25fe328…), then `python3 -I r8_sources_only.py . ../../lean` (794 files, 765 MB; it also writes `r8-sources-manifest.json` next to `lean/`).
   - F5: from `lean/`, for each of the 11 lanes, `python3 ../generators/f5/production_lean_lane.py ../data/f5-run/stage<s>/lane<r> --stage <s>` (without `--build` it only writes the sources); `f5_chunk_regen.py` regenerates a single chunk.
   - Seed: `seed_prime_cert_gen.py` and `seed_production_primes.py` (`p3`, then `super`) for the base, `seed_production_residual.py` / `seed_residual_subset_adapter.py` for the residuals, with the inputs in `generators/seed/inputs`.
2. Build the parts and check the two final files with `lean drafts/WholeProofClosedDraft.lean` and `lean drafts/WholeProofOddDraft.lean`. The lakefile in `lean/` declares the libraries `Kourovka`, `P3Group` and `R8DAG`; the R8 modules were built with `generators/r8/r8_independent_production.py --execute`, the F5 and seed modules with the `--build` option of their generators, and the analytic part with its own project in `analytic/` against the pinned TG and GRH builds.

Resources: the compiled files of the final environment take about 63 GB (35,935 files), plus about 8 GB for Mathlib and the other packages. The final check ran on a machine with 16 cores and 128 GiB of memory; the replay of the analytic part alone peaked at 13.4 GB. The original builds were spread over several machines and took days; a complete rebuild from source in one run has not been done.

## Notes on the sources

The sources are published exactly as they were checked, so that their SHA-256 match the checked build. For this reason some comments still carry internal work labels from the development (for example "Duet draft" or "W1599-17 G17"); they have no mathematical meaning.

The files in `programs/` were tidied before publication: internal adoption memos were removed, the covering notes on two review answers were replaced by one English line, and the production runbook was reduced to its reproduction steps (Appendix B.1 of the paper). The digests in Appendix B.2 are those of the tidied files.

## License

- Paper (`paper/`): Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/
- Lean code and programs: Apache License 2.0 (`LICENSE`).
- Vendored and pinned third-party code keeps its own license (see above).
