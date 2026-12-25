# What to Read (`Nichols072`)

A reader's map of the Lean 4 formalization of *Andruskiewitsch's (2023) trivial-cocycle Nichols algebra problem has a negative answer* (version 3 theorem numbering). Version 3 of the paper describes the earlier release (tag `v2.01`) where the quandle bound of Corollary 1.2 was stated per quandle; this release adds `Nichols072.Proofs.UniformBound` (`cor_1_2_uniform`), proving the rack-independent uniform threshold `N(ε)`.

The docstrings above the four compared theorems in `RegistryChallenge.lean` summarize their substantive mathematical hypotheses (leaving the explicit triple inequalities inside the paper's "non-2-Engel triple" shorthand for Theorem 4.2). All other comments of the library, also those at the head of a file, are short descriptions and do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## 1. Start Here: Frozen Statements & Comparator Interfaces

| File | Role |
|---|---|
| [`RegistryChallenge.lean`](RegistryChallenge.lean) | Standalone Mathlib-only 4-theorem challenge (pure term-mode, zero library imports, 4 open `sorry` placeholders: Theorem 1.1, Corollary 1.2 per-rack, Corollary 1.2(2) rack-independent uniform bound, Theorem 4.2) |
| [`RegistrySolution.lean`](RegistrySolution.lean) | Proved solution entry point matching `RegistryChallenge.lean` verbatim (`0` `sorry`) |
| [`PrintAxioms.lean`](PrintAxioms.lean) | Public `#check` and `#print axioms` verification for the 4 headline theorems |
| [`Nichols072/Paper/Statements.lean`](Nichols072/Paper/Statements.lean) | All 11 checked declarations covering the 10 numbered paper results (`0` `sorry`, zero external bridges) |
| [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) | Paper-claim to Lean-declaration mapping with exact version 3 TeX line numbers |
| [`PROOF_STEPS.tsv`](PROOF_STEPS.tsv) | Module-by-module proof route index |
| [`formalization.yaml`](formalization.yaml) | Formalization metadata, MSC 2020 tags, and background DOIs/arXiv IDs |

## 2. Core Definitions (`Nichols072/Defs/`)

- [`Nichols072/Defs/Rack.lean`](Nichols072/Defs/Rack.lean): `Rack`, left multiplication permutations `Rack.phi`, inner group `Rack.Inn`, predicates `IsTrivial`, `IsQuandle`, `IsFaithful`, `IsIndecomposable`, `IsSubrack`, `Rack.Hom`, `Rack.restrict`, and concrete racks `trivialRack`, `cyclicRack`, `dihedralQuandle3`.
- [`Nichols072/Defs/BraidedNichols.lean`](Nichols072/Defs/BraidedNichols.lean): Left-associated tensor powers `TensorPow`, `BraidedSpace`, `IsBraidedMap`, `lastBraid`, `rightMove` (`R_n`), `quantumSym` (`S_n`), degree components `NicholsDeg`, full algebra quotient `NicholsAlg`, Gelfand–Kirillov dimension `gkDim`, `rackBraidMap`, `diag2DBraidMap`, `rackPhiLin`, `rackPhiTensor`, exact right skew derivations `skewDeriv` / `skewDerivIter`, `tensorPowMul`, `wordTensor`, `listTensor`, and `baseChangeBraid`.
- [`Nichols072/Defs/PartitionsAndWords.lean`](Nichols072/Defs/PartitionsAndWords.lean): Distinct-part partition count `distinctPartitions` (`q(n)`), recursive shift `quandleShift` (`A_D = 4(2^D - 1)`), left-to-right `c`-stripping `quandleStrip`, word subspace `wordSubspace` / `wordSubspaceDim` (`g(n)`), and explicit `𝔖_3`-anti-invariant degree-4 vectors `d3Rel1`, `d3Rel2` on `𝔻_3`.

## 3. Proof Architecture (`Nichols072/Proofs/`)

- [`Nichols072/Proofs/FunctorialityAndSkew.lean`](Nichols072/Proofs/FunctorialityAndSkew.lean) -> Lemma 2.2 (`lem_2_2_functoriality`), Lemma 2.3 (`lem_2_3_skew_deriv`), and Proposition 6.3 (`prop_6_3_deg4_relations`).
- [`Nichols072/Proofs/BaerSuzuki.lean`](Nichols072/Proofs/BaerSuzuki.lean) -> Baer's Theorem (`baer_theorem`, Isaacs Theorem 2.12 via `p`-cores, a specialized zipper-style argument, and prime-power decomposition) and Lemma 4.1 (`lem_4_1_non_2_engel`).
- [`Nichols072/Proofs/QuandleRecursion.lean`](Nichols072/Proofs/QuandleRecursion.lean) -> Theorem 4.2 (`thm_4_2_quandle_recursion`).
- [`Nichols072/Proofs/Diag2DAndDichotomy.lean`](Nichols072/Proofs/Diag2DAndDichotomy.lean) -> Theorem 3.1 (`thm_3_1_diag_2d`), Corollary 3.2 (`cor_3_2_nonquandle`), Corollary 1.2 per-rack form (`cor_1_2_question_25`), Theorem 1.1 (`thm_1_1_dichotomy`), and Corollary 6.2 (`cor_6_2_infinite_racks`).
- [`Nichols072/Proofs/UniformBound.lean`](Nichols072/Proofs/UniformBound.lean) -> Corollary 1.2(2) rack-independent uniform bound (`cor_1_2_uniform`): explicit threshold `N(ε)` independent of `k`, `|X|`, and the orders of `φ_x`.

## 4. Scope & Zero External Bridges

All 11 checked declarations in `Nichols072/Paper/Statements.lean` — including the finite-group Baer's theorem step in Lemma 4.1 — are proved unconditionally from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and Mathlib `v4.35.0`, with zero custom axioms and zero external literature hypotheses. Not formalized: the Hardy–Ramanujan asymptotic for `q(n)`, graded algebra embeddings and unrestricted dimension monotonicity in Lemma 2.2 and Corollary 6.2 (where ambient infinite-rack `GKdim` is not formalized), degree-0 / scalar-factor / `M > |w|` / infinite-rack skew-derivation cases in Lemma 2.3, the separate algebra non-isomorphism statement in Proposition 6.3, and open Conjecture 6.4. See [`AUDIT_NOTES.md`](AUDIT_NOTES.md) for definitional notes.

## 5. How the Release Is Checked

All checks run with Lean `v4.35.0` and Mathlib `v4.35.0`:

- `bash scripts/check.sh` scans for forbidden constructs, builds the library, and confirms all 11 mapped declarations in `CLAIM_MAP.tsv` match [`AUDIT.md`](AUDIT.md) with only `propext`, `Classical.choice`, and `Quot.sound`.
- `lake comparator --config=comparator.json` verifies that all 4 headline statements in [`RegistryChallenge.lean`](RegistryChallenge.lean) are proved in [`RegistrySolution.lean`](RegistrySolution.lean) with identical statements and definitions using only Lean's three standard axioms.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
