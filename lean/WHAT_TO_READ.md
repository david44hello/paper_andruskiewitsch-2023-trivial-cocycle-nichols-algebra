# What to Read (`Nichols072`)

A concise reader's map of the complete, 100% unconditional Lean 4 formalization of *Andruskiewitsch's (2023) trivial-cocycle Nichols algebra problem has a negative answer* (`v1.12`).

## 1. Start Here: Frozen Statements & Comparator Interfaces

| File | Role |
|---|---|
| [`RegistryChallenge.lean`](RegistryChallenge.lean) | Standalone Mathlib-only 3-theorem challenge (`203` lines, pure term-mode, zero library imports, `3` open `sorry` placeholders: Theorem 1.1, Corollary 1.2, Theorem 4.2) |
| [`RegistrySolution.lean`](RegistrySolution.lean) | Proved standalone solution matching `RegistryChallenge.lean` verbatim (`0` `sorry`) |
| [`PrintAxioms.lean`](PrintAxioms.lean) | Quick public `#check` and `#print axioms` verification for the 3 headline theorems |
| [`Nichols072/Paper/Statements.lean`](Nichols072/Paper/Statements.lean) | All 10 numbered paper results (`0` `sorry`, zero external bridges) |
| [`../comparator/Challenge.lean`](../comparator/Challenge.lean) | Full 10-declaration minimal-mode comparator challenge |
| [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) | Paper-claim to Lean-declaration mapping with exact TeX line numbers |
| [`PROOF_STEPS.tsv`](PROOF_STEPS.tsv) | Module-by-module proof route index |
| [`formalization.yaml`](formalization.yaml) | Formalization metadata, MSC 2020 tags, and verified background DOIs/arXiv IDs |

## 2. Core Definitions (`Nichols072/Defs/`)

- [`Nichols072/Defs/Rack.lean`](Nichols072/Defs/Rack.lean): `Rack`, left multiplication permutations `Rack.phi`, inner group `Rack.Inn`, predicates `IsTrivial`, `IsQuandle`, `IsFaithful`, `IsIndecomposable`, `IsSubrack`, `Rack.Hom`, `Rack.restrict`, and concrete racks `trivialRack`, `cyclicRack`, `dihedralQuandle3`.
- [`Nichols072/Defs/BraidedNichols.lean`](Nichols072/Defs/BraidedNichols.lean): Left-associated tensor powers `TensorPow`, `BraidedSpace`, `IsBraidedMap`, `lastBraid`, `rightMove` (`R_n`), `quantumSym` (`S_n`), degree components `NicholsDeg`, full algebra quotient `NicholsAlg`, Gelfand–Kirillov dimension `gkDim`, `rackBraidMap`, `diag2DBraidMap`, `rackPhiLin`, `rackPhiTensor`, exact right skew derivations `skewDeriv` / `skewDerivIter`, `tensorPowMul`, `wordTensor`, `listTensor`, and `baseChangeBraid`.
- [`Nichols072/Defs/PartitionsAndWords.lean`](Nichols072/Defs/PartitionsAndWords.lean): Distinct-part partition count `distinctPartitions` (`q(n)`), recursive shift `quandleShift` (`A_D = 4(2^D - 1)`), left-to-right `c`-stripping `quandleStrip`, word subspace `wordSubspace` / `wordSubspaceDim` (`g(n)`), and explicit `𝔖_3`-anti-invariant degree-4 vectors `d3Rel1`, `d3Rel2` on `𝔻_3`.

## 3. Proof Architecture (`Nichols072/Proofs/`)

- [`Nichols072/Proofs/FunctorialityAndSkew.lean`](Nichols072/Proofs/FunctorialityAndSkew.lean) → Lemma 2.2 (`lem_2_2_functoriality`), Lemma 2.3 (`lem_2_3_skew_deriv`), and Proposition 6.3 (`prop_6_3_deg4_relations`): exact scalar extension and injective braided functoriality, right skew derivation product rule, quantum symmetrizer descent `S_{n+1}(z) = ∑_y S_n(∂_y z) ⊗ y`, exact `K!`-quandle-exponentiation identity, and explicit linearly independent degree-4 relations `R_1, R_2 ∈ ker(S_4)` on `𝔻_3`.
- [`Nichols072/Proofs/BaerSuzuki.lean`](Nichols072/Proofs/BaerSuzuki.lean) → Baer's Theorem (`baer_theorem`, Isaacs Theorem 2.12) and Lemma 4.1 (`lem_4_1_non_2_engel`): complete from-scratch Mathlib proof of Wielandt's Join Theorem, Wielandt's Zipper Lemma, Baer's Theorem, Fitting/Frattini cyclic nilpotent step, and existence of a non-2-Engel triple in every finite indecomposable quandle `|Y| > 1`.
- [`Nichols072/Proofs/QuandleRecursion.lean`](Nichols072/Proofs/QuandleRecursion.lean) → Theorem 4.2 (`thm_4_2_quandle_recursion`): pairwise distinct `(a, b, c)`, consecutive covering `U_r ∪ U_{r+1} = S`, filtration `W_{n,k}` and decoding operators `Φ_k = (1/k!) ∂_c^k ∘ ∂_a`, telescoping recursion `g(n) ≥ ∑_{m ≤ ⌊(n-2)/2⌋} g(m)`, inductive polynomial bound, uniform `(1/(2 log 2) - o(1))(log n)^2` asymptotic, and `GKdim = ∞`.
- [`Nichols072/Proofs/Diag2DAndDichotomy.lean`](Nichols072/Proofs/Diag2DAndDichotomy.lean) → Theorem 3.1 (`thm_3_1_diag_2d`), Corollary 3.2 (`cor_3_2_nonquandle`), Corollary 1.2 (`cor_1_2_question_25`), Theorem 1.1 (`thm_1_1_dichotomy`), and Corollary 6.2 (`cor_6_2_infinite_racks`): 2D diagonal lower bound `dim 𝔅^n ≥ q(n)` via `∂_0^M ∂_1` triangularity, cyclic subrack `C_d` Fourier plane, minimal decomposable subrack `X_1 ⊔ X_2` orbit-sum Fourier plane, trivial-rack polynomial algebra isomorphism `𝔅(X, 1) ≃ₐ[k] k[x : x ∈ X]` with `GKdim = |X|`, complete finite-rack dichotomy, negative resolution of Question 25, and infinite-rack extension.

## 4. Zero External Bridges

Every result in the paper — all 10 numbered theorems, corollaries, lemmas, and propositions, including the finite-group Baer's theorem step in Lemma 4.1 — is proved 100% unconditionally from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and Mathlib `v4.35.0`, with zero custom axioms and zero external literature hypotheses. See [`AUDIT_NOTES.md`](AUDIT_NOTES.md) for definitional notes.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
