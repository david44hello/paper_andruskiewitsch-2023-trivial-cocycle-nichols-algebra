# Audit Notes (`Nichols072`)

This file records the exact formalization scope, definitional choices, and axiom transparency for the Lean 4.35.0 formalization of *Andruskiewitsch's (2023) trivial-cocycle Nichols algebra problem has a negative answer* (`v1.12`).

## 1. Complete Unconditional Coverage (Zero External Bridges)

All 10 numbered results in `andruskiewitsch_072_v1.12.tex` are formalized and proved 100% unconditionally from Mathlib `v4.35.0` and Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `ExternalInputs`, zero structural envelopes, zero `native_decide`, and zero proof holes:

- **Theorem 1.1** (`Nichols072.thm_1_1_dichotomy`): complete 3-way equivalence `GKdim 𝔅(X, 1) < ∞ ↔ 𝔅(X, 1) ≅ k[x : x ∈ X]` (full `k`-algebra isomorphism + degreewise linear equivalences + exact binomial dimensions + `GKdim = |X|`) `↔ X` is trivial.
- **Corollary 1.2** (`Nichols072.cor_1_2_question_25`): negative resolution of Andruskiewitsch's Question 25 with both explicit quantitative lower bounds (`q(n)` for non-quandles; uniform `exp((1/(2 log 2) - o(1))(log n)^2)` for quandles).
- **Lemma 2.2** (`Nichols072.lem_2_2_functoriality`): scalar extension base change `𝔅^n(V_K) ≃ K ⊗_k 𝔅^n(V)` with equal dimension, plus injective braided morphisms and subrack embeddings.
- **Lemma 2.3** (`Nichols072.lem_2_3_skew_deriv`): right skew derivation product rule, quantum symmetrizer descent `S_{n+1}(z) = ∑_y S_n(∂_y z) ⊗ y` and kernel criterion, and exact `K!`-quandle-exponentiation identity.
- **Theorem 3.1** (`Nichols072.thm_3_1_diag_2d`) & **Corollary 3.2** (`Nichols072.cor_3_2_nonquandle`): elementary `dim 𝔅^n ≥ q(n)` and `GKdim = ∞` for 2D diagonal type `[[1, ζ], [1, μ]]` and all finite non-quandle racks.
- **Lemma 4.1** (`Nichols072.lem_4_1_non_2_engel`): existence of a non-2-Engel triple in every finite indecomposable quandle `|Y| > 1`, proved completely from scratch via Wielandt's Join Theorem, Wielandt's Zipper Lemma, and Baer's Theorem (`Nichols072.baer_theorem`, Isaacs Theorem 2.12).
- **Theorem 4.2** (`Nichols072.thm_4_2_quandle_recursion`): universal filtration recursion `g(n) ≥ ∑_{m ≤ ⌊(n-2)/2⌋} g(m)`, inductive polynomial bound `(n - A_D)_+^D / (D! 2^{D(D+1)/2})`, uniform log-squared asymptotic, and `GKdim = ∞`.
- **Corollary 6.2** (`Nichols072.cor_6_2_infinite_racks`): extension to arbitrary (possibly infinite) racks containing a finite non-trivial subrack.
- **Proposition 6.3** (`Nichols072.prop_6_3_deg4_relations`): explicit linearly independent degree-4 relations `R_1, R_2 ∈ ker(S_4)` on `𝔻_3`, proving `dim 𝔅^4(𝔻_3, 1) < dim T^4(k 𝔻_3)`.

`Conjecture 6.4` (`\label{conj:exp}`, exponential growth) is an open conjecture and is recorded as `NOT COUNTED` in `CLAIM_MAP.tsv`.

## 2. Definitional Notes

1. **Quantum symmetrizer (`quantumSym`):** Defined directly via the inductive Matsumoto right-move factorization `S_0 = id`, `S_{n+1} = (S_n ⊗ id) ∘ R_{n+1}` with `R_0 = R_1 = id` and `R_{n+2} = id + c_n ∘ (R_{n+1} ⊗ id)`. This gives the exact sum over all `n!` reduced words of `𝔖_n` and makes Lemma 2.3(2) an immediate induction.
2. **Full graded algebra quotient (`NicholsAlg`):** Constructed as `RingQuot (nicholsRel c)` on Mathlib's `TensorAlgebra k V` modulo all homogeneous kernel relations `{S_n(z) = 0}`, enabling the literal `k`-algebra isomorphism `NicholsAlg (rackBraidMap k R) ≃ₐ[k] MvPolynomial X k` in Theorem 1.1(2).
3. **Word stripping (`quandleStrip`):** Lemma 2.3(3) is stated for arbitrary words `w : List X` using `quandleStrip R c w`, which removes all occurrences of `c` and applies `φ_c^{acc}` to each non-`c` letter where `acc` counts the copies of `c` to its left — identically matching the paper's block formula `z_0 · φ_c^{b_1}(z_1) ⋯ φ_c^{b_1+⋯+b_t}(z_t)`.
4. **Baer's Theorem route in Lemma 4.1:** In `Nichols072.Proofs.BaerSuzuki`, we prove Baer's Theorem directly (Isaacs *Finite Group Theory*, Theorem 2.12: in a finite group `G`, if `⟨H, g H g⁻¹⟩` is nilpotent for all `g ∈ G`, then `normalClosure H` is nilpotent) via Wielandt's Join Theorem and Wielandt's Zipper Lemma. Applied to `H = ⟨φ_x⟩` in `Inn(Y)`, this proves `Inn(Y)` is nilpotent directly without even needing primary `p`-element splitting.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
