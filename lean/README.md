# Lean 4 Formalization (`Nichols072`)

Complete, 100% unconditional Lean `v4.35.0` formalization of *Andruskiewitsch's (2023) trivial-cocycle Nichols algebra problem has a negative answer* (`v1.12`, Dave Goel) — proving all **10/10** numbered results from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone with zero external bridges.

## Headline Palomar Targets (`lean/RegistryChallenge.lean`, `203` lines)

1. `Nichols072Registry.thm_1_1_dichotomy` (**Theorem 1.1**): Complete 3-way dichotomy `GKdim 𝔅(X, 1) < ∞ ↔ 𝔅(X, 1) ≅ k[x : x ∈ X] ↔ X` is trivial for every finite nonempty rack over characteristic `0`.
2. `Nichols072Registry.cor_1_2_question_25` (**Corollary 1.2**): Complete negative resolution of Andruskiewitsch's Question 25 (`GKdim 𝔅(X, 1) = ∞` for every finite indecomposable rack `1 < |X| < ∞`), with explicit bounds `dim 𝔅^n ≥ q(n)` (non-quandles) and uniform `log dim 𝔅^n ≥ (1/(2 log 2) - o(1)) (log n)^2` (quandles).
3. `Nichols072Registry.thm_4_2_quandle_recursion` (**Theorem 4.2**): Universal super-polynomial filtration recursion `g(n) ≥ ∑_{m ≤ ⌊(n-2)/2⌋} g(m)`, explicit polynomial bounds, uniform `(log n)^2` growth, and `GKdim = ∞` for finite quandles with a non-2-Engel triple.

All supporting theorems (Baer's Theorem via Wielandt's Join/Zipper Lemma, Lemma 2.2, Lemma 2.3, Theorem 3.1, Corollary 3.2, Lemma 4.1, Corollary 6.2, Proposition 6.3) are proved unconditionally in `lean/Nichols072/`.

## Quick Verification

```bash
cd lean
bash scripts/check.sh          # full build + source scan + CLAIM_MAP axiom audit
lake env lean PrintAxioms.lean # #check and #print axioms for the 3 headline theorems
bash scripts/kernel_replay.sh  # whole-library export replay across 6 independent kernels
```

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for a guided tour, [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the paper-to-Lean index, and [`AUDIT_NOTES.md`](AUDIT_NOTES.md) for scope and definitional notes.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
