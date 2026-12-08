# Andruskiewitsch's (2023) trivial-cocycle Nichols algebra problem has a negative answer — Lean 4 Formalization

Author: Dave Goel
ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943)

Complete, 100% unconditional Lean `v4.35.0` formalization of *Andruskiewitsch's (2023) trivial-cocycle Nichols algebra problem has a negative answer* (`v1.12`, Zenodo Concept DOI `10.5281/zenodo.24912620`, `v1.12` DOI `10.5281/zenodo.24912621`, Hexagon `2612.00639`).

## Headline Palomar Targets (`lean/RegistryChallenge.lean`, `203` lines)

Three standalone, pure-Mathlib research theorems verified from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone with zero custom axioms and zero external bridges:

1. `Nichols072Registry.thm_1_1_dichotomy` (**Theorem 1.1**): Complete 3-way dichotomy for every finite nonempty rack `(X, ▷)` at constant cocycle `1` over any field `k` of characteristic `0`: `GKdim 𝔅(X, 1) < ∞ ↔ 𝔅(X, 1) ≅ k[x : x ∈ X]` (full `k`-algebra isomorphism, degreewise linear equivalences, exact binomial dimensions `C(n + |X| - 1, |X| - 1)`, and `GKdim = |X|`) `↔ X` is trivial.
2. `Nichols072Registry.cor_1_2_question_25` (**Corollary 1.2**): Complete negative resolution of Andruskiewitsch's (2023) Question 25 (`GKdim 𝔅(X, 1) = ∞` for every finite indecomposable rack `1 < |X| < ∞`), with explicit lower bounds `dim 𝔅^n ≥ q(n)` (non-quandles) and uniform `log dim 𝔅^n ≥ (1/(2 log 2) - o(1)) (log n)^2` (quandles).
3. `Nichols072Registry.thm_4_2_quandle_recursion` (**Theorem 4.2**): Universal super-polynomial filtration recursion `g(n) ≥ ∑_{m ≤ ⌊(n-2)/2⌋} g(m)`, inductive polynomial bounds `(n - A_D)_+^D / (D! 2^{D(D+1)/2})`, uniform `(log n)^2` growth, and `GKdim = ∞` for finite quandles with a non-2-Engel triple.

All supporting theorems of the paper — including a complete from-scratch Mathlib proof of Baer's Theorem (Isaacs Theorem 2.12 via Wielandt's Join Theorem and Zipper Lemma), Lemma 2.2, Lemma 2.3, Theorem 3.1, Corollary 3.2, Lemma 4.1, Corollary 6.2, and Proposition 6.3 (`10/10` numbered paper results) — are proved unconditionally in `lean/Nichols072/`.

## Quick Start

```bash
cd lean
bash scripts/check.sh          # full build, source scan, and CLAIM_MAP axiom audit
lake env lean PrintAxioms.lean # #check and #print axioms for the 3 headline theorems
```

See [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/AUDIT_NOTES.md`](lean/AUDIT_NOTES.md).

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
