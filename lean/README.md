<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-09-000038](https://palomar-registry.org/entry?id=PALOMAR-2026-12-09-000038&version=2).**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 25, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_andruskiewitsch-2023-trivial-cocycle-nichols-algebra/
<!-- LIVE-LINKS-END -->

# Andruskiewitsch's (2023) trivial-cocycle Nichols algebra problem has a negative answer

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_andruskiewitsch-2023-trivial-cocycle-nichols-algebra/

Theorem numbers as in version 3 of the paper.

Version 3 of the paper (and the version 1 registry entry above) describes the earlier 10-declaration / 3-compared-statement release (tag `v2.01`), in which the quandle bound of Corollary 1.2 was stated per quandle; this release adds `cor_1_2_uniform`, proving the rack-independent uniform threshold `N(ε)` across all finite indecomposable quandles `|X| > 1` and characteristic-zero fields `k`.

Lean 4 source: https://github.com/david44hello/paper_andruskiewitsch-2023-trivial-cocycle-nichols-algebra/tree/main/lean (4 headline statements compared in `RegistryChallenge.lean` with `lake comparator` using `nanoda` 0.4.32; 11 library declarations checked).

All 11 checked declarations in `Nichols072/Paper/Statements.lean` — and the 4 compared headline theorems re-exported and proved in `RegistrySolution.lean` (`thm_1_1_dichotomy`, `cor_1_2_question_25`, `cor_1_2_uniform`, `thm_4_2_quandle_recursion`, matching the 4 open challenge statements in `RegistryChallenge.lean`) — are proved unconditionally from Lean's three standard axioms, with no custom axioms, no outside results assumed, and no own steps assumed, within the scopes stated below: Theorem 1.1 (finite nonempty rack dichotomy), Corollary 1.2 (per-rack form and rack-independent uniform quandle bound `cor_1_2_uniform`), Lemmas 2.2 and 2.3, Theorem 3.1, Corollary 3.2 (partition bound for finite non-quandle racks), Lemma 4.1 (non-2-Engel triple via a from-scratch proof of Baer's theorem), Theorem 4.2 (super-polynomial filtration recursion), Corollary 6.2 (infinite-rack extension), and Proposition 6.3 (explicit degree-4 relations in `𝔅(𝔻_3, 1)`).

Not formalized here: the Hardy–Ramanujan asymptotic for `q(n)`, graded algebra embeddings and unrestricted dimension monotonicity in Lemma 2.2 and Corollary 6.2 (where degreewise linear injections, finite-dimensional or finite-rack dimension bounds, and infinite growth of the finite subrack's algebra are formalized rather than the ambient algebra), degree-0 / scalar-factor / `M > |w|` / infinite-rack skew-derivation cases in Lemma 2.3, the separate algebra non-isomorphism statement in Proposition 6.3 (which proves the explicit kernel relations, linear independence, and strict degree-4 dimension drop), and the open Conjecture 6.4. See [WHAT_TO_READ.md](WHAT_TO_READ.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for exact scopes.

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, scans for forbidden constructs, and compares the axioms Lean reports for all 11 mapped declarations with [AUDIT.md](AUDIT.md).
3. To run the standalone statement-and-kernel comparison, run `lake comparator --config=comparator.json` (which compares all 4 headline statements in [RegistryChallenge.lean](RegistryChallenge.lean) against [RegistrySolution.lean](RegistrySolution.lean)).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
