# Andruskiewitsch's (2023) trivial-cocycle Nichols algebra problem has a negative answer

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

**Preprint (v2, 20 pages, 3 figures):** [`andruskiewitsch_072_v2.pdf`](andruskiewitsch_072_v2.pdf) · [`andruskiewitsch_072_v2.tex`](andruskiewitsch_072_v2.tex)
**Zenodo DOI (latest):** https://doi.org/10.5281/zenodo.24912620 (v2: https://doi.org/10.5281/zenodo.25468351 ; v1.12: https://doi.org/10.5281/zenodo.24912621 )
**Hexagon Math:** https://hexagonmath.org/2612.00639 (`hexagon:2612.00639`)
**Timestamp proofs:** [`timestamps/`](https://github.com/david44hello/paper_andruskiewitsch-2023-trivial-cocycle-nichols-algebra/tree/main/timestamps)

## Summary

In the classification of pointed Hopf algebras over non-abelian groups, Question 25 of Andruskiewitsch's (2023) survey asks whether a finite indecomposable rack of size greater than one with constant cocycle 1 can yield a Nichols algebra of finite Gelfand–Kirillov dimension. We prove that the answer is negative: over any field of characteristic zero, the Nichols algebra $\mathfrak{B}(X, \mathbf{1})$ of a finite rack $X$ with constant cocycle $\mathbf{1}$ has finite Gelfand–Kirillov dimension if and only if $X$ is trivial, in which case it is a polynomial ring. Quantitatively, $\dim \mathfrak{B}^n(X, \mathbf{1}) \ge q(n)$ (distinct-part partitions) for every finite non-quandle rack, and uniformly $\ge \exp\bigl((\frac{1}{2\log 2} - o(1))(\log n)^2\bigr)$ for every non-trivial finite indecomposable quandle, via a short, computer-free proof. These results are verified in Lean.

## Lean 4 Verification & Palomar Registration

- **Full Lean 4 comparison (`v2.01`, 10 statements, unconditional):** [`lean/`](https://github.com/david44hello/paper_andruskiewitsch-2023-trivial-cocycle-nichols-algebra/tree/v2.01/lean) — verified in Lean 4 using only Lean's three standard axioms (zero custom axioms), checked standalone with `lake comparator` using `nanoda` 0.4.32 across all 10 paper statements.
- **Palomar registration (`3` selected statements):** [PALOMAR-2026-12-09-000038 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-09-000038&version=1) — covers Theorem 1.1, Corollary 1.2, and Theorem 4.2 (kept distinct from the full 10-statement comparison). The dichotomy concerns nonempty finite racks over a field of characteristic zero; the partition bound applies to all finite racks that are not quandles; Theorem 4.2 gives the recursion for quandles with the specified pair of elements, and Lemma 4.1 supplies such a pair for every finite indecomposable quandle with more than one element.

## Rights

- Manuscript (`andruskiewitsch_072_v2.pdf`, `andruskiewitsch_072_v2.tex`): All rights reserved.
- `lean/` (tag `v2.01`): Apache License 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (34 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 02:11:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981009** (`2026-12-21 03:06:20 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
