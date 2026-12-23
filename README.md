# Andruskiewitsch's (2023) trivial-cocycle Nichols algebra problem has a negative answer

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/LVDON.UGMNC  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25531344  
**Preprint (v3, 20 pages, 3 figures):** [`andruskiewitsch_072_v3.pdf`](andruskiewitsch_072_v3.pdf) · [`andruskiewitsch_072_v3.tex`](andruskiewitsch_072_v3.tex)  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.24912620  
**Hexagon Math:** https://hexagonmath.org/2612.00639  
**Timestamp proofs:** [`timestamps/`](https://github.com/david44hello/paper_andruskiewitsch-2023-trivial-cocycle-nichols-algebra/tree/main/timestamps)

## Summary

In the classification of pointed Hopf algebras over non-abelian groups, Question 25 of Andruskiewitsch's (2023) survey asks whether a finite indecomposable rack of size greater than one with constant cocycle 1 can yield a Nichols algebra of finite Gelfand–Kirillov dimension. We prove that the answer is negative: over any field of characteristic zero, the Nichols algebra $\mathfrak{B}(X, \mathbf{1})$ of a finite rack $X$ with constant cocycle $\mathbf{1}$ has finite Gelfand–Kirillov dimension if and only if $X$ is trivial, in which case it is a polynomial ring. Quantitatively, $\dim \mathfrak{B}^n(X, \mathbf{1}) \ge q(n)$ (distinct-part partitions) for every finite non-quandle rack, and uniformly $\ge \exp\bigl((\frac{1}{2\log 2} - o(1))(\log n)^2\bigr)$ for every non-trivial finite indecomposable quandle, via a short, computer-free proof.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_andruskiewitsch-2023-trivial-cocycle-nichols-algebra/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-09-000038` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-09-000038&version=1 registers 3 selected statements, covering Theorem 1.1, Corollary 1.2, and Theorem 4.2, on tag https://github.com/david44hello/paper_andruskiewitsch-2023-trivial-cocycle-nichols-algebra/tree/v2.01/lean ). All 10 checked statements (Theorem 1.1 for nonempty finite racks, Corollary 1.2 where the quandle bound is stated for each quandle rather than uniformly across all quandles, Lemmas 2.2 and 2.3, Theorem 3.1, Corollary 3.2 giving the partition bound for all finite racks that are not quandles, Lemma 4.1, Theorem 4.2, Corollary 6.2, and Proposition 6.3) are proved unconditionally using only Lean's three standard axioms. The Hardy–Ramanujan asymptotic for q(n) and rack-independent uniformity in the statement of Corollary 1.2, graded algebra embeddings and unrestricted dimension monotonicity in Lemma 2.2 and Corollary 6.2 (where degreewise linear injections, finite-dimensional or finite-rack dimension bounds, and infinite growth of the finite subrack's algebra are formalized rather than the ambient algebra), arbitrary-rack skew derivations in Lemma 2.3 (where finite racks are required), and Conjecture 6.4 are not formalized in Lean.

## Rights

- Manuscript (`andruskiewitsch_072_v3.pdf`, `andruskiewitsch_072_v3.tex`): All rights reserved.
- `lean/` (tag `v2.01`): Apache License 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (34 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 02:11:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981009** (`2026-12-21 03:06:20 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:40:03 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
