/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Nichols072.Defs.PartitionsAndWords
public import Nichols072.Proofs.BaerSuzuki
public import Nichols072.Proofs.Diag2DAndDichotomy
public import Nichols072.Proofs.FunctorialityAndSkew
public import Nichols072.Proofs.QuandleRecursion
public import Nichols072.Proofs.UniformBound

@[expose] public section

open scoped TensorProduct

namespace Nichols072

universe u

/-- **Theorem 1.1 (Complete dichotomy for finite racks with constant cocycle `1`).**
Over any field `k` of characteristic `0` and any finite nonempty rack `(X, ▷)`, the following
three conditions are equivalent:
(1) `GKdim 𝔅(X, 1) < ∞`;
(2) `𝔅(X, 1) ≅ k[x : x ∈ X]` as `k`-algebras, with degreewise linear equivalences
`𝔅^n(X, 1) ≃ k[x]_n`, `dim 𝔅^n(X, 1) = C(n + |X| - 1, |X| - 1)`, and `GKdim = |X|`;
(3) `X` is a trivial rack (`x ▷ y = y` for all `x, y ∈ X`). -/
theorem thm_1_1_dichotomy {k X : Type u} [Field k] [CharZero k] [Fintype X] [Nonempty X]
    (R : Rack X) :
    (gkDim (nicholsDim (rackBraidMap k R)) < ⊤ ↔
      (Nonempty (NicholsAlg (rackBraidMap k R) ≃ₐ[k] MvPolynomial X k) ∧
        (∀ n : ℕ,
          Nonempty
            (NicholsDeg (rackBraidMap k R) n ≃ₗ[k] MvPolynomial.homogeneousSubmodule X k n) ∧
          nicholsDim (rackBraidMap k R) n =
            (n + Fintype.card X - 1).choose (Fintype.card X - 1)) ∧
        gkDim (nicholsDim (rackBraidMap k R)) = (Fintype.card X : EReal))) ∧
    ((Nonempty (NicholsAlg (rackBraidMap k R) ≃ₐ[k] MvPolynomial X k) ∧
        (∀ n : ℕ,
          Nonempty
            (NicholsDeg (rackBraidMap k R) n ≃ₗ[k] MvPolynomial.homogeneousSubmodule X k n) ∧
          nicholsDim (rackBraidMap k R) n =
            (n + Fintype.card X - 1).choose (Fintype.card X - 1)) ∧
        gkDim (nicholsDim (rackBraidMap k R)) = (Fintype.card X : EReal)) ↔
      R.IsTrivial) :=
  proof_thm_1_1_dichotomy R

/-- **Corollary 1.2 (Negative resolution of Andruskiewitsch's Question 25, per-rack form).**
For every finite indecomposable rack `X` with `1 < |X| < ∞` over a field `k` of characteristic `0`,
`GKdim 𝔅(X, 1) = ∞`; quantitatively, `dim 𝔅^n(X, 1) ≥ q(n)` if `X` is not a quandle, and
`log dim 𝔅^n(X, 1) ≥ (1/(2 log 2) - o(1)) (log n)^2` as `n → ∞` if `X` is a quandle.
See `cor_1_2_uniform` for the rack-independent uniform bound. -/
theorem cor_1_2_question_25 {k X : Type u} [Field k] [CharZero k] [Fintype X]
    (R : Rack X) (hind : R.IsIndecomposable) (hcard : 1 < Fintype.card X) :
    gkDim (nicholsDim (rackBraidMap k R)) = ⊤ ∧
    (¬ R.IsQuandle → ∀ n : ℕ, distinctPartitions n ≤ nicholsDim (rackBraidMap k R) n) ∧
    (R.IsQuandle →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in Filter.atTop,
          (1 / (2 * Real.log 2) - ε) * (Real.log (n : ℝ)) ^ 2 ≤
            Real.log (nicholsDim (rackBraidMap k R) n : ℝ)) :=
  proof_cor_1_2_question_25 R hind hcard

/-- **Corollary 1.2(2) (Rack-independent uniform lower bound for finite indecomposable quandles).**
For every `ε > 0`, there exists a single `N : ℕ` (independent of `k`, `|X|`, and the orders of the
left multiplications `φ_x`) such that for every field `k` of characteristic `0`, every finite
indecomposable quandle `X` with `|X| > 1`, and every `n ≥ N`,
`log dim 𝔅^n(X, 1) ≥ (1/(2 log 2) - ε) (log n)^2`. -/
theorem cor_1_2_uniform :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ {k X : Type u} [Field k] [CharZero k] [Fintype X] (R : Rack X),
      R.IsQuandle → R.IsIndecomposable → 1 < Fintype.card X → ∀ n : ℕ, N ≤ n →
        (1 / (2 * Real.log 2) - ε) * (Real.log (n : ℝ)) ^ 2 ≤
          Real.log (nicholsDim (rackBraidMap k R) n : ℝ) :=
  proof_cor_1_2_uniform

/-- **Lemma 2.2 (Base change and braided functoriality).**
(1) Scalar extension along `K/k` commutes with `𝔅^n` and preserves dimension.
(2) Injective braided maps and subrack inclusions induce injective degree maps and
dimension monotonicity. -/
theorem lem_2_2_functoriality :
    (∀ {k K V : Type u} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
      (B : BraidedSpace k V) (n : ℕ),
      Nonempty
        (NicholsDeg (baseChangeBraid K B.braid.toLinearMap) n ≃ₗ[K]
          K ⊗[k] NicholsDeg B.braid.toLinearMap n) ∧
      nicholsDim (baseChangeBraid K B.braid.toLinearMap) n =
        nicholsDim B.braid.toLinearMap n) ∧
    (∀ {k W V : Type u} [Field k] [AddCommGroup W] [Module k W] [AddCommGroup V] [Module k V]
      (BW : BraidedSpace k W) (BV : BraidedSpace k V) (ι : W →ₗ[k] V),
      Function.Injective ι →
      IsBraidedMap BW.braid.toLinearMap BV.braid.toLinearMap ι →
      ∀ n : ℕ,
        (∃ f : NicholsDeg BW.braid.toLinearMap n →ₗ[k] NicholsDeg BV.braid.toLinearMap n,
          Function.Injective f) ∧
        (Module.Finite k V →
          nicholsDim BW.braid.toLinearMap n ≤ nicholsDim BV.braid.toLinearMap n)) ∧
    (∀ {k X : Type u} [Field k] (R : Rack X) (S : Set X) (hS : R.IsSubrack S) (n : ℕ),
      (∃ f : NicholsDeg (rackBraidMap k (R.restrict S hS)) n →ₗ[k]
          NicholsDeg (rackBraidMap k R) n, Function.Injective f) ∧
      (∀ [Fintype X] [Fintype S],
        nicholsDim (rackBraidMap k (R.restrict S hS)) n ≤
          nicholsDim (rackBraidMap k R) n)) :=
  proof_lem_2_2_functoriality

/-- **Lemma 2.3 (Exact right skew derivations and the `K!`-quandle-exponentiation identity).**
(1) Product rule `∂_y(x) = δ_{y,x}` and `∂_y(u · v) = u · ∂_y(v) + ∂_y(u) · φ_y(v)`.
(2) Quantum symmetrizer descent `S_{n+1}(z) = ∑_y S_n(∂_y z) ⊗ y` and kernel criterion.
(3) For `c ▷ c = c` and any word `w` with `K = #_c(w)`, `∂_c^M(w) = 0` for `M > K` and
`∂_c^K(w) = K! · quandleStrip(c, w)`. -/
theorem lem_2_3_skew_deriv {k X : Type u} [Field k] (R : Rack X) :
    (∀ (x y : X) [DecidableEq X],
      skewDeriv k R y 0 ((1 : k) ⊗ₜ[k] Finsupp.single x (1 : k)) =
        (if y = x then (1 : k) else (0 : k))) ∧
    (∀ (y : X) (m n : ℕ) (u : TensorPow k (X →₀ k) (m + 1)) (v : TensorPow k (X →₀ k) (n + 1)),
      skewDeriv k R y (m + 1 + n)
          (tensorPowMul k (X →₀ k) (m + 1) (n + 1) u v) =
        tensorPowMul k (X →₀ k) (m + 1) n u (skewDeriv k R y n v) +
        tensorPowCast (Nat.add_right_comm m n 1)
          (tensorPowMul k (X →₀ k) m (n + 1) (skewDeriv k R y m u)
            (rackPhiTensor k R y (n + 1) v))) ∧
    (∀ [Fintype X] (n : ℕ) (z : TensorPow k (X →₀ k) (n + 1)),
      quantumSym (rackBraidMap k R) (n + 1) z =
        ∑ y : X,
          quantumSym (rackBraidMap k R) n (skewDeriv k R y n z) ⊗ₜ[k]
            Finsupp.single y (1 : k)) ∧
    (∀ [Fintype X] (n : ℕ) (z : TensorPow k (X →₀ k) (n + 1)),
      quantumSym (rackBraidMap k R) (n + 1) z = 0 ↔
        ∀ y : X, quantumSym (rackBraidMap k R) n (skewDeriv k R y n z) = 0) ∧
    (∀ [DecidableEq X] (c : X), R.act c c = c →
      ∀ (w : List X),
        (∀ (M m : ℕ), w.count c < M → ∀ (hm : w.length = m + M),
          skewDerivIter k R c M m (tensorPowCast hm (listTensor k w)) = 0) ∧
        (∃ hK : w.length = (quandleStrip R c w).length + w.count c,
          skewDerivIter k R c (w.count c) (quandleStrip R c w).length
            (tensorPowCast hK (listTensor k w)) =
            ((w.count c).factorial : k) • listTensor k (quandleStrip R c w))) :=
  proof_lem_2_3_skew_deriv R

/-- **Theorem 3.1 (Elementary lower bound for 2D diagonal type).**
For diagonal braiding matrix `[[1, ζ], [1, μ]]` with `ζ ∈ kˣ \ {1}` and `μ ∈ kˣ` over a field `k`
of characteristic `0`, `dim 𝔅^n(W, c_W) ≥ q(n)` for all `n ≥ 0` and `GKdim 𝔅(W, c_W) = ∞`. -/
theorem thm_3_1_diag_2d {k : Type u} [Field k] [CharZero k] (ζ μ : k)
    (hζ0 : ζ ≠ 0) (hζ1 : ζ ≠ 1) (hμ : μ ≠ 0) :
    (∀ n : ℕ, distinctPartitions n ≤ nicholsDim (diag2DBraidMap k ζ μ) n) ∧
    gkDim (nicholsDim (diag2DBraidMap k ζ μ)) = ⊤ :=
  proof_thm_3_1_diag_2d ζ μ hζ0 hζ1 hμ

/-- **Corollary 3.2 (Every finite non-quandle rack has `GKdim 𝔅(X, 1) = ∞`).**
If a finite rack `X` satisfies `∃ x, x ▷ x ≠ x`, then `dim 𝔅^n(X, 1) ≥ q(n)` for all `n ≥ 0`
and `GKdim 𝔅(X, 1) = ∞`. -/
theorem cor_3_2_nonquandle {k X : Type u} [Field k] [CharZero k] [Fintype X]
    (R : Rack X) (h : ∃ x : X, R.act x x ≠ x) :
    (∀ n : ℕ, distinctPartitions n ≤ nicholsDim (rackBraidMap k R) n) ∧
    gkDim (nicholsDim (rackBraidMap k R)) = ⊤ :=
  proof_cor_3_2_nonquandle R h

/-- **Lemma 4.1 (Existence of a non-2-Engel triple).**
In every finite indecomposable quandle `Y` with `|Y| > 1` (not assumed faithful), there exist
`a, b ∈ Y` such that `c := a ▷ b ≠ b` and `b ▷ c ≠ c` (equivalently `c ▷ (a ▷ c) ≠ a ▷ c`). -/
theorem lem_4_1_non_2_engel {Y : Type*} [Fintype Y] (R : Rack Y)
    (hq : R.IsQuandle) (hind : R.IsIndecomposable) (hcard : 1 < Fintype.card Y) :
    (∀ a b : Y,
      R.act b (R.act a b) = R.act a b ↔
        R.act (R.act a b) (R.act a (R.act a b)) = R.act a (R.act a b)) ∧
    ∃ a b : Y, R.act a b ≠ b ∧ R.act b (R.act a b) ≠ R.act a b :=
  proof_lem_4_1_non_2_engel R hq hind hcard

/-- **Theorem 4.2 (Universal super-polynomial filtration recursion for finite quandles).**
For any finite quandle `Y` with a non-2-Engel triple `(a, b, c = a ▷ b)`, `g(n) = dim V_n`
satisfies `g(0) = 1`, `g(1) ≥ 1`, `g(n) ≥ ∑_{m ≤ ⌊(n-2)/2⌋} g(m)` for `n ≥ 2`, the explicit
inductive bound `g(n) ≥ (n - A_D)_+^D / (D! 2^{D(D+1)/2})`, the logarithmic asymptotic chain
`log dim 𝔅^n(Y, 1) ≥ log g(n) ≥ (1/(2 log 2) - o(1))(log n)^2`, and `GKdim 𝔅(Y, 1) = ∞`. -/
theorem thm_4_2_quandle_recursion {k Y : Type u} [Field k] [CharZero k] [Fintype Y]
    (R : Rack Y) (hq : R.IsQuandle) (a b : Y)
    (hcb : R.act a b ≠ b)
    (heng : R.act (R.act a b) (R.act a (R.act a b)) ≠ R.act a (R.act a b)) :
    let c := R.act a b
    let g := wordSubspaceDim k R c
    (g 0 = 1 ∧ 1 ≤ g 1) ∧
    (∀ n : ℕ, 2 ≤ n → ∑ m ∈ Finset.range ((n - 2) / 2 + 1), g m ≤ g n) ∧
    (∀ D n : ℕ,
      (max ((n : ℝ) - (quandleShift D : ℝ)) 0) ^ D /
          ((D.factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2)) ≤ (g n : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in Filter.atTop,
        (1 / (2 * Real.log 2) - ε) * (Real.log (n : ℝ)) ^ 2 ≤
          Real.log (g n : ℝ) ∧
        Real.log (g n : ℝ) ≤
          Real.log (nicholsDim (rackBraidMap k R) n : ℝ)) ∧
    gkDim (nicholsDim (rackBraidMap k R)) = ⊤ :=
  proof_thm_4_2_quandle_recursion R hq a b hcb heng

/-- **Corollary 6.2 (Extension to infinite racks).**
For any (possibly infinite) rack `X` containing a finite non-trivial subrack `X_0 ⊆ X`,
`𝔅(X_0, 1)` embeds degreewise injectively into `𝔅(X, 1)` and has `GKdim 𝔅(X_0, 1) = ∞`. -/
theorem cor_6_2_infinite_racks {k X : Type u} [Field k] [CharZero k]
    (R : Rack X) (S : Set X) (hS : R.IsSubrack S) (hfin : S.Finite)
    (hnt : ¬ (R.restrict S hS).IsTrivial) :
    (∀ n : ℕ,
      ∃ f : NicholsDeg (rackBraidMap k (R.restrict S hS)) n →ₗ[k]
        NicholsDeg (rackBraidMap k R) n, Function.Injective f) ∧
    gkDim (nicholsDim (rackBraidMap k (R.restrict S hS))) = ⊤ :=
  proof_cor_6_2_infinite_racks R S hS hfin hnt

/-- **Proposition 6.3 (Explicit degree-4 relations in `𝔅(𝔻_3, 1)`).**
The two `𝔖_3`-anti-invariant vectors `R_1 = E_{abba} - E_{abac} - E_{abcb}` and
`R_2 = -E_{aabb} - 2 E_{abba} + 4 E_{abcb}` are linearly independent elements of `ker(S_4)`
in `T^4(k 𝔻_3)`, proving `dim 𝔅^4(𝔻_3, 1) < dim T^4(k 𝔻_3)` (so `𝔅(𝔻_3, 1)` is non-free). -/
theorem prop_6_3_deg4_relations (k : Type) [Field k] [CharZero k] :
    quantumSym (rackBraidMap k dihedralQuandle3) 4 (d3Rel1 k) = 0 ∧
    quantumSym (rackBraidMap k dihedralQuandle3) 4 (d3Rel2 k) = 0 ∧
    LinearIndependent k ![d3Rel1 k, d3Rel2 k] ∧
    nicholsDim (rackBraidMap k dihedralQuandle3) 4 <
      Module.finrank k (TensorPow k (ZMod 3 →₀ k) 4) :=
  proof_prop_6_3_deg4_relations k

end Nichols072
