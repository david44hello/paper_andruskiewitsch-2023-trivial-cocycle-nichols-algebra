/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Nichols072.Defs.PartitionsAndWords

@[expose] public section

open scoped TensorProduct

namespace Nichols072

universe u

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
  sorry

theorem cor_1_2_question_25 {k X : Type u} [Field k] [CharZero k] [Fintype X]
    (R : Rack X) (hind : R.IsIndecomposable) (hcard : 1 < Fintype.card X) :
    gkDim (nicholsDim (rackBraidMap k R)) = ⊤ ∧
    (¬ R.IsQuandle → ∀ n : ℕ, distinctPartitions n ≤ nicholsDim (rackBraidMap k R) n) ∧
    (R.IsQuandle →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in Filter.atTop,
          (1 / (2 * Real.log 2) - ε) * (Real.log (n : ℝ)) ^ 2 ≤
            Real.log (nicholsDim (rackBraidMap k R) n : ℝ)) :=
  sorry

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
  sorry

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
  sorry

theorem thm_3_1_diag_2d {k : Type u} [Field k] [CharZero k] (ζ μ : k)
    (hζ0 : ζ ≠ 0) (hζ1 : ζ ≠ 1) (hμ : μ ≠ 0) :
    (∀ n : ℕ, distinctPartitions n ≤ nicholsDim (diag2DBraidMap k ζ μ) n) ∧
    gkDim (nicholsDim (diag2DBraidMap k ζ μ)) = ⊤ :=
  sorry

theorem cor_3_2_nonquandle {k X : Type u} [Field k] [CharZero k] [Fintype X]
    (R : Rack X) (h : ∃ x : X, R.act x x ≠ x) :
    (∀ n : ℕ, distinctPartitions n ≤ nicholsDim (rackBraidMap k R) n) ∧
    gkDim (nicholsDim (rackBraidMap k R)) = ⊤ :=
  sorry

theorem lem_4_1_non_2_engel {Y : Type*} [Fintype Y] (R : Rack Y)
    (hq : R.IsQuandle) (hind : R.IsIndecomposable) (hcard : 1 < Fintype.card Y) :
    (∀ a b : Y,
      R.act b (R.act a b) = R.act a b ↔
        R.act (R.act a b) (R.act a (R.act a b)) = R.act a (R.act a b)) ∧
    ∃ a b : Y, R.act a b ≠ b ∧ R.act b (R.act a b) ≠ R.act a b :=
  sorry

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
          Real.log (nicholsDim (rackBraidMap k R) n : ℝ)) ∧
    gkDim (nicholsDim (rackBraidMap k R)) = ⊤ :=
  sorry

theorem cor_6_2_infinite_racks {k X : Type u} [Field k] [CharZero k]
    (R : Rack X) (S : Set X) (hS : R.IsSubrack S) (hfin : S.Finite)
    (hnt : ¬ (R.restrict S hS).IsTrivial) :
    (∀ n : ℕ,
      ∃ f : NicholsDeg (rackBraidMap k (R.restrict S hS)) n →ₗ[k]
        NicholsDeg (rackBraidMap k R) n, Function.Injective f) ∧
    gkDim (nicholsDim (rackBraidMap k (R.restrict S hS))) = ⊤ :=
  sorry

theorem prop_6_3_deg4_relations (k : Type) [Field k] [CharZero k] :
    quantumSym (rackBraidMap k dihedralQuandle3) 4 (d3Rel1 k) = 0 ∧
    quantumSym (rackBraidMap k dihedralQuandle3) 4 (d3Rel2 k) = 0 ∧
    LinearIndependent k ![d3Rel1 k, d3Rel2 k] ∧
    nicholsDim (rackBraidMap k dihedralQuandle3) 4 <
      Module.finrank k (TensorPow k (ZMod 3 →₀ k) 4) :=
  sorry

end Nichols072
