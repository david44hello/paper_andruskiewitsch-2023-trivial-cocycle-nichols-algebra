/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.RingQuot
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.TensorAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Andruskiewitsch's (2023) Trivial-Cocycle Nichols Algebra Problem — Palomar Registry Challenge

Standalone Mathlib-only formalization of the headline research theorems of
*Andruskiewitsch's (2023) trivial-cocycle Nichols algebra problem has a negative answer*
(Dave Goel, `v3`):

1. `Nichols072Registry.thm_1_1_dichotomy` (**Theorem 1.1**): Complete 3-way dichotomy for
   every finite nonempty rack `(X, ▷)` at constant cocycle `1` over any field `k` of
   characteristic `0`: `GKdim 𝔅(X, 1) < ∞ ↔ 𝔅(X, 1) ≅ k[x : x ∈ X]` (full `k`-algebra
   isomorphism, degreewise linear equivalences, exact binomial dimensions, and `GKdim = |X|`)
   `↔ X` is trivial.
2. `Nichols072Registry.cor_1_2_question_25` (**Corollary 1.2, per-rack form**): Complete negative
   resolution of Andruskiewitsch's Question 25 (`GKdim 𝔅(X, 1) = ∞` for every finite
   indecomposable rack `1 < |X| < ∞`), with explicit quantitative lower bounds `dim 𝔅^n ≥ q(n)`
   (non-quandles) and `log dim 𝔅^n ≥ (1/(2 log 2) - o(1)) (log n)^2` (quandles).
3. `Nichols072Registry.cor_1_2_uniform` (**Corollary 1.2(2), rack-independent uniform form**):
   For every `ε > 0`, a single threshold `N` independent of `k`, `|X|`, and the orders of `φ_x`
   such that `log dim 𝔅^n(X, 1) ≥ (1/(2 log 2) - ε) (log n)^2` for all finite indecomposable
   quandles `|X| > 1` and all `n ≥ N`.
4. `Nichols072Registry.thm_4_2_quandle_recursion` (**Theorem 4.2**): Universal
   super-polynomial filtration recursion `g(n) ≥ ∑_{m ≤ ⌊(n-2)/2⌋} g(m)`, inductive
   polynomial bounds `(n - A_D)_+^D / (D! 2^{D(D+1)/2})`, `(log n)^2` growth, and
   `GKdim = ∞` for every finite quandle containing a non-2-Engel triple `(a, b, c = a ▷ b)`.

All supporting theorems (Baer's Theorem proved from scratch in `Nichols072.Proofs.BaerSuzuki`,
Lemma 2.2, Lemma 2.3, Theorem 3.1, Corollary 3.2, Lemma 4.1, Corollary 6.2, and Proposition 6.3)
are proved unconditionally in the companion library `lean/Nichols072/` with zero external bridges.
-/

@[expose] public section

open scoped TensorProduct

namespace Nichols072Registry

universe u

/-- A rack is a set `X` with a left self-distributive operation whose left multiplications are bijective. -/
structure Rack (X : Type*) where
  act : X → X → X
  left_bijective : ∀ x : X, Function.Bijective (act x)
  self_distrib : ∀ x y z : X, act x (act y z) = act (act x y) (act x z)

noncomputable def Rack.phi {X : Type*} (R : Rack X) (x : X) : Equiv.Perm X :=
  Equiv.ofBijective (R.act x) (R.left_bijective x)
noncomputable def Rack.Inn {X : Type*} (R : Rack X) : Subgroup (Equiv.Perm X) :=
  Subgroup.closure (Set.range R.phi)
def Rack.IsTrivial {X : Type*} (R : Rack X) : Prop := ∀ x y : X, R.act x y = y
def Rack.IsQuandle {X : Type*} (R : Rack X) : Prop := ∀ x : X, R.act x x = x
def Rack.IsIndecomposable {X : Type*} (R : Rack X) : Prop :=
  Nonempty X ∧ ∀ x y : X, ∃ g ∈ R.Inn, g x = y

section Braided
variable (k V : Type u) [Field k] [AddCommGroup V] [Module k V]

@[reducible] noncomputable def tensorPowPkg :
    ℕ → Σ' (T : Type u) (h : AddCommGroup T), @Module k T _ h.toAddCommMonoid
  | 0 => ⟨k, inferInstance, inferInstance⟩
  | n + 1 =>
      let prev := tensorPowPkg n
      letI := prev.2.1; letI := prev.2.2
      ⟨prev.1 ⊗[k] V, inferInstance, inferInstance⟩

abbrev TensorPow (n : ℕ) : Type u := (tensorPowPkg k V n).1
@[reducible] noncomputable instance tensorPowAddCommGroup (n : ℕ) : AddCommGroup (TensorPow k V n) :=
  (tensorPowPkg k V n).2.1
@[reducible] noncomputable instance tensorPowModule (n : ℕ) : Module k (TensorPow k V n) :=
  (tensorPowPkg k V n).2.2

variable {k V}

noncomputable def lastBraid (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (n : ℕ) :
    TensorPow k V (n + 2) →ₗ[k] TensorPow k V (n + 2) :=
  (TensorProduct.assoc k (TensorPow k V n) V V).symm.toLinearMap.comp
    ((LinearMap.lTensor (TensorPow k V n) c).comp
      (TensorProduct.assoc k (TensorPow k V n) V V).toLinearMap)

noncomputable def rightMove (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    (n : ℕ) → TensorPow k V n →ₗ[k] TensorPow k V n
  | 0 => LinearMap.id
  | 1 => LinearMap.id
  | n + 2 => LinearMap.id + (lastBraid c n).comp (LinearMap.rTensor V (rightMove c (n + 1)))

noncomputable def quantumSym (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    (n : ℕ) → TensorPow k V n →ₗ[k] TensorPow k V n
  | 0 => LinearMap.id
  | n + 1 => (LinearMap.rTensor V (quantumSym c n)).comp (rightMove c (n + 1))

abbrev NicholsDeg (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (n : ℕ) :=
  TensorPow k V n ⧸ LinearMap.ker (quantumSym c n)
noncomputable def nicholsProj (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (n : ℕ) :
    TensorPow k V n →ₗ[k] NicholsDeg c n :=
  Submodule.mkQ (LinearMap.ker (quantumSym c n))
noncomputable def nicholsDim (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (n : ℕ) : ℕ :=
  Module.finrank k (NicholsDeg c n)

noncomputable def tensorPowToAlg (k V : Type u) [Field k] [AddCommGroup V] [Module k V] :
    (n : ℕ) → TensorPow k V n →ₗ[k] TensorAlgebra k V
  | 0 => Algebra.linearMap k (TensorAlgebra k V)
  | n + 1 => TensorProduct.lift
      (((LinearMap.mul k (TensorAlgebra k V)).comp (tensorPowToAlg k V n)).flip.comp
        (TensorAlgebra.ι k)).flip

def nicholsRel (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (a b : TensorAlgebra k V) : Prop :=
  ∃ n : ℕ, ∃ z : TensorPow k V n, quantumSym c n z = 0 ∧ a = tensorPowToAlg k V n z ∧ b = 0
abbrev NicholsAlg (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) := RingQuot (nicholsRel c)
end Braided

noncomputable def gkDim (d : ℕ → ℕ) : EReal :=
  Filter.limsup
    (fun N : ℕ => ((Real.log (∑ n ∈ Finset.range (N + 1), (d n : ℝ)) / Real.log (N : ℝ)) : EReal))
    Filter.atTop

noncomputable def rackBraidMap (k : Type u) [Field k] {X : Type u} (R : Rack X) :
    (X →₀ k) ⊗[k] (X →₀ k) →ₗ[k] (X →₀ k) ⊗[k] (X →₀ k) :=
  TensorProduct.lift (Finsupp.lsum k fun x =>
    LinearMap.toSpanSingleton k ((X →₀ k) →ₗ[k] (X →₀ k) ⊗[k] (X →₀ k))
      (Finsupp.lsum k fun y => LinearMap.toSpanSingleton k ((X →₀ k) ⊗[k] (X →₀ k))
        (Finsupp.single (R.act x y) (1 : k) ⊗ₜ[k] Finsupp.single x (1 : k))))

noncomputable def wordTensor (k : Type u) [Field k] {X : Type u} :
    {n : ℕ} → (Fin n → X) → TensorPow k (X →₀ k) n
  | 0, _ => (1 : k)
  | n + 1, w => wordTensor k (Fin.init w) ⊗ₜ[k] Finsupp.single (w (Fin.last n)) (1 : k)

def distinctPartitions (n : ℕ) : ℕ := (Nat.Partition.distincts n).card
def quandleShift (D : ℕ) : ℕ := 4 * (2 ^ D - 1)

noncomputable def wordSubspaceDim (k : Type u) [Field k] {X : Type u} (R : Rack X) (c : X) (n : ℕ) :
    ℕ :=
  Module.finrank k (Submodule.span k
    {v : NicholsDeg (rackBraidMap k R) n |
      ∃ w : Fin n → X, (∀ i, w i ≠ c) ∧ v = nicholsProj (rackBraidMap k R) n (wordTensor k w)})

/-- **Theorem 1.1 (Complete dichotomy for finite racks with constant cocycle `1`).**
Over any field `k` of characteristic `0` and every finite nonempty rack `(X, ▷)`:
`(1) GKdim 𝔅(X, 1) < ∞ ↔ (2) 𝔅(X, 1) ≅ k[x : x ∈ X]` (as `k`-algebras, with degreewise linear
equivalences, `dim 𝔅^n = C(n + |X| - 1, |X| - 1)`, and `GKdim = |X|`) `↔ (3) X` is trivial. -/
theorem thm_1_1_dichotomy {k X : Type u} [Field k] [CharZero k] [Fintype X] [Nonempty X]
    (R : Rack X) :
    (gkDim (nicholsDim (rackBraidMap k R)) < ⊤ ↔
      (Nonempty (NicholsAlg (rackBraidMap k R) ≃ₐ[k] MvPolynomial X k) ∧
        (∀ n : ℕ,
          Nonempty (NicholsDeg (rackBraidMap k R) n ≃ₗ[k] MvPolynomial.homogeneousSubmodule X k n) ∧
          nicholsDim (rackBraidMap k R) n = (n + Fintype.card X - 1).choose (Fintype.card X - 1)) ∧
        gkDim (nicholsDim (rackBraidMap k R)) = (Fintype.card X : EReal))) ∧
    ((Nonempty (NicholsAlg (rackBraidMap k R) ≃ₐ[k] MvPolynomial X k) ∧
        (∀ n : ℕ,
          Nonempty (NicholsDeg (rackBraidMap k R) n ≃ₗ[k] MvPolynomial.homogeneousSubmodule X k n) ∧
          nicholsDim (rackBraidMap k R) n = (n + Fintype.card X - 1).choose (Fintype.card X - 1)) ∧
        gkDim (nicholsDim (rackBraidMap k R)) = (Fintype.card X : EReal)) ↔ R.IsTrivial) :=
  sorry

/-- **Corollary 1.2 (Negative resolution of Andruskiewitsch's Question 25, per-rack form).**
For every finite indecomposable rack `X` with `1 < |X| < ∞` over a field `k` of characteristic `0`,
`GKdim 𝔅(X, 1) = ∞`; quantitatively, `dim 𝔅^n(X, 1) ≥ q(n)` if `X` is not a quandle, and
`log dim 𝔅^n(X, 1) ≥ (1/(2 log 2) - o(1)) (log n)^2` as `n → ∞` if `X` is a quandle. -/
theorem cor_1_2_question_25 {k X : Type u} [Field k] [CharZero k] [Fintype X]
    (R : Rack X) (hind : R.IsIndecomposable) (hcard : 1 < Fintype.card X) :
    gkDim (nicholsDim (rackBraidMap k R)) = ⊤ ∧
    (¬ R.IsQuandle → ∀ n : ℕ, distinctPartitions n ≤ nicholsDim (rackBraidMap k R) n) ∧
    (R.IsQuandle → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (1 / (2 * Real.log 2) - ε) * (Real.log (n : ℝ)) ^ 2 ≤
        Real.log (nicholsDim (rackBraidMap k R) n : ℝ)) :=
  sorry

/-- **Corollary 1.2(2) (Rack-independent uniform lower bound for finite indecomposable quandles).**
For every `ε > 0`, there exists a single `N : ℕ` (independent of `k`, `|X|`, and the orders of `φ_x`)
such that `log dim 𝔅^n(X, 1) ≥ (1/(2 log 2) - ε) (log n)^2` for all `n ≥ N`, every field `k` of
characteristic `0`, and every finite indecomposable quandle `X` with `|X| > 1`. -/
theorem cor_1_2_uniform :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ {k X : Type u} [Field k] [CharZero k] [Fintype X] (R : Rack X),
      R.IsQuandle → R.IsIndecomposable → 1 < Fintype.card X → ∀ n : ℕ, N ≤ n →
        (1 / (2 * Real.log 2) - ε) * (Real.log (n : ℝ)) ^ 2 ≤
          Real.log (nicholsDim (rackBraidMap k R) n : ℝ) :=
  sorry

/-- **Theorem 4.2 (Universal super-polynomial filtration recursion for finite quandles).**
For any finite quandle `Y` containing a non-2-Engel triple `(a, b, c = a ▷ b)` over a field `k`
of characteristic `0`, `g(n) = dim V_n` satisfies `g(0) = 1`, `g(1) ≥ 1`,
`g(n) ≥ ∑_{m ≤ ⌊(n-2)/2⌋} g(m)` for all `n ≥ 2`, the inductive bound
`g(n) ≥ (n - A_D)_+^D / (D! 2^{D(D+1)/2})`, the logarithmic asymptotic chain
`log dim 𝔅^n(Y, 1) ≥ log g(n) ≥ (1/(2 log 2) - o(1))(log n)^2`, and `GKdim 𝔅(Y, 1) = ∞`. -/
theorem thm_4_2_quandle_recursion {k Y : Type u} [Field k] [CharZero k] [Fintype Y]
    (R : Rack Y) (hq : R.IsQuandle) (a b : Y) (hcb : R.act a b ≠ b)
    (heng : R.act (R.act a b) (R.act a (R.act a b)) ≠ R.act a (R.act a b)) :
    let g := wordSubspaceDim k R (R.act a b)
    (g 0 = 1 ∧ 1 ≤ g 1) ∧
    (∀ n : ℕ, 2 ≤ n → ∑ m ∈ Finset.range ((n - 2) / 2 + 1), g m ≤ g n) ∧
    (∀ D n : ℕ, (max ((n : ℝ) - (quandleShift D : ℝ)) 0) ^ D /
      ((D.factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2)) ≤ (g n : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (1 / (2 * Real.log 2) - ε) * (Real.log (n : ℝ)) ^ 2 ≤ Real.log (g n : ℝ) ∧
      Real.log (g n : ℝ) ≤ Real.log (nicholsDim (rackBraidMap k R) n : ℝ)) ∧
    gkDim (nicholsDim (rackBraidMap k R)) = ⊤ :=
  sorry

end Nichols072Registry
