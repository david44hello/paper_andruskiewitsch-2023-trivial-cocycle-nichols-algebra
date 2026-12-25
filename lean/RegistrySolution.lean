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
public import Nichols072

/-!
# Andruskiewitsch's (2023) Trivial-Cocycle Nichols Algebra Problem — Palomar Registry Solution

Proved solution entry point (importing `Nichols072`) matching `RegistryChallenge.lean`
verbatim for the headline research theorems of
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

private def toLibRack {X : Type*} (R : Rack X) : Nichols072.Rack X :=
  ⟨R.act, R.left_bijective, R.self_distrib⟩

private noncomputable def tpEquiv (k V : Type u) [Field k] [AddCommGroup V] [Module k V] :
    (n : ℕ) → TensorPow k V n ≃ₗ[k] Nichols072.TensorPow k V n
  | 0 => LinearEquiv.refl k k
  | n + 1 => TensorProduct.congr (tpEquiv k V n) (LinearEquiv.refl k V)

private theorem tpEquiv_lastBraid_lin {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (n : ℕ) :
    (tpEquiv k V (n + 2)).toLinearMap.comp (lastBraid c n) =
      (Nichols072.lastBraid c n).comp (tpEquiv k V (n + 2)).toLinearMap := by
  apply TensorProduct.ext'
  intro u v
  refine TensorProduct.inductionOn u (fun t w => ?_) (fun u₁ u₂ h₁ h₂ => ?_)
  · change (tpEquiv k V (n + 2))
        ((TensorProduct.assoc k (TensorPow k V n) V V).symm (t ⊗ₜ[k] c (w ⊗ₜ[k] v))) =
      (TensorProduct.assoc k (Nichols072.TensorPow k V n) V V).symm
        ((tpEquiv k V n) t ⊗ₜ[k] c (w ⊗ₜ[k] v))
    refine TensorProduct.inductionOn (c (w ⊗ₜ[k] v)) (fun a b => rfl) (fun x y hx hy => ?_)
    rw [TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add, map_add, hx, hy]
  · simp only [TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢
    rw [h₁, h₂]

private theorem tpEquiv_rightMove_lin {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    ∀ (n : ℕ),
      (tpEquiv k V n).toLinearMap.comp (rightMove c n) =
        (Nichols072.rightMove c n).comp (tpEquiv k V n).toLinearMap
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      change (tpEquiv k V (n + 2)).toLinearMap.comp
          (LinearMap.id + (lastBraid c n).comp (LinearMap.rTensor V (rightMove c (n + 1)))) =
        (LinearMap.id + (Nichols072.lastBraid c n).comp
          (LinearMap.rTensor V (Nichols072.rightMove c (n + 1)))).comp
          (tpEquiv k V (n + 2)).toLinearMap
      rw [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_id, LinearMap.id_comp]
      congr 1
      rw [← LinearMap.comp_assoc, tpEquiv_lastBraid_lin c n, LinearMap.comp_assoc, LinearMap.comp_assoc]
      congr 1
      apply TensorProduct.ext'
      intro u v
      change (tpEquiv k V (n + 1)) (rightMove c (n + 1) u) ⊗ₜ[k] v =
        Nichols072.rightMove c (n + 1) ((tpEquiv k V (n + 1)) u) ⊗ₜ[k] v
      have ih := LinearMap.congr_fun (tpEquiv_rightMove_lin c (n + 1)) u
      exact congrArg (· ⊗ₜ[k] v) ih

private theorem tpEquiv_quantumSym_lin {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    ∀ (n : ℕ),
      (tpEquiv k V n).toLinearMap.comp (quantumSym c n) =
        (Nichols072.quantumSym c n).comp (tpEquiv k V n).toLinearMap
  | 0 => rfl
  | n + 1 => by
      change (tpEquiv k V (n + 1)).toLinearMap.comp
          ((LinearMap.rTensor V (quantumSym c n)).comp (rightMove c (n + 1))) =
        ((LinearMap.rTensor V (Nichols072.quantumSym c n)).comp
          (Nichols072.rightMove c (n + 1))).comp (tpEquiv k V (n + 1)).toLinearMap
      have h1 : (tpEquiv k V (n + 1)).toLinearMap.comp (LinearMap.rTensor V (quantumSym c n)) =
          (LinearMap.rTensor V (Nichols072.quantumSym c n)).comp (tpEquiv k V (n + 1)).toLinearMap := by
        apply TensorProduct.ext'
        intro u v
        exact congrArg (· ⊗ₜ[k] v) (LinearMap.congr_fun (tpEquiv_quantumSym_lin c n) u)
      calc
        (tpEquiv k V (n + 1)).toLinearMap.comp ((LinearMap.rTensor V (quantumSym c n)).comp (rightMove c (n + 1)))
            = ((tpEquiv k V (n + 1)).toLinearMap.comp (LinearMap.rTensor V (quantumSym c n))).comp (rightMove c (n + 1)) := by
              rw [LinearMap.comp_assoc]
        _ = ((LinearMap.rTensor V (Nichols072.quantumSym c n)).comp (tpEquiv k V (n + 1)).toLinearMap).comp (rightMove c (n + 1)) := by
              rw [h1]
        _ = (LinearMap.rTensor V (Nichols072.quantumSym c n)).comp ((tpEquiv k V (n + 1)).toLinearMap.comp (rightMove c (n + 1))) := by
              rw [LinearMap.comp_assoc]
        _ = (LinearMap.rTensor V (Nichols072.quantumSym c n)).comp ((Nichols072.rightMove c (n + 1)).comp (tpEquiv k V (n + 1)).toLinearMap) := by
              rw [tpEquiv_rightMove_lin c (n + 1)]
        _ = ((LinearMap.rTensor V (Nichols072.quantumSym c n)).comp (Nichols072.rightMove c (n + 1))).comp (tpEquiv k V (n + 1)).toLinearMap := by
              rw [LinearMap.comp_assoc]

private theorem tpEquiv_toAlg_lin {k V : Type u} [Field k] [AddCommGroup V] [Module k V] :
    ∀ (n : ℕ),
      tensorPowToAlg k V n = (Nichols072.tensorPowToAlg k V n).comp (tpEquiv k V n).toLinearMap
  | 0 => rfl
  | n + 1 => by
      apply TensorProduct.ext'
      intro u v
      change tensorPowToAlg k V n u * TensorAlgebra.ι k v =
        Nichols072.tensorPowToAlg k V n ((tpEquiv k V n) u) * TensorAlgebra.ι k v
      exact congrArg (· * TensorAlgebra.ι k v) (LinearMap.congr_fun (tpEquiv_toAlg_lin n) u)

private theorem tpEquiv_wordTensor {k X : Type u} [Field k] :
    ∀ {n : ℕ} (w : Fin n → X),
      tpEquiv k (X →₀ k) n (wordTensor k w) = Nichols072.wordTensor k w
  | 0, _ => rfl
  | n + 1, w => by
      change tpEquiv k (X →₀ k) n (wordTensor k (Fin.init w)) ⊗ₜ[k] Finsupp.single (w (Fin.last n)) 1 =
        Nichols072.wordTensor k (Fin.init w) ⊗ₜ[k] Finsupp.single (w (Fin.last n)) 1
      rw [tpEquiv_wordTensor (Fin.init w)]

private noncomputable def nicholsDegEquiv {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (n : ℕ) :
    NicholsDeg c n ≃ₗ[k] Nichols072.NicholsDeg c n :=
  Submodule.Quotient.equiv (LinearMap.ker (quantumSym c n)) (LinearMap.ker (Nichols072.quantumSym c n))
    (tpEquiv k V n) (by
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_ker]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have h := LinearMap.congr_fun (tpEquiv_quantumSym_lin c n) x
        change (tpEquiv k V n) (quantumSym c n x) = Nichols072.quantumSym c n ((tpEquiv k V n) x) at h
        change Nichols072.quantumSym c n ((tpEquiv k V n) x) = 0
        rw [← h, hx, map_zero]
      · intro hy
        refine ⟨(tpEquiv k V n).symm y, ?_, LinearEquiv.apply_symm_apply _ y⟩
        have h := LinearMap.congr_fun (tpEquiv_quantumSym_lin c n) ((tpEquiv k V n).symm y)
        change (tpEquiv k V n) (quantumSym c n ((tpEquiv k V n).symm y)) =
          Nichols072.quantumSym c n ((tpEquiv k V n) ((tpEquiv k V n).symm y)) at h
        apply (tpEquiv k V n).injective
        rw [h, LinearEquiv.apply_symm_apply, hy, map_zero])

private theorem nicholsDim_eq {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (n : ℕ) :
    nicholsDim c n = Nichols072.nicholsDim c n :=
  (nicholsDegEquiv c n).finrank_eq

private theorem nicholsRel_eq {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    nicholsRel c = Nichols072.nicholsRel c := by
  ext a b
  constructor
  · rintro ⟨n, z, hz, ha, hb⟩
    have hq := LinearMap.congr_fun (tpEquiv_quantumSym_lin c n) z
    have hta := LinearMap.congr_fun (tpEquiv_toAlg_lin (k := k) (V := V) n) z
    refine ⟨n, tpEquiv k V n z, ?_, ?_, hb⟩
    · change (tpEquiv k V n) (quantumSym c n z) = Nichols072.quantumSym c n ((tpEquiv k V n) z) at hq
      rw [← hq, hz, map_zero]
    · exact ha.trans hta
  · rintro ⟨n, z, hz, ha, hb⟩
    have hq := LinearMap.congr_fun (tpEquiv_quantumSym_lin c n) ((tpEquiv k V n).symm z)
    have hta := LinearMap.congr_fun (tpEquiv_toAlg_lin (k := k) (V := V) n) ((tpEquiv k V n).symm z)
    refine ⟨n, (tpEquiv k V n).symm z, ?_, ?_, hb⟩
    · change (tpEquiv k V n) (quantumSym c n ((tpEquiv k V n).symm z)) =
        Nichols072.quantumSym c n ((tpEquiv k V n) ((tpEquiv k V n).symm z)) at hq
      apply (tpEquiv k V n).injective
      rw [hq, LinearEquiv.apply_symm_apply, hz, map_zero]
    · exact ha.trans (by simpa using hta.symm)

private theorem wordSubspaceDim_eq {k X : Type u} [Field k] (R : Rack X) (c : X) (n : ℕ) :
    wordSubspaceDim k R c n = Nichols072.wordSubspaceDim k (toLibRack R) c n := by
  let e := nicholsDegEquiv (rackBraidMap k R) n
  let W : Submodule k (NicholsDeg (rackBraidMap k R) n) := Submodule.span k
    {v : NicholsDeg (rackBraidMap k R) n |
      ∃ w : Fin n → X, (∀ i, w i ≠ c) ∧ v = nicholsProj (rackBraidMap k R) n (wordTensor k w)}
  have hmap : Submodule.map e.toLinearMap W =
      Nichols072.wordSubspace k (toLibRack R) c n := by
    rw [Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨v, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨w, hw, ?_⟩
      change (Nichols072.nicholsProj (Nichols072.rackBraidMap k (toLibRack R)) n)
          (tpEquiv k (X →₀ k) n (wordTensor k w)) = _
      rw [tpEquiv_wordTensor]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨nicholsProj (rackBraidMap k R) n (wordTensor k w), ⟨w, hw, rfl⟩, ?_⟩
      change (Nichols072.nicholsProj (Nichols072.rackBraidMap k (toLibRack R)) n)
          (tpEquiv k (X →₀ k) n (wordTensor k w)) = _
      rw [tpEquiv_wordTensor]
  change Module.finrank k W = Module.finrank k (Nichols072.wordSubspace k (toLibRack R) c n)
  rw [← hmap]
  exact (e.submoduleMap W).finrank_eq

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
        gkDim (nicholsDim (rackBraidMap k R)) = (Fintype.card X : EReal)) ↔ R.IsTrivial) := by
  have hmain := Nichols072.thm_1_1_dichotomy (k := k) (toLibRack R)
  have hdim : nicholsDim (rackBraidMap k R) = Nichols072.nicholsDim (Nichols072.rackBraidMap k (toLibRack R)) :=
    funext fun n => nicholsDim_eq (rackBraidMap k R) n
  have hrel : nicholsRel (rackBraidMap k R) = Nichols072.nicholsRel (Nichols072.rackBraidMap k (toLibRack R)) :=
    nicholsRel_eq (rackBraidMap k R)
  have halg : Nonempty (NicholsAlg (rackBraidMap k R) ≃ₐ[k] MvPolynomial X k) ↔
      Nonempty (Nichols072.NicholsAlg (Nichols072.rackBraidMap k (toLibRack R)) ≃ₐ[k] MvPolynomial X k) := by
    unfold NicholsAlg Nichols072.NicholsAlg; rw [hrel]
  have hdeg : ∀ n, Nonempty (NicholsDeg (rackBraidMap k R) n ≃ₗ[k] MvPolynomial.homogeneousSubmodule X k n) ↔
      Nonempty (Nichols072.NicholsDeg (Nichols072.rackBraidMap k (toLibRack R)) n ≃ₗ[k]
        MvPolynomial.homogeneousSubmodule X k n) :=
    fun n => ⟨fun ⟨e⟩ => ⟨(nicholsDegEquiv _ n).symm.trans e⟩, fun ⟨e⟩ => ⟨(nicholsDegEquiv _ n).trans e⟩⟩
  have htriv : R.IsTrivial ↔ (toLibRack R).IsTrivial := Iff.rfl
  simpa only [halg, hdim, hdeg, htriv, gkDim, Nichols072.gkDim] using hmain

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
        Real.log (nicholsDim (rackBraidMap k R) n : ℝ)) := by
  have hmain := Nichols072.cor_1_2_question_25 (k := k) (toLibRack R) hind hcard
  have hdim : nicholsDim (rackBraidMap k R) = Nichols072.nicholsDim (Nichols072.rackBraidMap k (toLibRack R)) :=
    funext fun n => nicholsDim_eq (rackBraidMap k R) n
  have hq : R.IsQuandle ↔ (toLibRack R).IsQuandle := Iff.rfl
  simpa only [hdim, hq, distinctPartitions, Nichols072.distinctPartitions, gkDim, Nichols072.gkDim] using hmain

/-- **Corollary 1.2(2) (Rack-independent uniform lower bound for finite indecomposable quandles).**
For every `ε > 0`, there exists a single `N : ℕ` (independent of `k`, `|X|`, and the orders of `φ_x`)
such that `log dim 𝔅^n(X, 1) ≥ (1/(2 log 2) - ε) (log n)^2` for all `n ≥ N`, every field `k` of
characteristic `0`, and every finite indecomposable quandle `X` with `|X| > 1`. -/
theorem cor_1_2_uniform :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ {k X : Type u} [Field k] [CharZero k] [Fintype X] (R : Rack X),
      R.IsQuandle → R.IsIndecomposable → 1 < Fintype.card X → ∀ n : ℕ, N ≤ n →
        (1 / (2 * Real.log 2) - ε) * (Real.log (n : ℝ)) ^ 2 ≤
          Real.log (nicholsDim (rackBraidMap k R) n : ℝ) := by
  intro ε hε
  obtain ⟨N, hN⟩ := Nichols072.cor_1_2_uniform ε hε
  refine ⟨N, fun {k X} _ _ _ R hq hind hcard n hn => ?_⟩
  rw [nicholsDim_eq (rackBraidMap k R) n]
  exact hN (toLibRack R) hq hind hcard n hn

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
    gkDim (nicholsDim (rackBraidMap k R)) = ⊤ := by
  have hmain := Nichols072.thm_4_2_quandle_recursion (k := k) (toLibRack R) hq a b hcb heng
  have hact : (toLibRack R).act a b = R.act a b := rfl
  have hdim : nicholsDim (rackBraidMap k R) = Nichols072.nicholsDim (Nichols072.rackBraidMap k (toLibRack R)) :=
    funext fun n => nicholsDim_eq (rackBraidMap k R) n
  have hg : wordSubspaceDim k R (R.act a b) = Nichols072.wordSubspaceDim k (toLibRack R) (R.act a b) :=
    funext fun n => wordSubspaceDim_eq R (R.act a b) n
  simpa only [hact, hg, hdim, quandleShift, Nichols072.quandleShift, gkDim, Nichols072.gkDim] using hmain

end Nichols072Registry
