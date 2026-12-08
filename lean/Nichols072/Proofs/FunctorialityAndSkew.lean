/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.TensorProduct.Finite
public import Nichols072.Defs.PartitionsAndWords

@[expose] public section

open scoped TensorProduct

namespace Nichols072

universe u

section Helpers

/-! ### Helper lemmas for `TensorPow`, `tensorPowCast`, `tensorPowMul`, and `rackBraidMap` -/

lemma tensorPow_inductionOn {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    {n : ℕ} {motive : TensorPow k V (n + 1) → Prop} (z : TensorPow k V (n + 1))
    (tmul : ∀ (u : TensorPow k V n) (v : V), motive (u ⊗ₜ[k] v))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.inductionOn z tmul add

lemma tensorPowCast_rfl {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    {n : ℕ} (x : TensorPow k V n) :
    tensorPowCast (rfl : n = n) x = x := rfl

lemma tensorPowCast_trans {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    {m n p : ℕ} (h₁ : m = n) (h₂ : n = p) (x : TensorPow k V m) :
    tensorPowCast h₂ (tensorPowCast h₁ x) = tensorPowCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

lemma tensorPowCast_injective {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    {m n : ℕ} (h : m = n) : Function.Injective (tensorPowCast (k := k) (V := V) h) := by
  subst h; exact Function.injective_id

lemma tensorPowCast_succ_tmul {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    {m n : ℕ} (h : m = n) (x : TensorPow k V m) (v : V) :
    tensorPowCast (k := k) (V := V) (congrArg Nat.succ h) (x ⊗ₜ[k] v) =
      (tensorPowCast (k := k) (V := V) h x ⊗ₜ[k] v : TensorPow k V (n + 1)) := by
  subst h; rfl

lemma listTensor_congr {k X : Type u} [Field k] {w₁ w₂ : List X} (h : w₁ = w₂) :
    tensorPowCast (k := k) (V := X →₀ k) (congrArg List.length h) (listTensor k w₁) =
      listTensor k w₂ := by
  subst h; rfl

lemma tensorPowMul_zero {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    (m : ℕ) (u : TensorPow k V m) (r : k) :
    tensorPowMul k V m 0 u r = r • u := rfl

lemma tensorPowMul_succ_tmul {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    (m n : ℕ) (u : TensorPow k V m) (v : TensorPow k V n) (a : V) :
    tensorPowMul k V m (n + 1) u (v ⊗ₜ[k] a) = tensorPowMul k V m n u v ⊗ₜ[k] a := rfl

lemma rackBraidMap_tmul_single {k : Type u} [Field k] {X : Type u} (R : Rack X) (x y : X) :
    rackBraidMap k R (Finsupp.single x (1 : k) ⊗ₜ[k] Finsupp.single y (1 : k)) =
      Finsupp.single (R.act x y) (1 : k) ⊗ₜ[k] Finsupp.single x (1 : k) := by
  simp [rackBraidMap]

lemma rackBraidMap_single_tmul {k : Type u} [Field k] {X : Type u} (R : Rack X) (x : X)
    (a : X →₀ k) :
    rackBraidMap k R (Finsupp.single x (1 : k) ⊗ₜ[k] a) =
      rackPhiLin k R x a ⊗ₜ[k] Finsupp.single x (1 : k) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ =>
    rw [TensorProduct.tmul_add, map_add, h₁, h₂, map_add, TensorProduct.add_tmul]
  | single y r =>
    have h1 : Finsupp.single y r = r • Finsupp.single y (1 : k) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, TensorProduct.tmul_smul, map_smul, rackBraidMap_tmul_single, map_smul,
      TensorProduct.smul_tmul']
    congr 1
    simp [rackPhiLin, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma rackPhiLin_single {k : Type u} [Field k] {X : Type u} (R : Rack X) (y x : X) (r : k) :
    rackPhiLin k R y (Finsupp.single x r) = Finsupp.single (R.act y x) r := by
  simp [rackPhiLin, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma skewDeriv_zero_tmul {k : Type u} [Field k] {X : Type u} (R : Rack X) (y : X)
    (r : k) (a : X →₀ k) :
    skewDeriv k R y 0 (r ⊗ₜ[k] a) = r * a y := by
  unfold skewDeriv
  rw [TensorProduct.lift.tmul]
  simp [mul_comm]

lemma skewDeriv_succ_tmul {k : Type u} [Field k] {X : Type u} (R : Rack X) (y : X) (n : ℕ)
    (u : TensorPow k (X →₀ k) (n + 1)) (a : X →₀ k) :
    skewDeriv k R y (n + 1) (u ⊗ₜ[k] a) =
      a y • u + skewDeriv k R y n u ⊗ₜ[k] rackPhiLin k R y a := by
  conv_lhs => unfold skewDeriv
  simp only [LinearMap.add_apply]
  rw [TensorProduct.lift.tmul, TensorProduct.map_tmul]
  simp

lemma lastBraid_tmul_tmul {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (n : ℕ) (u : TensorPow k V n) (v₁ v₂ : V) :
    lastBraid c n ((u ⊗ₜ[k] v₁) ⊗ₜ[k] v₂) =
      (TensorProduct.assoc k (TensorPow k V n) V V).symm (u ⊗ₜ[k] c (v₁ ⊗ₜ[k] v₂)) := by
  unfold lastBraid
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]

lemma tensorPow_finite {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    [Module.Finite k V] : ∀ n : ℕ, Module.Finite k (TensorPow k V n)
  | 0 => inferInstanceAs (Module.Finite k k)
  | n + 1 =>
    have : Module.Finite k (TensorPow k V n) := tensorPow_finite (k := k) (V := V) n
    inferInstanceAs (Module.Finite k (TensorPow k V n ⊗[k] V))

/-! ### Part 1: Base change and functoriality (Lemma 2.2) -/

/-- Canonical `K`-linear equivalence `T^n_K(K ⊗_k V) ≃ₗ[K] K ⊗_k T^n_k(V)`. -/
noncomputable def baseChangeTensorEquiv (k K : Type u) [Field k] [Field K] [Algebra k K]
    (V : Type u) [AddCommGroup V] [Module k V] :
    (n : ℕ) → TensorPow K (K ⊗[k] V) n ≃ₗ[K] K ⊗[k] TensorPow k V n
  | 0 => (TensorProduct.AlgebraTensorModule.rid k K K).symm
  | n + 1 =>
    (TensorProduct.congr (baseChangeTensorEquiv k K V n)
      (LinearEquiv.refl K (K ⊗[k] V))).trans
      (TensorProduct.AlgebraTensorModule.distribBaseChange k K (TensorPow k V n) V).symm

lemma distribBaseChange_apply_tmul {k K : Type u} [Field k] [Field K] [Algebra k K]
    {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (r : K) (m : M) (n : N) :
    (TensorProduct.AlgebraTensorModule.distribBaseChange k K M N) (r ⊗ₜ[k] (m ⊗ₜ[k] n)) =
      (r ⊗ₜ[k] m) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] n) := by
  have h : (TensorProduct.AlgebraTensorModule.distribBaseChange k K M N).symm
      ((r ⊗ₜ[k] m) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] n)) = r ⊗ₜ[k] (m ⊗ₜ[k] n) := by
    simp [TensorProduct.AlgebraTensorModule.distribBaseChange]
  exact (LinearEquiv.eq_symm_apply _).mp h.symm

lemma baseChangeTensorEquiv_symm_succ {k K : Type u} [Field k] [Field K] [Algebra k K]
    {V : Type u} [AddCommGroup V] [Module k V] (n : ℕ) (r : K) (u : TensorPow k V n) (v : V) :
    (baseChangeTensorEquiv k K V (n + 1)).symm (r ⊗ₜ[k] (u ⊗ₜ[k] v)) =
      (baseChangeTensorEquiv k K V n).symm (r ⊗ₜ[k] u) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] v) := by
  conv_lhs => unfold baseChangeTensorEquiv
  simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_symm]
  rw [distribBaseChange_apply_tmul, TensorProduct.congr_symm, TensorProduct.congr_tmul]
  simp

lemma baseChangeBraid_one_tmul {k K : Type u} [Field k] [Field K] [Algebra k K]
    {V : Type u} [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (v₁ v₂ : V) :
    baseChangeBraid K c (((1 : K) ⊗ₜ[k] v₁) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] v₂)) =
      TensorProduct.AlgebraTensorModule.distribBaseChange k K V V
        ((1 : K) ⊗ₜ[k] c (v₁ ⊗ₜ[k] v₂)) := by
  simp [baseChangeBraid, TensorProduct.AlgebraTensorModule.distribBaseChange]

lemma baseChangeTensorEquiv_symm_lastBraid {k K : Type u} [Field k] [Field K] [Algebra k K]
    {V : Type u} [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (n : ℕ) :
    (lastBraid (baseChangeBraid K c) n).comp (baseChangeTensorEquiv k K V (n + 2)).symm.toLinearMap =
      (baseChangeTensorEquiv k K V (n + 2)).symm.toLinearMap.comp
        (LinearMap.baseChange K (lastBraid c n)) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    rw [hx, hy]
  | tmul r t =>
    induction t using tensorPow_inductionOn with
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add] at hx hy ⊢
      rw [hx, hy]
    | tmul uv v₂ =>
      induction uv using tensorPow_inductionOn with
      | add x y hx hy =>
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add] at hx hy ⊢
        rw [hx, hy]
      | tmul u v₁ =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [LinearMap.baseChange_tmul, baseChangeTensorEquiv_symm_succ,
          baseChangeTensorEquiv_symm_succ, lastBraid_tmul_tmul, lastBraid_tmul_tmul,
          baseChangeBraid_one_tmul]
        set z : V ⊗[k] V := c (v₁ ⊗ₜ[k] v₂)
        induction z using TensorProduct.inductionOn with
        | add x y hx hy =>
          simp only [TensorProduct.tmul_add, map_add] at hx hy ⊢
          rw [hx, hy]
        | tmul w₁ w₂ =>
          rw [distribBaseChange_apply_tmul, TensorProduct.assoc_symm_tmul,
            TensorProduct.assoc_symm_tmul, baseChangeTensorEquiv_symm_succ,
            baseChangeTensorEquiv_symm_succ]

lemma baseChangeTensorEquiv_symm_rTensor {k K : Type u} [Field k] [Field K] [Algebra k K]
    {V : Type u} [AddCommGroup V] [Module k V] (n : ℕ)
    (f : TensorPow k V n →ₗ[k] TensorPow k V n)
    (fK : TensorPow K (K ⊗[k] V) n →ₗ[K] TensorPow K (K ⊗[k] V) n)
    (hf : fK.comp (baseChangeTensorEquiv k K V n).symm.toLinearMap =
      (baseChangeTensorEquiv k K V n).symm.toLinearMap.comp (LinearMap.baseChange K f)) :
    (LinearMap.rTensor (K ⊗[k] V) fK).comp (baseChangeTensorEquiv k K V (n + 1)).symm.toLinearMap =
      (baseChangeTensorEquiv k K V (n + 1)).symm.toLinearMap.comp
        (LinearMap.baseChange K (LinearMap.rTensor V f)) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    rw [hx, hy]
  | tmul r t =>
    induction t using tensorPow_inductionOn with
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add] at hx hy ⊢
      rw [hx, hy]
    | tmul u v =>
      have hfu : fK ((baseChangeTensorEquiv k K V n).symm (r ⊗ₜ[k] u)) =
          (baseChangeTensorEquiv k K V n).symm (r ⊗ₜ[k] f u) := by
        have := LinearMap.congr_fun hf (r ⊗ₜ[k] u)
        simpa using this
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [LinearMap.baseChange_tmul, LinearMap.rTensor_tmul, baseChangeTensorEquiv_symm_succ,
        LinearMap.rTensor_tmul, hfu, baseChangeTensorEquiv_symm_succ]

lemma baseChangeTensorEquiv_symm_rightMove {k K : Type u} [Field k] [Field K] [Algebra k K]
    {V : Type u} [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    ∀ n : ℕ,
      (rightMove (baseChangeBraid K c) n).comp (baseChangeTensorEquiv k K V n).symm.toLinearMap =
        (baseChangeTensorEquiv k K V n).symm.toLinearMap.comp
          (LinearMap.baseChange K (rightMove c n))
  | 0 => by simp [rightMove]
  | 1 => by simp [rightMove]
  | n + 2 => by
    have ih := baseChangeTensorEquiv_symm_rightMove (K := K) c (n + 1)
    have hr := baseChangeTensorEquiv_symm_rTensor (K := K) (n + 1) (rightMove c (n + 1))
      (rightMove (baseChangeBraid K c) (n + 1)) ih
    have hl := baseChangeTensorEquiv_symm_lastBraid (K := K) c n
    simp only [rightMove, LinearMap.add_comp, LinearMap.id_comp, LinearMap.baseChange_add,
      LinearMap.baseChange_id, LinearMap.comp_add, LinearMap.comp_id]
    congr 1
    rw [LinearMap.comp_assoc, hr, ← LinearMap.comp_assoc, hl, LinearMap.comp_assoc,
      ← LinearMap.baseChange_comp]

lemma baseChangeTensorEquiv_symm_quantumSym {k K : Type u} [Field k] [Field K] [Algebra k K]
    {V : Type u} [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    ∀ n : ℕ,
      (quantumSym (baseChangeBraid K c) n).comp (baseChangeTensorEquiv k K V n).symm.toLinearMap =
        (baseChangeTensorEquiv k K V n).symm.toLinearMap.comp
          (LinearMap.baseChange K (quantumSym c n))
  | 0 => by simp [quantumSym]
  | n + 1 => by
    have ih := baseChangeTensorEquiv_symm_quantumSym (K := K) c n
    have hr := baseChangeTensorEquiv_symm_rTensor (K := K) n (quantumSym c n)
      (quantumSym (baseChangeBraid K c) n) ih
    have hm := baseChangeTensorEquiv_symm_rightMove (K := K) c (n + 1)
    simp only [quantumSym]
    rw [LinearMap.comp_assoc, hm, ← LinearMap.comp_assoc, hr, LinearMap.comp_assoc,
      ← LinearMap.baseChange_comp]

/-- Base change preserves `NicholsDeg` and `nicholsDim` for any linear braiding `c`. -/
lemma nicholsDeg_baseChange {k K : Type u} [Field k] [Field K] [Algebra k K]
    {V : Type u} [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (n : ℕ) :
    Nonempty (NicholsDeg (baseChangeBraid K c) n ≃ₗ[K] K ⊗[k] NicholsDeg c n) ∧
    nicholsDim (baseChangeBraid K c) n = nicholsDim c n := by
  let e := baseChangeTensorEquiv k K V n
  have hsym := baseChangeTensorEquiv_symm_quantumSym (K := K) c n
  let f := quantumSym c n
  let q : TensorPow k V n →ₗ[k] NicholsDeg c n := Submodule.mkQ (LinearMap.ker f)
  let i : NicholsDeg c n →ₗ[k] TensorPow k V n := (LinearMap.ker f).liftQ f le_rfl
  have hi : Function.Injective i := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  have hq : Function.Surjective q := Submodule.mkQ_surjective _
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  let qK : (K ⊗[k] TensorPow k V n) →ₗ[K] (K ⊗[k] NicholsDeg c n) := LinearMap.baseChange K q
  let iK : (K ⊗[k] NicholsDeg c n) →ₗ[K] (K ⊗[k] TensorPow k V n) := LinearMap.baseChange K i
  have hqK_surj : Function.Surjective qK := by
    intro y
    refine ⟨LinearMap.baseChange K s y, ?_⟩
    have hcomp : qK.comp (LinearMap.baseChange K s) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hs, LinearMap.baseChange_id]
    exact LinearMap.congr_fun hcomp y
  have hiK_inj : Function.Injective iK := by
    have hcomp : (LinearMap.baseChange K r).comp iK = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id]
    exact Function.LeftInverse.injective (fun x => LinearMap.congr_fun hcomp x)
  have hfiq : i.comp q = f := Submodule.liftQ_mkQ (LinearMap.ker f) f le_rfl
  let qAll : TensorPow K (K ⊗[k] V) n →ₗ[K] (K ⊗[k] NicholsDeg c n) := qK.comp e.toLinearMap
  have hqAll_surj : Function.Surjective qAll := hqK_surj.comp e.surjective
  have hker : LinearMap.ker (quantumSym (baseChangeBraid K c) n) = LinearMap.ker qAll := by
    ext x
    simp only [LinearMap.mem_ker, qAll, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have h1 : quantumSym (baseChangeBraid K c) n x =
        e.symm (LinearMap.baseChange K f (e x)) := by
      have := LinearMap.congr_fun hsym (e x)
      simpa [e] using this
    have h2 : LinearMap.baseChange K f (e x) = iK (qK (e x)) := by
      have hcomp : iK.comp qK = LinearMap.baseChange K f := by
        rw [← LinearMap.baseChange_comp, hfiq]
      exact (LinearMap.congr_fun hcomp (e x)).symm
    rw [h2] at h1
    constructor
    · intro hx
      rw [hx] at h1
      have h0 : iK (qK (e x)) = 0 := e.symm.injective (by simpa using h1.symm)
      exact hiK_inj (by simpa using h0)
    · intro hx
      rw [hx, map_zero, map_zero] at h1
      exact h1
  let eqAll : NicholsDeg (baseChangeBraid K c) n ≃ₗ[K] K ⊗[k] NicholsDeg c n :=
    (Submodule.quotEquivOfEq _ _ hker).trans (qAll.quotKerEquivOfSurjective hqAll_surj)
  refine ⟨⟨eqAll⟩, ?_⟩
  simp only [nicholsDim, eqAll.finrank_eq]
  let b := Module.Basis.ofVectorSpace k (NicholsDeg c n)
  rw [Module.finrank_eq_nat_card_basis (b.baseChange K), Module.finrank_eq_nat_card_basis b]

/-- Induced linear map `ι^{⊗ n} : T^n(W) →ₗ[k] T^n(V)` on tensor powers. -/
noncomputable def tensorPowMap {k : Type u} [Field k]
    {W : Type u} [AddCommGroup W] [Module k W]
    {V : Type u} [AddCommGroup V] [Module k V]
    (ι : W →ₗ[k] V) : (n : ℕ) → TensorPow k W n →ₗ[k] TensorPow k V n
  | 0 => LinearMap.id
  | n + 1 => TensorProduct.map (tensorPowMap ι n) ι

lemma tensorPowMap_comp {k : Type u} [Field k]
    {U : Type u} [AddCommGroup U] [Module k U]
    {W : Type u} [AddCommGroup W] [Module k W]
    {V : Type u} [AddCommGroup V] [Module k V]
    (g : W →ₗ[k] V) (f : U →ₗ[k] W) :
    ∀ n : ℕ, (tensorPowMap g n).comp (tensorPowMap f n) = tensorPowMap (g.comp f) n
  | 0 => by simp [tensorPowMap]
  | n + 1 => by
    conv_lhs => unfold tensorPowMap
    conv_rhs => unfold tensorPowMap
    rw [← TensorProduct.map_comp, tensorPowMap_comp g f n]

lemma tensorPowMap_id {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V] :
    ∀ n : ℕ, tensorPowMap (LinearMap.id : V →ₗ[k] V) n = LinearMap.id
  | 0 => rfl
  | n + 1 => by
    conv_lhs => unfold tensorPowMap
    rw [tensorPowMap_id n, TensorProduct.map_id]

lemma tensorPowMap_injective {k : Type u} [Field k]
    {W : Type u} [AddCommGroup W] [Module k W]
    {V : Type u} [AddCommGroup V] [Module k V]
    {ι : W →ₗ[k] V} (hι : Function.Injective ι) (n : ℕ) :
    Function.Injective (tensorPowMap ι n) := by
  obtain ⟨ρ, hρ⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hι)
  have hcomp : (tensorPowMap ρ n).comp (tensorPowMap ι n) = LinearMap.id := by
    rw [tensorPowMap_comp, hρ, tensorPowMap_id]
  exact Function.LeftInverse.injective (fun x => LinearMap.congr_fun hcomp x)

lemma tensorPowMap_tmul {k : Type u} [Field k]
    {W : Type u} [AddCommGroup W] [Module k W]
    {V : Type u} [AddCommGroup V] [Module k V]
    (ι : W →ₗ[k] V) (n : ℕ) (u : TensorPow k W n) (w : W) :
    tensorPowMap ι (n + 1) (u ⊗ₜ[k] w) = tensorPowMap ι n u ⊗ₜ[k] ι w := by
  conv_lhs => unfold tensorPowMap
  rw [TensorProduct.map_tmul]

lemma tensorPowMap_lastBraid {k : Type u} [Field k]
    {W : Type u} [AddCommGroup W] [Module k W]
    {V : Type u} [AddCommGroup V] [Module k V]
    {cW : W ⊗[k] W →ₗ[k] W ⊗[k] W} {cV : V ⊗[k] V →ₗ[k] V ⊗[k] V}
    {ι : W →ₗ[k] V} (hbr : IsBraidedMap cW cV ι) (n : ℕ) :
    (tensorPowMap ι (n + 2)).comp (lastBraid cW n) =
      (lastBraid cV n).comp (tensorPowMap ι (n + 2)) := by
  apply LinearMap.ext
  intro x
  induction x using tensorPow_inductionOn with
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    rw [hx, hy]
  | tmul uv v₂ =>
    induction uv using tensorPow_inductionOn with
    | add x y hx hy =>
      simp only [TensorProduct.add_tmul, map_add] at hx hy ⊢
      rw [hx, hy]
    | tmul u v₁ =>
      simp only [LinearMap.comp_apply]
      rw [lastBraid_tmul_tmul, tensorPowMap_tmul, tensorPowMap_tmul, lastBraid_tmul_tmul]
      have hbr_el : TensorProduct.map ι ι (cW (v₁ ⊗ₜ[k] v₂)) = cV (ι v₁ ⊗ₜ[k] ι v₂) := by
        have := LinearMap.congr_fun hbr (v₁ ⊗ₜ[k] v₂)
        simpa using this
      rw [← hbr_el]
      set z : W ⊗[k] W := cW (v₁ ⊗ₜ[k] v₂)
      induction z using TensorProduct.inductionOn with
      | add x y hx hy =>
        simp only [TensorProduct.tmul_add, map_add] at hx hy ⊢
        rw [hx, hy]
      | tmul w₁ w₂ =>
        rw [TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul,
          tensorPowMap_tmul, tensorPowMap_tmul]

lemma tensorPowMap_rTensor {k : Type u} [Field k]
    {W : Type u} [AddCommGroup W] [Module k W]
    {V : Type u} [AddCommGroup V] [Module k V]
    (ι : W →ₗ[k] V) (n : ℕ)
    (fW : TensorPow k W n →ₗ[k] TensorPow k W n)
    (fV : TensorPow k V n →ₗ[k] TensorPow k V n)
    (hf : (tensorPowMap ι n).comp fW = fV.comp (tensorPowMap ι n)) :
    (tensorPowMap ι (n + 1)).comp (LinearMap.rTensor W fW) =
      (LinearMap.rTensor V fV).comp (tensorPowMap ι (n + 1)) := by
  apply LinearMap.ext
  intro x
  induction x using tensorPow_inductionOn with
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    rw [hx, hy]
  | tmul u v =>
    simp only [LinearMap.comp_apply]
    rw [LinearMap.rTensor_tmul, tensorPowMap_tmul, tensorPowMap_tmul, LinearMap.rTensor_tmul]
    congr 1
    exact LinearMap.congr_fun hf u

lemma tensorPowMap_rightMove {k : Type u} [Field k]
    {W : Type u} [AddCommGroup W] [Module k W]
    {V : Type u} [AddCommGroup V] [Module k V]
    {cW : W ⊗[k] W →ₗ[k] W ⊗[k] W} {cV : V ⊗[k] V →ₗ[k] V ⊗[k] V}
    {ι : W →ₗ[k] V} (hbr : IsBraidedMap cW cV ι) :
    ∀ n : ℕ, (tensorPowMap ι n).comp (rightMove cW n) =
      (rightMove cV n).comp (tensorPowMap ι n)
  | 0 => by simp [rightMove]
  | 1 => by simp [rightMove]
  | n + 2 => by
    have ih := tensorPowMap_rightMove hbr (n + 1)
    have hl := tensorPowMap_lastBraid hbr n
    have hr := tensorPowMap_rTensor ι (n + 1) (rightMove cW (n + 1)) (rightMove cV (n + 1)) ih
    simp only [rightMove, LinearMap.comp_add, LinearMap.comp_id, LinearMap.add_comp,
      LinearMap.id_comp]
    congr 1
    rw [← LinearMap.comp_assoc, hl, LinearMap.comp_assoc, hr, ← LinearMap.comp_assoc]

lemma tensorPowMap_quantumSym {k : Type u} [Field k]
    {W : Type u} [AddCommGroup W] [Module k W]
    {V : Type u} [AddCommGroup V] [Module k V]
    {cW : W ⊗[k] W →ₗ[k] W ⊗[k] W} {cV : V ⊗[k] V →ₗ[k] V ⊗[k] V}
    {ι : W →ₗ[k] V} (hbr : IsBraidedMap cW cV ι) :
    ∀ n : ℕ, (tensorPowMap ι n).comp (quantumSym cW n) =
      (quantumSym cV n).comp (tensorPowMap ι n)
  | 0 => by simp [quantumSym]
  | n + 1 => by
    have ih := tensorPowMap_quantumSym hbr n
    have hm := tensorPowMap_rightMove hbr (n + 1)
    have hr := tensorPowMap_rTensor ι n (quantumSym cW n) (quantumSym cV n) ih
    simp only [quantumSym]
    rw [← LinearMap.comp_assoc, hr, LinearMap.comp_assoc, hm, ← LinearMap.comp_assoc]

lemma nicholsDeg_map_of_injective_braided {k : Type u} [Field k]
    {W : Type u} [AddCommGroup W] [Module k W]
    {V : Type u} [AddCommGroup V] [Module k V]
    (cW : W ⊗[k] W →ₗ[k] W ⊗[k] W) (cV : V ⊗[k] V →ₗ[k] V ⊗[k] V)
    (ι : W →ₗ[k] V) (hι : Function.Injective ι) (hbr : IsBraidedMap cW cV ι) (n : ℕ) :
    (∃ f : NicholsDeg cW n →ₗ[k] NicholsDeg cV n, Function.Injective f) ∧
    (Module.Finite k V → nicholsDim cW n ≤ nicholsDim cV n) := by
  have hinj := tensorPowMap_injective hι n
  have hsym := tensorPowMap_quantumSym hbr n
  have hle : LinearMap.ker (quantumSym cW n) ≤
      (LinearMap.ker (quantumSym cV n)).comap (tensorPowMap ι n) := by
    intro x hx
    simp only [Submodule.mem_comap, LinearMap.mem_ker] at hx ⊢
    have := LinearMap.congr_fun hsym x
    simp only [LinearMap.comp_apply, hx, map_zero] at this
    exact this.symm
  let f : NicholsDeg cW n →ₗ[k] NicholsDeg cV n :=
    Submodule.mapQ (LinearMap.ker (quantumSym cW n)) (LinearMap.ker (quantumSym cV n))
      (tensorPowMap ι n) hle
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    simp only [LinearMap.mem_ker, f, Submodule.mapQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hq ⊢
    have hcomp := LinearMap.congr_fun hsym x
    simp only [LinearMap.comp_apply] at hcomp
    rw [hq] at hcomp
    exact hinj (by simpa using hcomp)
  refine ⟨⟨f, hf_inj⟩, fun hfin => ?_⟩
  have : Module.Finite k (TensorPow k V n) := tensorPow_finite n
  exact LinearMap.finrank_le_finrank_of_injective hf_inj

lemma isBraidedMap_rack_hom {k X Y : Type u} [Field k] {RX : Rack X} {RY : Rack Y}
    (f : RX.Hom RY) :
    IsBraidedMap (rackBraidMap k RX) (rackBraidMap k RY) (Finsupp.lmapDomain k k f.toFun) := by
  apply TensorProduct.ext'
  intro a b
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ =>
    simp only [TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢
    rw [h₁, h₂]
  | single x r =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add b₁ b₂ h₁ h₂ =>
      simp only [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | single y s =>
      have hx : Finsupp.single x r = r • Finsupp.single x (1 : k) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have hy : Finsupp.single y s = s • Finsupp.single y (1 : k) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hx, hy, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul,
        map_smul, map_smul]
      congr 2
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
      rw [rackBraidMap_tmul_single, rackBraidMap_tmul_single]
      simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, f.map_act]

/-! ### Part 2: Right skew derivations and `K!`-quandle-exponentiation (Lemma 2.3) -/

lemma rightMove_rack_eq_sum_skewDeriv {k X : Type u} [Field k] [Fintype X] (R : Rack X) :
    ∀ (n : ℕ) (z : TensorPow k (X →₀ k) (n + 1)),
      rightMove (rackBraidMap k R) (n + 1) z =
        ∑ y : X, skewDeriv k R y n z ⊗ₜ[k] Finsupp.single y (1 : k)
  | 0, z => by
    induction z using tensorPow_inductionOn with
    | add x y hx hy =>
      simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib] at hx hy ⊢
      rw [hx, hy]
    | tmul r a =>
      simp only [rightMove, LinearMap.id_apply]
      have ha : a = ∑ y : X, a y • Finsupp.single y (1 : k) := by
        ext x
        simp
      conv_lhs => rw [ha]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [skewDeriv_zero_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul,
        mul_comm]
  | n + 1, z => by
    induction z using tensorPow_inductionOn with
    | add x y hx hy =>
      simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib] at hx hy ⊢
      rw [hx, hy]
    | tmul u a =>
      have h1 : u ⊗ₜ[k] a = ∑ y : X, (a y • u) ⊗ₜ[k] Finsupp.single y (1 : k) := by
        have ha : a = ∑ y : X, a y • Finsupp.single y (1 : k) := by
          ext x
          simp
        conv_lhs => rw [ha]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      simp only [rightMove, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply]
      rw [LinearMap.rTensor_tmul, rightMove_rack_eq_sum_skewDeriv R n u, TensorProduct.sum_tmul,
        map_sum]
      conv_lhs => rw [h1]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [skewDeriv_succ_tmul, TensorProduct.add_tmul, lastBraid_tmul_tmul,
        rackBraidMap_single_tmul, TensorProduct.assoc_symm_tmul]

lemma skewDeriv_product_rule {k X : Type u} [Field k] (R : Rack X) (y : X) (m : ℕ) :
    ∀ (n : ℕ) (u : TensorPow k (X →₀ k) (m + 1)) (v : TensorPow k (X →₀ k) (n + 1)),
      skewDeriv k R y (m + 1 + n)
          (tensorPowMul k (X →₀ k) (m + 1) (n + 1) u v) =
        tensorPowMul k (X →₀ k) (m + 1) n u (skewDeriv k R y n v) +
        tensorPowCast (Nat.add_right_comm m n 1)
          (tensorPowMul k (X →₀ k) m (n + 1) (skewDeriv k R y m u)
            (rackPhiTensor k R y (n + 1) v))
  | 0, u, v => by
    induction v using tensorPow_inductionOn with
    | add x₁ x₂ h₁ h₂ =>
      simp only [map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
      abel
    | tmul r a =>
      have hl : tensorPowMul k (X →₀ k) (m + 1) 1 u (r ⊗ₜ[k] a) = (r • u) ⊗ₜ[k] a := rfl
      have hr1 : tensorPowMul k (X →₀ k) (m + 1) 0 u (skewDeriv k R y 0 (r ⊗ₜ[k] a)) =
          (r * a y) • u := by
        rw [skewDeriv_zero_tmul, tensorPowMul_zero]
      have hr2 : rackPhiTensor k R y 1 (r ⊗ₜ[k] a) = r ⊗ₜ[k] rackPhiLin k R y a := by
        conv_lhs => unfold rackPhiTensor
        rw [TensorProduct.map_tmul]
        rfl
      have hr3 : tensorPowMul k (X →₀ k) m 1 (skewDeriv k R y m u)
          (r ⊗ₜ[k] rackPhiLin k R y a) =
          (r • skewDeriv k R y m u) ⊗ₜ[k] rackPhiLin k R y a := rfl
      rw [hl, hr1, hr2, hr3, skewDeriv_succ_tmul, tensorPowCast_rfl, map_smul, smul_smul, mul_comm]
  | n + 1, u, v => by
    induction v using tensorPow_inductionOn with
    | add x₁ x₂ h₁ h₂ =>
      simp only [map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
      abel
    | tmul v' a =>
      have ih := skewDeriv_product_rule R y m n u v'
      have hphi : rackPhiTensor k R y (n + 2) (v' ⊗ₜ[k] a) =
          rackPhiTensor k R y (n + 1) v' ⊗ₜ[k] rackPhiLin k R y a := by
        conv_lhs => unfold rackPhiTensor
        rw [TensorProduct.map_tmul]
      have hsd_lhs :
          skewDeriv k R y (m + 1 + (n + 1))
            (tensorPowMul k (X →₀ k) (m + 1) (n + 1) u v' ⊗ₜ[k] a) =
            a y • tensorPowMul k (X →₀ k) (m + 1) (n + 1) u v' +
            skewDeriv k R y (m + 1 + n) (tensorPowMul k (X →₀ k) (m + 1) (n + 1) u v') ⊗ₜ[k]
              rackPhiLin k R y a :=
        skewDeriv_succ_tmul R y (m + 1 + n) (tensorPowMul k (X →₀ k) (m + 1) (n + 1) u v') a
      rw [tensorPowMul_succ_tmul, hsd_lhs, skewDeriv_succ_tmul, map_add, map_smul,
        tensorPowMul_succ_tmul, hphi, tensorPowMul_succ_tmul,
        tensorPowCast_succ_tmul (k := k) (V := X →₀ k) (Nat.add_right_comm m n 1), ih,
        TensorProduct.add_tmul]
      abel

lemma quandleStripAux_append_singleton {X : Type*} (R : Rack X) [DecidableEq X] (c : X) :
    ∀ (w : List X) (acc : ℕ) (x : X),
      quandleStripAux R c acc (w ++ [x]) =
        if x = c then quandleStripAux R c acc w
        else quandleStripAux R c acc w ++ [(R.act c)^[acc + w.count c] x]
  | [], acc, x => by
    by_cases hx : x = c <;> simp [quandleStripAux, hx]
  | a :: ws, acc, x => by
    by_cases ha : a = c
    · subst a
      simp only [List.cons_append, quandleStripAux, ↓reduceIte, List.count_cons_self]
      rw [quandleStripAux_append_singleton R c ws (acc + 1) x]
      by_cases hx : x = c
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        have heq : acc + 1 + ws.count c = acc + (ws.count c + 1) := by omega
        rw [heq]
    · have hcnt : (a :: ws).count c = ws.count c := by
        simp [ha]
      simp only [List.cons_append, quandleStripAux, ha, ↓reduceIte, hcnt]
      rw [quandleStripAux_append_singleton R c ws acc x]
      by_cases hx : x = c <;> simp [hx]

lemma quandleStripAux_length_add_count {X : Type*} (R : Rack X) [DecidableEq X] (c : X) :
    ∀ (w : List X) (acc : ℕ),
      (quandleStripAux R c acc w).length + w.count c = w.length
  | [], _ => rfl
  | a :: ws, acc => by
    by_cases ha : a = c
    · subst a
      simp only [quandleStripAux, ↓reduceIte, List.count_cons_self, List.length_cons]
      have ih := quandleStripAux_length_add_count R c ws (acc + 1)
      omega
    · have hcnt : (a :: ws).count c = ws.count c := by
        simp [ha]
      simp only [quandleStripAux, ha, ↓reduceIte, List.length_cons, hcnt]
      have ih := quandleStripAux_length_add_count R c ws acc
      omega

lemma wordTensor_snoc {k X : Type u} [Field k] {n : ℕ} (f : Fin n → X) (x : X) :
    wordTensor k (Fin.snoc f x) = wordTensor k f ⊗ₜ[k] Finsupp.single x (1 : k) := by
  simp [wordTensor, Fin.init_snoc, Fin.snoc_last]

lemma listTensor_append_singleton {k X : Type u} [Field k] (w : List X) (x : X)
    (hlen : (w ++ [x]).length = w.length + 1 := by simp) :
    tensorPowCast (k := k) (V := X →₀ k) hlen (listTensor k (w ++ [x])) =
      (listTensor k w ⊗ₜ[k] Finsupp.single x (1 : k) : TensorPow k (X →₀ k) (w.length + 1)) := by
  have hcast : ∀ {n m : ℕ} (h : n = m) (f : Fin n → X) (g : Fin m → X),
      (∀ i : Fin n, f i = g (i.cast h)) →
      tensorPowCast (k := k) (V := X →₀ k) h (wordTensor k f) = wordTensor k g := by
    intro n m h
    subst h
    intro f g hfg
    have : f = g := funext hfg
    subst this
    rfl
  unfold listTensor
  rw [← wordTensor_snoc]
  apply hcast
  intro i
  by_cases hi : i.1 < w.length
  · simp [Fin.snoc, hi, List.getElem_append_left hi]
  · have heq : i.1 = w.length := by
      have h1 : i.1 < w.length + 1 := hlen ▸ i.2
      omega
    simp [Fin.snoc, heq]

lemma rack_act_iter_ne {X : Type*} (R : Rack X) {c x : X} (hc : R.act c c = c) (hx : x ≠ c) :
    ∀ M : ℕ, (R.act c)^[M] x ≠ c
  | 0 => hx
  | M + 1 => by
    rw [Function.iterate_succ_apply']
    intro heq
    apply rack_act_iter_ne R hc hx M
    exact (R.left_bijective c).1 (heq.trans hc.symm)

lemma skewDeriv_cast {k X : Type u} [Field k] (R : Rack X) (c : X)
    {a b : ℕ} (h : a = b) (v : TensorPow k (X →₀ k) (a + 1)) :
    skewDeriv k R c b (tensorPowCast (k := k) (V := X →₀ k) (congrArg Nat.succ h) v) =
      tensorPowCast (k := k) (V := X →₀ k) h (skewDeriv k R c a v) := by
  subst h; rfl

lemma skewDerivIter_cast {k X : Type u} [Field k] (R : Rack X) (c : X)
    {M₁ M₂ n₁ n₂ : ℕ} (hM : M₁ = M₂) (hn : n₁ = n₂)
    (v : TensorPow k (X →₀ k) (n₁ + M₁)) :
    tensorPowCast (k := k) (V := X →₀ k) hn (skewDerivIter k R c M₁ n₁ v) =
      skewDerivIter k R c M₂ n₂
        (tensorPowCast (k := k) (V := X →₀ k) (by omega : n₁ + M₁ = n₂ + M₂) v) := by
  subst hM; subst hn; rfl

lemma skewDerivIter_tmul_ne {k X : Type u} [Field k] (R : Rack X) {c : X} (hc : R.act c c = c) :
    ∀ (M m : ℕ) (u : TensorPow k (X →₀ k) (m + M)) {x : X}, x ≠ c →
      skewDerivIter k R c M (m + 1)
        (tensorPowCast (k := k) (V := X →₀ k) (Nat.add_right_comm m 1 M).symm
          (u ⊗ₜ[k] Finsupp.single x (1 : k) : TensorPow k (X →₀ k) (m + M + 1))) =
        skewDerivIter k R c M m u ⊗ₜ[k] Finsupp.single ((R.act c)^[M] x) (1 : k)
  | 0, m, u, x, _ => rfl
  | M + 1, m, u, x, hx => by
    have hstep :
        skewDeriv k R c (m + 1 + M)
          (tensorPowCast (k := k) (V := X →₀ k) (Nat.add_right_comm m 1 (M + 1)).symm
            (u ⊗ₜ[k] Finsupp.single x (1 : k) : TensorPow k (X →₀ k) (m + (M + 1) + 1))) =
          tensorPowCast (k := k) (V := X →₀ k) (Nat.add_right_comm m 1 M).symm
            (skewDeriv k R c (m + M) u ⊗ₜ[k] Finsupp.single (R.act c x) (1 : k) :
              TensorPow k (X →₀ k) (m + M + 1)) := by
      have hc' : (Nat.add_right_comm m 1 (M + 1)).symm =
          congrArg Nat.succ (Nat.add_right_comm m 1 M).symm := rfl
      rw [hc', skewDeriv_cast R c (Nat.add_right_comm m 1 M).symm, skewDeriv_succ_tmul,
        Finsupp.single_eq_of_ne hx.symm, zero_smul, zero_add, rackPhiLin_single]
    change skewDerivIter k R c M (m + 1)
      (skewDeriv k R c (m + 1 + M)
        (tensorPowCast (k := k) (V := X →₀ k) (Nat.add_right_comm m 1 (M + 1)).symm
          (u ⊗ₜ[k] Finsupp.single x (1 : k) : TensorPow k (X →₀ k) (m + (M + 1) + 1)))) = _
    have hx' : R.act c x ≠ c := rack_act_iter_ne R hc hx 1
    rw [hstep, skewDerivIter_tmul_ne R hc M m (skewDeriv k R c (m + M) u) hx']
    rw [← Function.iterate_succ_apply (R.act c) M x]
    rfl

lemma skewDerivIter_zero_tmul_ne {k X : Type u} [Field k] (R : Rack X) {c : X}
    (hc : R.act c c = c) :
    ∀ (M : ℕ) (u : TensorPow k (X →₀ k) M) {x : X}, x ≠ c →
      skewDerivIter k R c (M + 1) 0
        (tensorPowCast (k := k) (V := X →₀ k) (zero_add (M + 1)).symm
          (u ⊗ₜ[k] Finsupp.single x (1 : k) : TensorPow k (X →₀ k) (M + 1))) = 0
  | 0, u, x, hx => by
    change skewDeriv k R c 0 (u ⊗ₜ[k] Finsupp.single x (1 : k)) = 0
    rw [skewDeriv_zero_tmul, Finsupp.single_eq_of_ne hx.symm, mul_zero]
  | M + 1, u, x, hx => by
    have hstep :
        skewDeriv k R c (0 + (M + 1))
          (tensorPowCast (k := k) (V := X →₀ k) (zero_add (M + 2)).symm
            (u ⊗ₜ[k] Finsupp.single x (1 : k) : TensorPow k (X →₀ k) (M + 2))) =
          tensorPowCast (k := k) (V := X →₀ k) (zero_add (M + 1)).symm
            (skewDeriv k R c M u ⊗ₜ[k] Finsupp.single (R.act c x) (1 : k) :
              TensorPow k (X →₀ k) (M + 1)) := by
      have hc' : (zero_add (M + 2)).symm = congrArg Nat.succ (zero_add (M + 1)).symm := rfl
      rw [hc', skewDeriv_cast R c (zero_add (M + 1)).symm, skewDeriv_succ_tmul,
        Finsupp.single_eq_of_ne hx.symm, zero_smul]
      congr 1
      rw [zero_add, rackPhiLin_single]
    change skewDerivIter k R c (M + 1) 0 (skewDeriv k R c (0 + (M + 1)) _) = 0
    rw [hstep]
    exact skewDerivIter_zero_tmul_ne R hc M (skewDeriv k R c M u) (rack_act_iter_ne R hc hx 1)

lemma skewDerivIter_zero_tmul_self {k X : Type u} [Field k] (R : Rack X) {c : X}
    (hc : R.act c c = c) :
    ∀ (M : ℕ) (u : TensorPow k (X →₀ k) M),
      skewDerivIter k R c (M + 1) 0
        (tensorPowCast (k := k) (V := X →₀ k) (zero_add (M + 1)).symm
          (u ⊗ₜ[k] Finsupp.single c (1 : k) : TensorPow k (X →₀ k) (M + 1))) =
        ((M + 1 : ℕ) : k) •
          skewDerivIter k R c M 0 (tensorPowCast (k := k) (V := X →₀ k) (zero_add M).symm u)
  | 0, u => by
    change skewDeriv k R c 0 (tensorPowCast (rfl : 1 = 1) (u ⊗ₜ[k] Finsupp.single c (1 : k))) =
      ((0 + 1 : ℕ) : k) • (tensorPowCast (rfl : 0 = 0) u)
    rw [tensorPowCast_rfl, tensorPowCast_rfl, skewDeriv_zero_tmul, Finsupp.single_eq_same,
      mul_one]
    simp
  | M + 1, u => by
    have hstep :
        skewDeriv k R c (0 + (M + 1))
          (tensorPowCast (k := k) (V := X →₀ k) (zero_add (M + 2)).symm
            (u ⊗ₜ[k] Finsupp.single c (1 : k) : TensorPow k (X →₀ k) (M + 2))) =
          tensorPowCast (k := k) (V := X →₀ k) (zero_add (M + 1)).symm u +
          tensorPowCast (k := k) (V := X →₀ k) (zero_add (M + 1)).symm
            (skewDeriv k R c M u ⊗ₜ[k] Finsupp.single c (1 : k) :
              TensorPow k (X →₀ k) (M + 1)) := by
      have hc' : (zero_add (M + 2)).symm = congrArg Nat.succ (zero_add (M + 1)).symm := rfl
      rw [hc', skewDeriv_cast R c (zero_add (M + 1)).symm, skewDeriv_succ_tmul,
        Finsupp.single_eq_same, one_smul, rackPhiLin_single, hc, map_add]
    change skewDerivIter k R c (M + 1) 0 (skewDeriv k R c (0 + (M + 1)) _) = _
    rw [hstep, map_add, skewDerivIter_zero_tmul_self R hc M (skewDeriv k R c M u)]
    have hsd :
        skewDerivIter k R c M 0
          (tensorPowCast (k := k) (V := X →₀ k) (zero_add M).symm (skewDeriv k R c M u)) =
        skewDerivIter k R c (M + 1) 0
          (tensorPowCast (k := k) (V := X →₀ k) (zero_add (M + 1)).symm u) := by
      have hc' : (zero_add (M + 1)).symm = congrArg Nat.succ (zero_add M).symm := rfl
      change skewDerivIter k R c M 0 _ =
        skewDerivIter k R c M 0
          (skewDeriv k R c (0 + M)
            (tensorPowCast (k := k) (V := X →₀ k) (zero_add (M + 1)).symm u))
      rw [hc', skewDeriv_cast R c (zero_add M).symm]
    rw [hsd]
    push_cast
    module

lemma skewDerivIter_succ_tmul_self {k X : Type u} [Field k] (R : Rack X) {c : X}
    (hc : R.act c c = c) :
    ∀ (M m : ℕ) (u : TensorPow k (X →₀ k) (m + M + 1)),
      skewDerivIter k R c (M + 1) (m + 1)
        (tensorPowCast (k := k) (V := X →₀ k) (by omega : m + M + 1 + 1 = m + 1 + (M + 1))
          (u ⊗ₜ[k] Finsupp.single c (1 : k) : TensorPow k (X →₀ k) (m + M + 1 + 1))) =
        ((M + 1 : ℕ) : k) •
          skewDerivIter k R c M (m + 1)
            (tensorPowCast (k := k) (V := X →₀ k) (by omega : m + M + 1 = m + 1 + M) u) +
        skewDerivIter k R c (M + 1) m
          (tensorPowCast (k := k) (V := X →₀ k) (by omega : m + M + 1 = m + (M + 1)) u) ⊗ₜ[k]
            Finsupp.single c (1 : k)
  | 0, m, u => by
    change skewDeriv k R c (m + 1) (tensorPowCast (rfl : m + 1 + 1 = m + 1 + 1)
      (u ⊗ₜ[k] Finsupp.single c (1 : k))) =
      ((0 + 1 : ℕ) : k) • (tensorPowCast (rfl : m + 1 = m + 1) u) +
      skewDeriv k R c m (tensorPowCast (rfl : m + 1 = m + 1) u) ⊗ₜ[k] Finsupp.single c (1 : k)
    rw [tensorPowCast_rfl, tensorPowCast_rfl, skewDeriv_succ_tmul, Finsupp.single_eq_same,
      one_smul, rackPhiLin_single, hc]
    simp
  | M + 1, m, u => by
    have hstep :
        skewDeriv k R c (m + 1 + (M + 1))
          (tensorPowCast (k := k) (V := X →₀ k) (by omega : m + (M + 1) + 1 + 1 = m + 1 + (M + 1) + 1)
            (u ⊗ₜ[k] Finsupp.single c (1 : k) : TensorPow k (X →₀ k) (m + (M + 1) + 1 + 1))) =
          tensorPowCast (k := k) (V := X →₀ k) (by omega : m + (M + 1) + 1 = m + 1 + (M + 1)) u +
          tensorPowCast (k := k) (V := X →₀ k) (by omega : m + M + 1 + 1 = m + 1 + (M + 1))
            (skewDeriv k R c (m + M + 1) u ⊗ₜ[k] Finsupp.single c (1 : k) :
              TensorPow k (X →₀ k) (m + M + 1 + 1)) := by
      have hc' : (by omega : m + (M + 1) + 1 + 1 = m + 1 + (M + 1) + 1) =
          congrArg Nat.succ (by omega : m + (M + 1) + 1 = m + 1 + (M + 1)) := rfl
      rw [hc', skewDeriv_cast R c (by omega : m + (M + 1) + 1 = m + 1 + (M + 1))]
      have hsd' : skewDeriv k R c (m + (M + 1) + 1) (u ⊗ₜ[k] Finsupp.single c (1 : k)) =
          u + skewDeriv k R c (m + M + 1) u ⊗ₜ[k] Finsupp.single c (1 : k) := by
        rw [skewDeriv_succ_tmul, Finsupp.single_eq_same, one_smul, rackPhiLin_single, hc]
        rfl
      rw [hsd', map_add]
    change skewDerivIter k R c (M + 1) (m + 1) (skewDeriv k R c (m + 1 + (M + 1)) _) = _
    rw [hstep, map_add, skewDerivIter_succ_tmul_self R hc M m (skewDeriv k R c (m + M + 1) u)]
    have h1 :
        skewDerivIter k R c M (m + 1)
          (tensorPowCast (k := k) (V := X →₀ k) (by omega : m + M + 1 = m + 1 + M)
            (skewDeriv k R c (m + M + 1) u)) =
        skewDerivIter k R c (M + 1) (m + 1)
          (tensorPowCast (k := k) (V := X →₀ k) (by omega : m + (M + 1) + 1 = m + 1 + (M + 1)) u) := by
      have hc' : (by omega : m + (M + 1) + 1 = m + 1 + M + 1) =
          congrArg Nat.succ (by omega : m + M + 1 = m + 1 + M) := rfl
      change skewDerivIter k R c M (m + 1) _ =
        skewDerivIter k R c M (m + 1)
          (skewDeriv k R c (m + 1 + M)
            (tensorPowCast (k := k) (V := X →₀ k) (by omega : m + (M + 1) + 1 = m + 1 + M + 1) u))
      rw [hc', skewDeriv_cast R c (by omega : m + M + 1 = m + 1 + M)]
    have h2 :
        skewDerivIter k R c (M + 1) m
          (tensorPowCast (k := k) (V := X →₀ k) (by omega : m + M + 1 = m + (M + 1))
            (skewDeriv k R c (m + M + 1) u)) =
        skewDerivIter k R c (M + 2) m
          (tensorPowCast (k := k) (V := X →₀ k) (by omega : m + (M + 1) + 1 = m + (M + 2)) u) := by
      have hc' : (by omega : m + (M + 1) + 1 = m + (M + 1) + 1) =
          congrArg Nat.succ (by omega : m + M + 1 = m + (M + 1)) := rfl
      change skewDerivIter k R c (M + 1) m _ =
        skewDerivIter k R c (M + 1) m
          (skewDeriv k R c (m + (M + 1))
            (tensorPowCast (k := k) (V := X →₀ k) (by omega : m + (M + 1) + 1 = m + (M + 1) + 1) u))
      rw [hc', skewDeriv_cast R c (by omega : m + M + 1 = m + (M + 1))]
    rw [h1, h2]
    push_cast
    module

lemma skewDerivIter_quandle_exp_aux {k X : Type u} [Field k] [DecidableEq X] (R : Rack X)
    {c : X} (hc : R.act c c = c) :
    ∀ w : List X,
      (∀ (M m : ℕ), w.count c < M → ∀ (hm : w.length = m + M),
        skewDerivIter k R c M m (tensorPowCast (k := k) (V := X →₀ k) hm (listTensor k w)) = 0) ∧
      (∀ hK : w.length = (quandleStrip R c w).length + w.count c,
        skewDerivIter k R c (w.count c) (quandleStrip R c w).length
          (tensorPowCast (k := k) (V := X →₀ k) hK (listTensor k w)) =
          ((w.count c).factorial : k) • listTensor k (quandleStrip R c w)) := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨fun M m hM hm => ?_, fun hK => ?_⟩
    · simp at hm; omega
    · show (1 : k) = ((0 : ℕ).factorial : k) • (1 : k)
      simp
  | append_singleton w x ih =>
    obtain ⟨ih_van, ih_eq⟩ := ih
    have hlen_strip : (quandleStrip R c w).length + w.count c = w.length :=
      quandleStripAux_length_add_count R c w 0
    by_cases hx : x = c
    · subst x
      have hcnt : (w ++ [c]).count c = w.count c + 1 := by simp
      have hstrip : quandleStrip R c (w ++ [c]) = quandleStrip R c w := by
        simp [quandleStrip, quandleStripAux_append_singleton]
      refine ⟨fun M m hM hm => ?_, fun hK => ?_⟩
      · cases M with
        | zero => omega
        | succ M' =>
          cases m with
          | zero =>
            have hwm : w.length = M' := by simp at hm; omega
            have hcast :
                tensorPowCast (k := k) (V := X →₀ k) hm (listTensor k (w ++ [c])) =
                  tensorPowCast (k := k) (V := X →₀ k) (zero_add (M' + 1)).symm
                    (tensorPowCast (k := k) (V := X →₀ k) hwm (listTensor k w) ⊗ₜ[k]
                      Finsupp.single c (1 : k) : TensorPow k (X →₀ k) (M' + 1)) := by
              rw [← tensorPowCast_succ_tmul hwm, ← listTensor_append_singleton,
                tensorPowCast_trans, tensorPowCast_trans]
            rw [hcast, skewDerivIter_zero_tmul_self R hc M', tensorPowCast_trans]
            have hv := ih_van M' 0 (by omega) (by omega)
            rw [hv, smul_zero]
          | succ m' =>
            have hwm : w.length = m' + M' + 1 := by simp at hm; omega
            have hcast :
                tensorPowCast (k := k) (V := X →₀ k) hm (listTensor k (w ++ [c])) =
                  tensorPowCast (k := k) (V := X →₀ k) (by omega : m' + M' + 1 + 1 = m' + 1 + (M' + 1))
                    (tensorPowCast (k := k) (V := X →₀ k) hwm (listTensor k w) ⊗ₜ[k]
                      Finsupp.single c (1 : k) : TensorPow k (X →₀ k) (m' + M' + 1 + 1)) := by
              rw [← tensorPowCast_succ_tmul hwm, ← listTensor_append_singleton,
                tensorPowCast_trans, tensorPowCast_trans]
            rw [hcast, skewDerivIter_succ_tmul_self R hc M' m', tensorPowCast_trans,
              tensorPowCast_trans]
            have hv1 := ih_van M' (m' + 1) (by omega) (by omega)
            have hv2 := ih_van (M' + 1) m' (by omega) (by omega)
            rw [hv1, hv2, smul_zero, TensorProduct.zero_tmul, add_zero]
      · set K := w.count c
        set L := (quandleStrip R c w).length
        have hlen_s : (quandleStrip R c (w ++ [c])).length = L := congrArg List.length hstrip
        apply tensorPowCast_injective hlen_s
        rw [skewDerivIter_cast R c hcnt hlen_s, tensorPowCast_trans, map_smul,
          listTensor_congr hstrip]
        conv_rhs => rw [hcnt]
        rcases Nat.eq_zero_or_eq_succ_pred L with hL | hL
        · apply tensorPowCast_injective hL
          rw [skewDerivIter_cast R c rfl hL, tensorPowCast_trans, map_smul]
          have hwm : w.length = K := by omega
          have hcast :
              tensorPowCast (k := k) (V := X →₀ k) (by omega : (w ++ [c]).length = 0 + (K + 1))
                (listTensor k (w ++ [c])) =
                tensorPowCast (k := k) (V := X →₀ k) (zero_add (K + 1)).symm
                  (tensorPowCast (k := k) (V := X →₀ k) hwm (listTensor k w) ⊗ₜ[k]
                    Finsupp.single c (1 : k) : TensorPow k (X →₀ k) (K + 1)) := by
            rw [← tensorPowCast_succ_tmul hwm, ← listTensor_append_singleton,
              tensorPowCast_trans, tensorPowCast_trans]
          rw [hcast, skewDerivIter_zero_tmul_self R hc K, tensorPowCast_trans]
          have heq := ih_eq hlen_strip.symm
          have h0 : tensorPowCast (k := k) (V := X →₀ k) hL
              (skewDerivIter k R c K L
                (tensorPowCast (k := k) (V := X →₀ k) hlen_strip.symm (listTensor k w))) =
            skewDerivIter k R c K 0
              (tensorPowCast (k := k) (V := X →₀ k) (by omega : w.length = 0 + K) (listTensor k w)) := by
            rw [skewDerivIter_cast R c rfl hL, tensorPowCast_trans]
          rw [← h0, heq, map_smul, smul_smul, Nat.factorial_succ, Nat.cast_mul]
        · set L' := L.pred
          apply tensorPowCast_injective hL
          rw [skewDerivIter_cast R c rfl hL, tensorPowCast_trans, map_smul]
          have hwm : w.length = L' + K + 1 := by omega
          have hcast :
              tensorPowCast (k := k) (V := X →₀ k) (by omega : (w ++ [c]).length = L' + 1 + (K + 1))
                (listTensor k (w ++ [c])) =
                tensorPowCast (k := k) (V := X →₀ k) (by omega : L' + K + 1 + 1 = L' + 1 + (K + 1))
                  (tensorPowCast (k := k) (V := X →₀ k) hwm (listTensor k w) ⊗ₜ[k]
                    Finsupp.single c (1 : k) : TensorPow k (X →₀ k) (L' + K + 1 + 1)) := by
            rw [← tensorPowCast_succ_tmul hwm, ← listTensor_append_singleton,
              tensorPowCast_trans, tensorPowCast_trans]
          rw [hcast, skewDerivIter_succ_tmul_self R hc K L', tensorPowCast_trans,
            tensorPowCast_trans]
          have hv := ih_van (K + 1) L' (by omega) (by omega)
          rw [hv, TensorProduct.zero_tmul, add_zero]
          have heq := ih_eq hlen_strip.symm
          have h1 : tensorPowCast (k := k) (V := X →₀ k) hL
              (skewDerivIter k R c K L
                (tensorPowCast (k := k) (V := X →₀ k) hlen_strip.symm (listTensor k w))) =
            skewDerivIter k R c K (L' + 1)
              (tensorPowCast (k := k) (V := X →₀ k) (by omega : w.length = L' + 1 + K) (listTensor k w)) := by
            rw [skewDerivIter_cast R c rfl hL, tensorPowCast_trans]
          rw [← h1, heq, map_smul, smul_smul, Nat.factorial_succ, Nat.cast_mul]
    · have hcnt : (w ++ [x]).count c = w.count c := by
        simp [List.count_append, hx]
      have hstrip : quandleStrip R c (w ++ [x]) =
          quandleStrip R c w ++ [(R.act c)^[w.count c] x] := by
        simp [quandleStrip, quandleStripAux_append_singleton, hx]
      refine ⟨fun M m hM hm => ?_, fun hK => ?_⟩
      · cases m with
        | zero =>
          cases M with
          | zero => omega
          | succ M' =>
            have hwm : w.length = M' := by simp at hm; omega
            have hcast :
                tensorPowCast (k := k) (V := X →₀ k) hm (listTensor k (w ++ [x])) =
                  tensorPowCast (k := k) (V := X →₀ k) (zero_add (M' + 1)).symm
                    (tensorPowCast (k := k) (V := X →₀ k) hwm (listTensor k w) ⊗ₜ[k]
                      Finsupp.single x (1 : k) : TensorPow k (X →₀ k) (M' + 1)) := by
              rw [← tensorPowCast_succ_tmul hwm, ← listTensor_append_singleton,
                tensorPowCast_trans, tensorPowCast_trans]
            rw [hcast]
            exact skewDerivIter_zero_tmul_ne R hc M' _ hx
        | succ m' =>
          have hwm : w.length = m' + M := by simp at hm; omega
          have hcast :
              tensorPowCast (k := k) (V := X →₀ k) hm (listTensor k (w ++ [x])) =
                tensorPowCast (k := k) (V := X →₀ k) (Nat.add_right_comm m' 1 M).symm
                  (tensorPowCast (k := k) (V := X →₀ k) hwm (listTensor k w) ⊗ₜ[k]
                    Finsupp.single x (1 : k) : TensorPow k (X →₀ k) (m' + M + 1)) := by
            rw [← tensorPowCast_succ_tmul hwm, ← listTensor_append_singleton,
              tensorPowCast_trans, tensorPowCast_trans]
          rw [hcast, skewDerivIter_tmul_ne R hc M m' _ hx]
          rw [ih_van M m' (by omega) hwm, TensorProduct.zero_tmul]
      · set K := w.count c
        set L := (quandleStrip R c w).length
        have hlen_s : (quandleStrip R c (w ++ [x])).length = L + 1 := by
          simp [hstrip, L]
        apply tensorPowCast_injective hlen_s
        rw [skewDerivIter_cast R c hcnt hlen_s, tensorPowCast_trans, map_smul]
        conv_rhs => rw [hcnt]
        have hwm : w.length = L + K := hlen_strip.symm
        have hcast :
            tensorPowCast (k := k) (V := X →₀ k) (by omega : (w ++ [x]).length = L + 1 + K)
              (listTensor k (w ++ [x])) =
              tensorPowCast (k := k) (V := X →₀ k) (Nat.add_right_comm L 1 K).symm
                (tensorPowCast (k := k) (V := X →₀ k) hwm (listTensor k w) ⊗ₜ[k]
                  Finsupp.single x (1 : k) : TensorPow k (X →₀ k) (L + K + 1)) := by
          rw [← tensorPowCast_succ_tmul hwm, ← listTensor_append_singleton,
            tensorPowCast_trans, tensorPowCast_trans]
        rw [hcast, skewDerivIter_tmul_ne R hc K L _ hx, ih_eq hwm,
          ← TensorProduct.smul_tmul']
        have hrhs : tensorPowCast (k := k) (V := X →₀ k) hlen_s
            (listTensor k (quandleStrip R c (w ++ [x]))) =
            listTensor k (quandleStrip R c w) ⊗ₜ[k] Finsupp.single ((R.act c)^[K] x) (1 : k) := by
          rw [← listTensor_append_singleton (quandleStrip R c w) ((R.act c)^[K] x),
            ← listTensor_congr hstrip, tensorPowCast_trans]
        rw [hrhs]

/-! ### Part 3: Explicit degree-4 relations on `𝔻_3` (Proposition 6.3) -/

/-- Basis 3-tensor `a ⊗ b ⊗ c ∈ T^3(k 𝔻_3)` for Proposition 6.3. -/
noncomputable def deg3Word (k : Type) [Field k] (a b c : ZMod 3) :
    TensorPow k (ZMod 3 →₀ k) 3 :=
  ((((1 : k) ⊗ₜ[k] Finsupp.single a (1 : k)) ⊗ₜ[k] Finsupp.single b (1 : k)) ⊗ₜ[k]
    Finsupp.single c (1 : k))

lemma skewDeriv_deg4Word (k : Type) [Field k] (y a b c d : ZMod 3) :
    skewDeriv k dihedralQuandle3 y 3 (deg4Word k a b c d) =
      (if y = d then (1 : k) else 0) • deg3Word k a b c +
      (if y = c then (1 : k) else 0) • deg3Word k a b (dihedralQuandle3.act y d) +
      (if y = b then (1 : k) else 0) •
        deg3Word k a (dihedralQuandle3.act y c) (dihedralQuandle3.act y d) +
      (if y = a then (1 : k) else 0) •
        deg3Word k (dihedralQuandle3.act y b) (dihedralQuandle3.act y c)
          (dihedralQuandle3.act y d) := by
  unfold deg4Word deg3Word
  rw [skewDeriv_succ_tmul, skewDeriv_succ_tmul, skewDeriv_succ_tmul, skewDeriv_zero_tmul]
  simp only [rackPhiLin_single, Finsupp.single_apply, one_mul, TensorProduct.add_tmul, eq_comm]
  have h1 : ∀ (r : k) (u : TensorPow k (ZMod 3 →₀ k) 2) (v : ZMod 3 →₀ k),
      (r • u) ⊗ₜ[k] v = r • (u ⊗ₜ[k] v) := fun r u v => (TensorProduct.smul_tmul' r u v).symm
  have h2 : ∀ (r : k) (u : TensorPow k (ZMod 3 →₀ k) 1) (v : ZMod 3 →₀ k),
      (r • u) ⊗ₜ[k] v = r • (u ⊗ₜ[k] v) := fun r u v => (TensorProduct.smul_tmul' r u v).symm
  have h3 : ∀ (r : k) (v : ZMod 3 →₀ k),
      (r : TensorPow k (ZMod 3 →₀ k) 0) ⊗ₜ[k] v = r • ((1 : k) ⊗ₜ[k] v) := fun r v => by
    calc (r : TensorPow k (ZMod 3 →₀ k) 0) ⊗ₜ[k] v
        = (r • (1 : k)) ⊗ₜ[k] v := by simp
      _ = r • ((1 : k) ⊗ₜ[k] v) := (TensorProduct.smul_tmul' r (1 : k) v).symm
  rw [h3 (if y = a then (1 : k) else 0), h2, h2, h1, h1, h1]
  abel

lemma deg4AntiSym_expand (k : Type) [Field k]
    (pat : ZMod 3 → ZMod 3 → ZMod 3 → TensorPow k (ZMod 3 →₀ k) 4) :
    deg4AntiSym k pat =
      pat 0 1 2 - pat 0 2 1 - pat 1 0 2 + pat 1 2 0 + pat 2 0 1 - pat 2 1 0 := by
  let p0 : Equiv.Perm (ZMod 3) := 1
  let p1 : Equiv.Perm (ZMod 3) := Equiv.swap 1 2
  let p2 : Equiv.Perm (ZMod 3) := Equiv.swap 0 1
  let p3 : Equiv.Perm (ZMod 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let p4 : Equiv.Perm (ZMod 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  let p5 : Equiv.Perm (ZMod 3) := Equiv.swap 0 2
  have huniv : (Finset.univ : Finset (Equiv.Perm (ZMod 3))) = {p0, p1, p2, p3, p4, p5} := by
    decide
  have hs0 : Equiv.Perm.sign p0 = 1 := by decide
  have hs1 : Equiv.Perm.sign p1 = -1 := by decide
  have hs2 : Equiv.Perm.sign p2 = -1 := by decide
  have hs3 : Equiv.Perm.sign p3 = 1 := by decide
  have hs4 : Equiv.Perm.sign p4 = 1 := by decide
  have hs5 : Equiv.Perm.sign p5 = -1 := by decide
  have hnot0 : p0 ∉ ({p1, p2, p3, p4, p5} : Finset (Equiv.Perm (ZMod 3))) := by decide
  have hnot1 : p1 ∉ ({p2, p3, p4, p5} : Finset (Equiv.Perm (ZMod 3))) := by decide
  have hnot2 : p2 ∉ ({p3, p4, p5} : Finset (Equiv.Perm (ZMod 3))) := by decide
  have hnot3 : p3 ∉ ({p4, p5} : Finset (Equiv.Perm (ZMod 3))) := by decide
  have hnot4 : p4 ∉ ({p5} : Finset (Equiv.Perm (ZMod 3))) := by decide
  unfold deg4AntiSym
  rw [huniv, Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
    Finset.sum_insert hnot3, Finset.sum_insert hnot4, Finset.sum_singleton,
    hs0, hs1, hs2, hs3, hs4, hs5]
  have hp0 : p0 0 = 0 ∧ p0 1 = 1 ∧ p0 2 = 2 := by decide
  have hp1 : p1 0 = 0 ∧ p1 1 = 2 ∧ p1 2 = 1 := by decide
  have hp2 : p2 0 = 1 ∧ p2 1 = 0 ∧ p2 2 = 2 := by decide
  have hp3 : p3 0 = 1 ∧ p3 1 = 2 ∧ p3 2 = 0 := by decide
  have hp4 : p4 0 = 2 ∧ p4 1 = 0 ∧ p4 2 = 1 := by decide
  have hp5 : p5 0 = 2 ∧ p5 1 = 1 ∧ p5 2 = 0 := by decide
  rw [hp0.1, hp0.2.1, hp0.2.2, hp1.1, hp1.2.1, hp1.2.2, hp2.1, hp2.2.1, hp2.2.2,
    hp3.1, hp3.2.1, hp3.2.2, hp4.1, hp4.2.1, hp4.2.2, hp5.1, hp5.2.1, hp5.2.2]
  simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_smul, neg_smul]
  abel

/-- Coordinate functional `T^4(k 𝔻_3) →ₗ[k] k` extracting the coefficient of `a ⊗ b ⊗ c ⊗ d`. -/
noncomputable def evalWord4 (k : Type) [Field k] (a b c d : ZMod 3) :
    TensorPow k (ZMod 3 →₀ k) 4 →ₗ[k] k :=
  let f1 : TensorPow k (ZMod 3 →₀ k) 1 →ₗ[k] k :=
    TensorProduct.lift (((LinearMap.mul k k).flip.comp (Finsupp.lapply a)).flip)
  let f2 : TensorPow k (ZMod 3 →₀ k) 2 →ₗ[k] k :=
    TensorProduct.lift (((LinearMap.mul k k).comp f1).flip.comp (Finsupp.lapply b)).flip
  let f3 : TensorPow k (ZMod 3 →₀ k) 3 →ₗ[k] k :=
    TensorProduct.lift (((LinearMap.mul k k).comp f2).flip.comp (Finsupp.lapply c)).flip
  TensorProduct.lift (((LinearMap.mul k k).comp f3).flip.comp (Finsupp.lapply d)).flip

lemma evalWord4_deg4Word (k : Type) [Field k] (a b c d x y z w : ZMod 3) :
    evalWord4 k a b c d (deg4Word k x y z w) =
      (if a = x then (1 : k) else 0) * (if b = y then (1 : k) else 0) *
      (if c = z then (1 : k) else 0) * (if d = w then (1 : k) else 0) := by
  unfold evalWord4 deg4Word
  rw [TensorProduct.lift.tmul]
  simp only [LinearMap.flip_apply, LinearMap.comp_apply, Finsupp.lapply_apply]
  rw [TensorProduct.lift.tmul]
  simp only [LinearMap.flip_apply, LinearMap.comp_apply, Finsupp.lapply_apply]
  rw [TensorProduct.lift.tmul]
  simp only [LinearMap.flip_apply, LinearMap.comp_apply, Finsupp.lapply_apply]
  rw [TensorProduct.lift.tmul]
  simp [Finsupp.single_apply, eq_comm, mul_comm]

end Helpers

/-- Proof of Lemma 2.2: base change and injective braided functoriality. -/
theorem proof_lem_2_2_functoriality :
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
          nicholsDim (rackBraidMap k R) n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k K V _ _ _ _ _ B n
    exact nicholsDeg_baseChange (K := K) B.braid.toLinearMap n
  · intro k W V _ _ _ _ _ BW BV ι hι hbr n
    exact nicholsDeg_map_of_injective_braided BW.braid.toLinearMap BV.braid.toLinearMap ι hι hbr n
  · intro k X _ R S hS n
    let hom : (R.restrict S hS).Hom R := ⟨Subtype.val, fun _ _ => rfl⟩
    let ι : (S →₀ k) →ₗ[k] (X →₀ k) := Finsupp.lmapDomain k k hom.toFun
    have hι : Function.Injective ι := Finsupp.mapDomain_injective Subtype.val_injective
    have hbr := isBraidedMap_rack_hom (k := k) hom
    have hres := nicholsDeg_map_of_injective_braided
      (rackBraidMap k (R.restrict S hS)) (rackBraidMap k R) ι hι hbr n
    refine ⟨hres.1, ?_⟩
    intro _ _
    exact hres.2 inferInstance

/-- Proof of Lemma 2.3: exact right skew derivations, descent to `𝔅(X, 1)`, and the
`K!`-quandle-exponentiation identity. -/
theorem proof_lem_2_3_skew_deriv {k X : Type u} [Field k] (R : Rack X) :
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
            ((w.count c).factorial : k) • listTensor k (quandleStrip R c w))) := by
  have hsym_eq : ∀ [Fintype X] (n : ℕ) (z : TensorPow k (X →₀ k) (n + 1)),
      quantumSym (rackBraidMap k R) (n + 1) z =
        ∑ y : X,
          quantumSym (rackBraidMap k R) n (skewDeriv k R y n z) ⊗ₜ[k]
            Finsupp.single y (1 : k) := by
    intro _ n z
    conv_lhs => unfold quantumSym
    rw [LinearMap.comp_apply, rightMove_rack_eq_sum_skewDeriv, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact LinearMap.rTensor_tmul (X →₀ k) (quantumSym (rackBraidMap k R) n)
      (Finsupp.single y (1 : k)) (skewDeriv k R y n z)
  refine ⟨?_, ?_, hsym_eq, ?_, ?_⟩
  · intro x y _
    rw [skewDeriv_zero_tmul, one_mul, Finsupp.single_apply]
    by_cases h : x = y <;> simp [h, eq_comm]
  · intro y m n u v
    exact skewDeriv_product_rule R y m n u v
  · intro _ n z
    classical
    rw [hsym_eq]
    constructor
    · intro hz y
      let proj : TensorPow k (X →₀ k) (n + 1) →ₗ[k] TensorPow k (X →₀ k) n :=
        (TensorProduct.rid k (TensorPow k (X →₀ k) n)).toLinearMap.comp
          (LinearMap.lTensor (TensorPow k (X →₀ k) n) (Finsupp.lapply y))
      have h0 : proj (∑ y' : X,
          quantumSym (rackBraidMap k R) n (skewDeriv k R y' n z) ⊗ₜ[k]
            Finsupp.single y' (1 : k)) = 0 := by
        rw [hz, map_zero]
      rw [map_sum] at h0
      have hterm : ∀ y' : X,
          proj (quantumSym (rackBraidMap k R) n (skewDeriv k R y' n z) ⊗ₜ[k]
            Finsupp.single y' (1 : k)) =
          if y' = y then quantumSym (rackBraidMap k R) n (skewDeriv k R y' n z) else 0 := by
        intro y'
        simp only [proj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [LinearMap.lTensor_tmul, Finsupp.lapply_apply, TensorProduct.rid_tmul,
          Finsupp.single_apply]
        by_cases h : y' = y <;> simp [h]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
      exact h0
    · intro hy
      simp [hy]
  · intro _ c hc w
    have haux := skewDerivIter_quandle_exp_aux (k := k) R hc w
    refine ⟨haux.1, ?_⟩
    exact ⟨(quandleStripAux_length_add_count R c w 0).symm, haux.2 _⟩

/-- Proof of Proposition 6.3: explicit linearly independent degree-4 relations `R_1, R_2 ∈ ker(S_4)`
on `𝔻_3`, proving `𝔅(𝔻_3, 1)` is non-free. -/
theorem proof_prop_6_3_deg4_relations (k : Type) [Field k] [CharZero k] :
    quantumSym (rackBraidMap k dihedralQuandle3) 4 (d3Rel1 k) = 0 ∧
    quantumSym (rackBraidMap k dihedralQuandle3) 4 (d3Rel2 k) = 0 ∧
    LinearIndependent k ![d3Rel1 k, d3Rel2 k] ∧
    nicholsDim (rackBraidMap k dihedralQuandle3) 4 <
      Module.finrank k (TensorPow k (ZMod 3 →₀ k) 4) := by
  have hZ3 : ∀ y : ZMod 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  have hd3 :
      dihedralQuandle3.act 0 0 = 0 ∧ dihedralQuandle3.act 0 1 = 2 ∧ dihedralQuandle3.act 0 2 = 1 ∧
      dihedralQuandle3.act 1 0 = 2 ∧ dihedralQuandle3.act 1 1 = 1 ∧ dihedralQuandle3.act 1 2 = 0 ∧
      dihedralQuandle3.act 2 0 = 1 ∧ dihedralQuandle3.act 2 1 = 0 ∧ dihedralQuandle3.act 2 2 = 2 := by
    decide
  have hneZ :
      (0 : ZMod 3) ≠ 1 ∧ (0 : ZMod 3) ≠ 2 ∧ (1 : ZMod 3) ≠ 0 ∧
      (1 : ZMod 3) ≠ 2 ∧ (2 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 1 := by
    decide
  let P (y u v : ZMod 3) : TensorPow k (ZMod 3 →₀ k) 3 := deg3Word k v v y - deg3Word k u u y
  let Q (y u v : ZMod 3) : TensorPow k (ZMod 3 →₀ k) 3 := deg3Word k y u u - deg3Word k y v v
  let Z (y u v : ZMod 3) : TensorPow k (ZMod 3 →₀ k) 3 := deg3Word k v y u - deg3Word k u y v
  have hpiece : ∀ (y u v : ZMod 3),
      (y = 0 ∧ u = 1 ∧ v = 2) ∨ (y = 1 ∧ u = 2 ∧ v = 0) ∨ (y = 2 ∧ u = 0 ∧ v = 1) →
      skewDeriv k dihedralQuandle3 y 3 (deg4AntiSym k (fun a b _ => deg4Word k a a b b)) =
        (2 : k) • (P y u v - Q y u v) ∧
      skewDeriv k dihedralQuandle3 y 3 (deg4AntiSym k (fun a b _ => deg4Word k a b b a)) =
        P y u v + Q y u v + (2 : k) • Z y u v ∧
      skewDeriv k dihedralQuandle3 y 3 (deg4AntiSym k (fun a b c => deg4Word k a b a c)) =
        Q y u v + Z y u v ∧
      skewDeriv k dihedralQuandle3 y 3 (deg4AntiSym k (fun a b c => deg4Word k a b c b)) =
        P y u v + Z y u v := by
    intro y u v hyuv
    rcases hyuv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · simp only [deg4AntiSym_expand, map_add, map_sub]
        repeat rw [skewDeriv_deg4Word]
        simp only [hd3.1, hd3.2.1, hd3.2.2.1, hd3.2.2.2.1, hd3.2.2.2.2.1, hd3.2.2.2.2.2.1,
          hd3.2.2.2.2.2.2.1, hd3.2.2.2.2.2.2.2.1, hd3.2.2.2.2.2.2.2.2,
          hneZ.1, hneZ.2.1, hneZ.2.2.1, hneZ.2.2.2.1, hneZ.2.2.2.2.1, hneZ.2.2.2.2.2,
          ↓reduceIte, zero_smul, one_smul, add_zero, zero_add, P, Q, Z]
        module
  have hsd1 : ∀ y : ZMod 3, skewDeriv k dihedralQuandle3 y 3 (d3Rel1 k) = 0 := by
    intro y
    rcases hZ3 y with rfl | rfl | rfl
    · obtain ⟨_, h2, h3, h4⟩ := hpiece 0 1 2 (Or.inl ⟨rfl, rfl, rfl⟩)
      simp only [d3Rel1, map_sub, h2, h3, h4]; module
    · obtain ⟨_, h2, h3, h4⟩ := hpiece 1 2 0 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      simp only [d3Rel1, map_sub, h2, h3, h4]; module
    · obtain ⟨_, h2, h3, h4⟩ := hpiece 2 0 1 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      simp only [d3Rel1, map_sub, h2, h3, h4]; module
  have hsd2 : ∀ y : ZMod 3, skewDeriv k dihedralQuandle3 y 3 (d3Rel2 k) = 0 := by
    intro y
    rcases hZ3 y with rfl | rfl | rfl
    · obtain ⟨h1, h2, _, h4⟩ := hpiece 0 1 2 (Or.inl ⟨rfl, rfl, rfl⟩)
      simp only [d3Rel2, map_add, map_sub, map_smul, map_neg, h1, h2, h4]; module
    · obtain ⟨h1, h2, _, h4⟩ := hpiece 1 2 0 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      simp only [d3Rel2, map_add, map_sub, map_smul, map_neg, h1, h2, h4]; module
    · obtain ⟨h1, h2, _, h4⟩ := hpiece 2 0 1 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      simp only [d3Rel2, map_add, map_sub, map_smul, map_neg, h1, h2, h4]; module
  have hker_iff := (proof_lem_2_3_skew_deriv (k := k) dihedralQuandle3).2.2.2.1
  have hS1 : quantumSym (rackBraidMap k dihedralQuandle3) 4 (d3Rel1 k) = 0 := by
    rw [hker_iff]
    intro y
    rw [hsd1 y, map_zero]
  have hS2 : quantumSym (rackBraidMap k dihedralQuandle3) 4 (d3Rel2 k) = 0 := by
    rw [hker_iff]
    intro y
    rw [hsd2 y, map_zero]
  have he1_0110 : evalWord4 k 0 1 1 0 (d3Rel1 k) = 1 := by
    simp only [d3Rel1, deg4AntiSym_expand, map_add, map_sub]
    repeat rw [evalWord4_deg4Word]
    simp only [hneZ.1, hneZ.2.1, hneZ.2.2.1, hneZ.2.2.2.1, ↓reduceIte]
    norm_num
  have he1_0011 : evalWord4 k 0 0 1 1 (d3Rel1 k) = 0 := by
    simp only [d3Rel1, deg4AntiSym_expand, map_add, map_sub]
    repeat rw [evalWord4_deg4Word]
    simp only [hneZ.1, hneZ.2.1, hneZ.2.2.1, hneZ.2.2.2.1, ↓reduceIte]
    norm_num
  have he2_0011 : evalWord4 k 0 0 1 1 (d3Rel2 k) = -1 := by
    simp only [d3Rel2, deg4AntiSym_expand, map_add, map_sub, map_smul, map_neg, smul_eq_mul]
    repeat rw [evalWord4_deg4Word]
    simp only [hneZ.1, hneZ.2.1, hneZ.2.2.1, hneZ.2.2.2.1, ↓reduceIte]
    norm_num
  have hli : LinearIndependent k ![d3Rel1 k, d3Rel2 k] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • d3Rel1 k + g 1 • d3Rel2 k = 0 := by
      simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      have h0 := congrArg (evalWord4 k 0 0 1 1) hg'
      simp [he1_0011, he2_0011] at h0
      exact h0
    have hg0 : g 0 = 0 := by
      have h0 := congrArg (evalWord4 k 0 1 1 0) hg'
      simp [hg1, he1_0110] at h0
      exact h0
    intro i
    fin_cases i <;> assumption
  have hdim : nicholsDim (rackBraidMap k dihedralQuandle3) 4 <
      Module.finrank k (TensorPow k (ZMod 3 →₀ k) 4) := by
    have : Module.Finite k (TensorPow k (ZMod 3 →₀ k) 4) := tensorPow_finite 4
    have hne : d3Rel1 k ≠ 0 := by
      intro h0
      have := congrArg (evalWord4 k 0 1 1 0) h0
      simp [he1_0110] at this
    have hker_pos :
        0 < Module.finrank k (LinearMap.ker (quantumSym (rackBraidMap k dihedralQuandle3) 4)) := by
      have hmem : d3Rel1 k ∈ LinearMap.ker (quantumSym (rackBraidMap k dihedralQuandle3) 4) := hS1
      have : Nontrivial (LinearMap.ker (quantumSym (rackBraidMap k dihedralQuandle3) 4)) :=
        ⟨⟨⟨d3Rel1 k, hmem⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
      exact Module.finrank_pos
    have hadd := Submodule.finrank_quotient_add_finrank
      (LinearMap.ker (quantumSym (rackBraidMap k dihedralQuandle3) 4))
    change Module.finrank k
      (TensorPow k (ZMod 3 →₀ k) 4 ⧸ LinearMap.ker (quantumSym (rackBraidMap k dihedralQuandle3) 4)) <
      Module.finrank k (TensorPow k (ZMod 3 →₀ k) 4)
    omega
  exact ⟨hS1, hS2, hli, hdim⟩

end Nichols072
