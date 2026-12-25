/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Nichols072.Defs.PartitionsAndWords
public import Nichols072.Proofs.FunctorialityAndSkew
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.EReal.Operations
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

@[expose] public section

open scoped TensorProduct

namespace Nichols072

universe u

/-! ### 1. Finite-dimensionality of tensor powers and Nichols components -/

private lemma module_finite_tensorProduct {k M N : Type u} [Field k]
    [AddCommGroup M] [Module k M] [Module.Finite k M]
    [AddCommGroup N] [Module k N] [Module.Finite k N] :
    Module.Finite k (M ⊗[k] N) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k) (M := M)
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := k) (M := N)
  refine ⟨⟨(s ×ˢ t).image (fun p => p.1 ⊗ₜ[k] p.2), ?_⟩⟩
  rw [eq_top_iff]
  intro z _
  refine TensorProduct.inductionOn z ?_ (fun _ _ hx hy => Submodule.add_mem _ hx hy)
  intro m n
  have hm : m ∈ Submodule.span k (s : Set M) := by rw [hs]; trivial
  have hn : n ∈ Submodule.span k (t : Set N) := by rw [ht]; trivial
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy => by rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ hx hy)
    (fun r x _ hx => by rw [← TensorProduct.smul_tmul']; exact Submodule.smul_mem _ r hx) hm
  intro x hx
  refine Submodule.span_induction ?_ (by simp)
    (fun y₁ y₂ _ _ hy₁ hy₂ => by rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hy₁ hy₂)
    (fun r y _ hy => by rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ r hy) hn
  intro y hy
  apply Submodule.subset_span
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)

private lemma module_finite_tensorPow {k Y : Type u} [Field k] [Fintype Y] :
    ∀ n : ℕ, Module.Finite k (TensorPow k (Y →₀ k) n)
  | 0 => Module.Finite.self k
  | n + 1 => by
    have : Module.Finite k (TensorPow k (Y →₀ k) n) := module_finite_tensorPow n
    have : Module.Finite k (Y →₀ k) := Module.Finite.of_basis (Finsupp.basisSingleOne)
    exact module_finite_tensorProduct

private lemma module_finite_nicholsDeg {k Y : Type u} [Field k] [Fintype Y]
    (R : Rack Y) (n : ℕ) : Module.Finite k (NicholsDeg (rackBraidMap k R) n) := by
  have : Module.Finite k (TensorPow k (Y →₀ k) n) := module_finite_tensorPow n
  exact Module.Finite.quotient k _

lemma wordSubspaceDim_le_nicholsDim {k Y : Type u} [Field k] [Fintype Y]
    (R : Rack Y) (c : Y) (n : ℕ) :
    wordSubspaceDim k R c n ≤ nicholsDim (rackBraidMap k R) n := by
  have : Module.Finite k (NicholsDeg (rackBraidMap k R) n) := module_finite_nicholsDeg R n
  exact Submodule.finrank_le (wordSubspace k R c n)

/-! ### 2. `tensorPowCast`, `listTensor`, `wordTensor`, and `derivList` -/

private lemma qr_tensorPowCast_rfl {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    {n : ℕ} (z : TensorPow k V n) :
    tensorPowCast (rfl : n = n) z = z := rfl

private lemma qr_tensorPowCast_trans {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    {m n p : ℕ} (h1 : m = n) (h2 : n = p) (z : TensorPow k V m) :
    tensorPowCast h2 (tensorPowCast h1 z) = tensorPowCast (h1.trans h2) z := by
  subst h1; subst h2; rfl

private lemma tensorPowCast_tmul {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    {m n : ℕ} (h : m = n) (u : TensorPow k V m) (v : V) :
    tensorPowCast (congrArg Nat.succ h) (u ⊗ₜ[k] v) = (tensorPowCast h u) ⊗ₜ[k] v := by
  subst h; rfl

private lemma listTensor_nil {k Y : Type u} [Field k] :
    listTensor k ([] : List Y) = (1 : k) := rfl

private lemma length_append_singleton {Y : Type*} (u : List Y) (x : Y) :
    (u ++ [x]).length = u.length + 1 := by
  simp

private lemma listTensor_concat {k Y : Type u} [Field k] (u : List Y) (x : Y) :
    tensorPowCast (length_append_singleton u x) (listTensor k (u ++ [x])) =
      listTensor k u ⊗ₜ[k] Finsupp.single x (1 : k) := by
  have hlen : (u ++ [x]).length = u.length + 1 := length_append_singleton u x
  have h1 : ∀ (n : ℕ) (w : Fin n → Y) (m : ℕ) (h : n = m),
      tensorPowCast h (wordTensor k w) = wordTensor k (fun i : Fin m => w (i.cast h.symm)) := by
    intro n w m h
    subst h
    rfl
  unfold listTensor
  rw [h1 _ _ _ hlen]
  change wordTensor k (Fin.init (fun i : Fin (u.length + 1) => (u ++ [x]).get (i.cast hlen.symm))) ⊗ₜ[k]
      Finsupp.single ((u ++ [x]).get ((Fin.last u.length).cast hlen.symm)) (1 : k) =
    wordTensor k (fun i : Fin u.length => u.get i) ⊗ₜ[k] Finsupp.single x (1 : k)
  congr 1
  · congr 1
    funext i
    simp only [Fin.init, Fin.castSucc, Fin.cast, List.get_eq_getElem]
    exact List.getElem_append_left i.isLt
  · congr 1
    simp only [Fin.last, Fin.cast, List.get_eq_getElem]
    rw [List.getElem_append_right le_rfl]
    simp

private lemma wordTensor_eq_listTensor {k Y : Type u} [Field k] {n : ℕ} (w : Fin n → Y) :
    wordTensor k w = tensorPowCast (List.length_ofFn (f := w)) (listTensor k (List.ofFn w)) := by
  have hlen : (List.ofFn w).length = n := List.length_ofFn
  have h1 : ∀ (m : ℕ) (f : Fin m → Y) (h : m = n),
      tensorPowCast h (wordTensor k f) = wordTensor k (fun i : Fin n => f (i.cast h.symm)) := by
    intro m f h; subst h; rfl
  unfold listTensor
  rw [h1 _ _ hlen]
  congr 1
  funext i
  simp [List.get_eq_getElem]

private lemma qr_skewDeriv_zero_tmul {k Y : Type u} [Field k] [DecidableEq Y]
    (R : Rack Y) (y : Y) (c : k) (x : Y) :
    skewDeriv k R y 0 (c ⊗ₜ[k] Finsupp.single x (1 : k)) =
      if y = x then c else 0 := by
  have h1 : c ⊗ₜ[k] Finsupp.single x (1 : k) = c • ((1 : k) ⊗ₜ[k] Finsupp.single x (1 : k)) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h1, map_smul, (proof_lem_2_3_skew_deriv R).1 x y]
  split_ifs <;> simp

private lemma qr_skewDeriv_succ_tmul {k Y : Type u} [Field k] [DecidableEq Y]
    (R : Rack Y) (y : Y) (n : ℕ) (u : TensorPow k (Y →₀ k) (n + 1)) (x : Y) :
    skewDeriv k R y (n + 1) (u ⊗ₜ[k] Finsupp.single x (1 : k)) =
      (if x = y then u else 0) +
        skewDeriv k R y n u ⊗ₜ[k] Finsupp.single (R.act y x) (1 : k) := by
  change (Finsupp.single x (1 : k) y) • u +
      (skewDeriv k R y n u) ⊗ₜ[k] (Finsupp.lmapDomain k k (R.act y) (Finsupp.single x (1 : k))) = _
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.single_apply]
  split_ifs with h <;> simp [h]

/-- Explicit list of words produced by applying `∂_y` to a word `w : List Y`. -/
private def derivList {Y : Type*} (R : Rack Y) [DecidableEq Y] (y : Y) : List Y → List (List Y)
  | [] => []
  | x :: xs =>
    (if x = y then [xs.map (R.act y)] else []) ++
      (derivList R y xs).map (fun t => x :: t)

private lemma derivList_concat {Y : Type*} (R : Rack Y) [DecidableEq Y] (y : Y)
    (u : List Y) (x : Y) :
    derivList R y (u ++ [x]) =
      (derivList R y u).map (fun t => t ++ [R.act y x]) ++ (if x = y then [u] else []) := by
  induction u with
  | nil =>
    simp [derivList]
  | cons a u ih =>
    simp only [List.cons_append, derivList, ih, List.map_append, List.map_map]
    split_ifs <;> simp [Function.comp_def]

private lemma derivList_length {Y : Type*} (R : Rack Y) [DecidableEq Y] (y : Y) :
    ∀ (w : List Y) (t : List Y), t ∈ derivList R y w → t.length + 1 = w.length
  | [], _, ht => by simp [derivList] at ht
  | x :: xs, t, ht => by
    simp only [derivList, List.mem_append, List.mem_map] at ht
    rcases ht with h1 | ⟨t', ht', rfl⟩
    · split_ifs at h1 with hxy
      · simp only [List.mem_singleton] at h1
        subst h1
        simp
      · simp at h1
    · have ih := derivList_length R y xs t' ht'
      simp [ih]

private noncomputable def sumListTensors {k Y : Type u} [Field k] (n : ℕ) :
    (L : List (List Y)) → (∀ t ∈ L, t.length = n) → TensorPow k (Y →₀ k) n
  | [], _ => 0
  | t :: ts, h =>
    tensorPowCast (h t (List.mem_cons_self ..)) (listTensor k t) +
      sumListTensors n ts (fun s hs => h s (List.mem_cons_of_mem _ hs))

private lemma sumListTensors_append {k Y : Type u} [Field k] (n : ℕ)
    (L₁ L₂ : List (List Y)) (h : ∀ t ∈ L₁ ++ L₂, t.length = n) :
    sumListTensors (k := k) n (L₁ ++ L₂) h =
      sumListTensors (k := k) n L₁ (fun t ht => h t (List.mem_append_left _ ht)) +
        sumListTensors (k := k) n L₂ (fun t ht => h t (List.mem_append_right _ ht)) := by
  induction L₁ with
  | nil => simp [sumListTensors]
  | cons t ts ih =>
    simp only [List.cons_append, sumListTensors]
    rw [ih (fun s hs => h s (List.mem_cons_of_mem _ hs)), add_assoc]

private lemma sumListTensors_map_concat {k Y : Type u} [Field k] (n : ℕ)
    (L : List (List Y)) (z : Y) (h : ∀ t ∈ L, t.length = n) :
    sumListTensors (k := k) (n + 1) (L.map (fun t => t ++ [z]))
        (fun s hs => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
          simp [h t ht]) =
      (sumListTensors (k := k) n L h) ⊗ₜ[k] Finsupp.single z (1 : k) := by
  induction L with
  | nil => simp [sumListTensors]
  | cons t ts ih =>
    simp only [List.map_cons, sumListTensors, TensorProduct.add_tmul]
    rw [ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]
    congr 1
    have ht : t.length = n := h t (List.mem_cons_self ..)
    have h1 : (t ++ [z]).length = n + 1 := by simp [ht]
    calc tensorPowCast h1 (listTensor k (t ++ [z]))
        = tensorPowCast (congrArg Nat.succ ht)
            (tensorPowCast (length_append_singleton t z) (listTensor k (t ++ [z]))) := by
          rw [qr_tensorPowCast_trans]
      _ = tensorPowCast (congrArg Nat.succ ht) (listTensor k t ⊗ₜ[k] Finsupp.single z (1 : k)) := by
          rw [listTensor_concat]
      _ = (tensorPowCast ht (listTensor k t)) ⊗ₜ[k] Finsupp.single z (1 : k) :=
          tensorPowCast_tmul ht _ _

private lemma map_sumListTensors {k Y : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module k M]
    (n : ℕ) (f : TensorPow k (Y →₀ k) n →ₗ[k] M)
    (L : List (List Y)) (h : ∀ t ∈ L, t.length = n) :
    f (sumListTensors (k := k) n L h) =
      (L.attach.map (fun ⟨t, ht⟩ => f (tensorPowCast (h t ht) (listTensor k t)))).sum := by
  induction L with
  | nil => simp [sumListTensors]
  | cons t ts ih =>
    simp only [sumListTensors, map_add, List.attach_cons, List.map_cons, List.sum_cons, List.map_map]
    rw [ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]
    rfl

private lemma skewDeriv_listTensor {k Y : Type u} [Field k] [DecidableEq Y]
    (R : Rack Y) (y : Y) (w : List Y) :
    ∀ (n : ℕ) (hw : w.length = n + 1),
      skewDeriv k R y n (tensorPowCast hw (listTensor k w)) =
        sumListTensors (k := k) n (derivList R y w)
          (fun t ht => Nat.succ.inj ((derivList_length R y w t ht).trans hw)) := by
  induction w using List.reverseRecOn with
  | nil =>
    intro n hw; simp at hw
  | append_singleton u x ih =>
    intro n hw
    have hu_len : u.length = n := by
      have : (u ++ [x]).length = u.length + 1 := length_append_singleton u x
      omega
    have hcast : tensorPowCast hw (listTensor k (u ++ [x])) =
        (tensorPowCast hu_len (listTensor k u)) ⊗ₜ[k] Finsupp.single x (1 : k) := by
      calc tensorPowCast hw (listTensor k (u ++ [x]))
          = tensorPowCast (congrArg Nat.succ hu_len)
              (tensorPowCast (length_append_singleton u x) (listTensor k (u ++ [x]))) := by
            rw [qr_tensorPowCast_trans]
        _ = tensorPowCast (congrArg Nat.succ hu_len)
              (listTensor k u ⊗ₜ[k] Finsupp.single x (1 : k)) := by
            rw [listTensor_concat]
        _ = (tensorPowCast hu_len (listTensor k u)) ⊗ₜ[k] Finsupp.single x (1 : k) :=
            tensorPowCast_tmul hu_len _ _
    rw [hcast]
    cases n with
    | zero =>
      have hu_nil : u = [] := List.eq_nil_of_length_eq_zero hu_len
      subst hu_nil
      rw [qr_tensorPowCast_rfl, listTensor_nil, qr_skewDeriv_zero_tmul]
      simp only [List.nil_append, derivList]
      by_cases hxy : x = y
      · subst hxy
        simp [sumListTensors, listTensor_nil]
        rfl
      · have hyx : y ≠ x := Ne.symm hxy
        simp [hxy, hyx, sumListTensors]
    | succ m =>
      rw [qr_skewDeriv_succ_tmul, ih m hu_len]
      have hdl := derivList_concat R y u x
      have hsum_eq :
          sumListTensors (k := k) (m + 1) (derivList R y (u ++ [x]))
            (fun t ht => Nat.succ.inj ((derivList_length R y (u ++ [x]) t ht).trans hw)) =
          sumListTensors (k := k) (m + 1)
            ((derivList R y u).map (fun t => t ++ [R.act y x]) ++ (if x = y then [u] else []))
            (fun t ht => Nat.succ.inj ((derivList_length R y (u ++ [x]) t (hdl ▸ ht)).trans hw)) := by
        congr 1
      rw [hsum_eq, sumListTensors_append]
      have h1 : (if x = y then (tensorPowCast hu_len) (listTensor k u) else 0) =
          sumListTensors (k := k) (m + 1) (if x = y then [u] else [])
            (fun t ht => Nat.succ.inj ((derivList_length R y (u ++ [x]) t
              (hdl ▸ List.mem_append_right _ ht)).trans hw)) := by
        split_ifs with hxy
        · simp [sumListTensors]
        · simp [sumListTensors]
      have h2 :
          sumListTensors (k := k) m (derivList R y u)
              (fun t ht => Nat.succ.inj ((derivList_length R y u t ht).trans hu_len)) ⊗ₜ[k]
            Finsupp.single (R.act y x) (1 : k) =
          sumListTensors (k := k) (m + 1) ((derivList R y u).map (fun t => t ++ [R.act y x]))
            (fun t ht => Nat.succ.inj ((derivList_length R y (u ++ [x]) t
              (hdl ▸ List.mem_append_left _ ht)).trans hw)) :=
        (sumListTensors_map_concat (k := k) m (derivList R y u) (R.act y x)
          (fun t ht => Nat.succ.inj ((derivList_length R y u t ht).trans hu_len))).symm
      rw [h1, h2]
      exact add_comm _ _

/-! ### 3. Descent of `skewDeriv` and `Φ_k` to `NicholsDeg` -/

private noncomputable def nicholsSkewDeriv {k Y : Type u} [Field k] [Fintype Y]
    (R : Rack Y) (y : Y) (n : ℕ) :
    NicholsDeg (rackBraidMap k R) (n + 1) →ₗ[k] NicholsDeg (rackBraidMap k R) n :=
  Submodule.mapQ
    (LinearMap.ker (quantumSym (rackBraidMap k R) (n + 1)))
    (LinearMap.ker (quantumSym (rackBraidMap k R) n))
    (skewDeriv k R y n)
    (by
      intro z hz
      rw [LinearMap.mem_ker] at hz
      rw [Submodule.mem_comap, LinearMap.mem_ker]
      exact ((proof_lem_2_3_skew_deriv R).2.2.2.1 n z).mp hz y)

private lemma nicholsSkewDeriv_proj {k Y : Type u} [Field k] [Fintype Y]
    (R : Rack Y) (y : Y) (n : ℕ) (z : TensorPow k (Y →₀ k) (n + 1)) :
    nicholsSkewDeriv R y n (nicholsProj (rackBraidMap k R) (n + 1) z) =
      nicholsProj (rackBraidMap k R) n (skewDeriv k R y n z) := rfl

private noncomputable def nicholsSkewDerivIter {k Y : Type u} [Field k] [Fintype Y]
    (R : Rack Y) (y : Y) :
    (m n : ℕ) → NicholsDeg (rackBraidMap k R) (n + m) →ₗ[k] NicholsDeg (rackBraidMap k R) n
  | 0, _ => LinearMap.id
  | m + 1, n => (nicholsSkewDerivIter R y m n).comp (nicholsSkewDeriv R y (n + m))

private lemma nicholsSkewDerivIter_proj {k Y : Type u} [Field k] [Fintype Y]
    (R : Rack Y) (y : Y) :
    ∀ (m n : ℕ) (z : TensorPow k (Y →₀ k) (n + m)),
      nicholsSkewDerivIter R y m n (nicholsProj (rackBraidMap k R) (n + m) z) =
        nicholsProj (rackBraidMap k R) n (skewDerivIter k R y m n z)
  | 0, _, _ => rfl
  | m + 1, n, z => by
    change nicholsSkewDerivIter R y m n (nicholsSkewDeriv R y (n + m) (nicholsProj _ _ z)) = _
    rw [nicholsSkewDeriv_proj, nicholsSkewDerivIter_proj R y m n]
    rfl

private noncomputable def nicholsCast {k Y : Type u} [Field k]
    (R : Rack Y) {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    NicholsDeg (rackBraidMap k R) n₁ ≃ₗ[k] NicholsDeg (rackBraidMap k R) n₂ :=
  h ▸ LinearEquiv.refl k _

private lemma nicholsCast_proj {k Y : Type u} [Field k]
    (R : Rack Y) {n₁ n₂ : ℕ} (h : n₁ = n₂) (z : TensorPow k (Y →₀ k) n₁) :
    nicholsCast R h (nicholsProj (rackBraidMap k R) n₁ z) =
      nicholsProj (rackBraidMap k R) n₂ (tensorPowCast h z) := by
  subst h; rfl

/-- Decoding operator `Φ_{k', m} = (1 / k'!) ∂_c^{k'} ∘ ∂_a : 𝔅^n(Y, 1) → 𝔅^m(Y, 1)`
for `n = m + k' + 1`. -/
private noncomputable def decodeOp {k Y : Type u} [Field k] [Fintype Y]
    (R : Rack Y) (a c : Y) {n m k' : ℕ} (h : n = m + k' + 1) :
    NicholsDeg (rackBraidMap k R) n →ₗ[k] NicholsDeg (rackBraidMap k R) m :=
  (((k'.factorial : k)⁻¹) •
    ((nicholsSkewDerivIter R c k' m).comp (nicholsSkewDeriv R a (m + k')))).comp
      (nicholsCast R h).toLinearMap

/-! ### 4. Step 1 & Step 2: Consecutive covering, word encoding, and filtration recursion -/

private lemma count_map_of_injective {Y : Type*} [DecidableEq Y] {f : Y → Y}
    (hf : Function.Injective f) (b : Y) (w : List Y) :
    (w.map f).count (f b) = w.count b := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, ih]
    by_cases h : x = b
    · subst h; simp
    · have hne : f x ≠ f b := fun heq => h (hf heq)
      simp [h, hne]

private lemma derivList_count_c_le {Y : Type*} [DecidableEq Y]
    (R : Rack Y) (a b : Y) :
    ∀ (w : List Y), (∀ z ∈ w, z ≠ R.act a b) →
      ∀ t ∈ derivList R a w, t.count (R.act a b) ≤ w.count b
  | [], _, _, ht => by simp [derivList] at ht
  | x :: xs, hw, t, ht => by
    have hxc : x ≠ R.act a b := hw x (List.mem_cons_self ..)
    have hxs : ∀ z ∈ xs, z ≠ R.act a b := fun z hz => hw z (List.mem_cons_of_mem _ hz)
    simp only [derivList, List.mem_append, List.mem_map] at ht
    rcases ht with h1 | ⟨t', ht', rfl⟩
    · split_ifs at h1 with hxa
      · simp only [List.mem_singleton] at h1
        subst h1
        rw [count_map_of_injective (R.left_bijective a).1 b xs]
        simp only [List.count_cons]
        omega
      · simp at h1
    · have ih := derivList_count_c_le R a b xs hxs t' ht'
      simp only [List.count_cons, beq_false_of_ne hxc, Bool.false_eq_true, ↓reduceIte]
      omega

private lemma quandleStripAux_replicate {Y : Type*} [DecidableEq Y]
    (R : Rack Y) (c : Y) : ∀ (acc r : ℕ), quandleStripAux R c acc (List.replicate r c) = []
  | _, 0 => rfl
  | acc, r + 1 => by
    simp only [List.replicate_succ, quandleStripAux, ↓reduceIte]
    exact quandleStripAux_replicate R c (acc + 1) r

private lemma phi_iter_apply {Y : Type*} (R : Rack Y) (c : Y) :
    ∀ (r : ℕ) (x : Y), ((R.phi c ^ r : Equiv.Perm Y)) x = (R.act c)^[r] x
  | 0, x => rfl
  | r + 1, x => by
    rw [pow_succ', Equiv.Perm.mul_apply, phi_iter_apply R c r, Function.iterate_succ_apply']
    rfl

private lemma phi_iter_fix {Y : Type*} (R : Rack Y) (c : Y) (hcc : R.act c c = c) :
    ∀ r : ℕ, (R.act c)^[r] c = c
  | 0 => rfl
  | r + 1 => by rw [Function.iterate_succ_apply, hcc, phi_iter_fix R c hcc r]

private lemma encode_step {Y : Type*} (R : Rack Y) (hq : R.IsQuandle) (a b : Y)
    (heng : R.act (R.act a b) (R.act a (R.act a b)) ≠ R.act a (R.act a b))
    (r : ℕ) (x : Y) (hxc : x ≠ R.act a b) :
    (∃ u : Y, u ≠ b ∧ u ≠ R.act a b ∧ (R.act (R.act a b))^[r] (R.act a u) = x) ∨
    (∃ u : Y, u ≠ b ∧ u ≠ R.act a b ∧ (R.act (R.act a b))^[r + 1] (R.act a u) = x) := by
  let c := R.act a b
  let e := R.act a c
  have hcover : x ≠ (R.act c)^[r] e ∨ x ≠ (R.act c)^[r + 1] e := by
    by_contra hboth
    push Not at hboth
    have heq : (R.act c)^[r] e = (R.act c)^[r] (R.act c e) := by
      rw [← hboth.1, hboth.2, Function.iterate_succ_apply]
    have hinj : Function.Injective ((R.act c)^[r]) := ((R.left_bijective c).1).iterate r
    exact heng (hinj heq).symm
  have hmake : ∀ (t : ℕ), x ≠ (R.act c)^[t] e →
      ∃ u : Y, u ≠ b ∧ u ≠ c ∧ (R.act c)^[t] (R.act a u) = x := by
    intro t hxt
    let y : Y := ((R.phi c ^ t : Equiv.Perm Y).symm) x
    let u : Y := (R.phi a).symm y
    have hau : R.act a u = y := (R.phi a).apply_symm_apply y
    have hcy : (R.act c)^[t] y = x := by
      rw [← phi_iter_apply R c t y]
      exact (R.phi c ^ t).apply_symm_apply x
    refine ⟨u, ?_, ?_, by rw [hau, hcy]⟩
    · intro hub
      rw [hub] at hau
      have hyc : y = c := hau.symm
      rw [hyc, phi_iter_fix R c (hq c) t] at hcy
      exact hxc hcy.symm
    · intro huc
      rw [huc] at hau
      have hye : y = e := hau.symm
      rw [hye] at hcy
      exact hxt hcy.symm
  rcases hcover with h1 | h2
  · exact Or.inl (hmake r h1)
  · exact Or.inr (hmake (r + 1) h2)

/-- Constructive encoding of a `c`-free word `v` of length `m ≤ rem` into a `c`-free tail
with exact `b`-count `rem` whose `quandleStripAux R c acc (tail.map (R.act a))` recovers `v`. -/
private lemma exists_encoded_tail {Y : Type*} [DecidableEq Y]
    (R : Rack Y) (hq : R.IsQuandle) (a b : Y)
    (hcb : R.act a b ≠ b)
    (heng : R.act (R.act a b) (R.act a (R.act a b)) ≠ R.act a (R.act a b)) :
    ∀ (v : List Y) (acc rem : ℕ),
      (∀ x ∈ v, x ≠ R.act a b) → v.length ≤ rem →
      ∃ tail : List Y,
        tail.length = v.length + rem ∧
        (∀ z ∈ tail, z ≠ R.act a b) ∧
        tail.count b = rem ∧
        quandleStripAux R (R.act a b) acc (tail.map (R.act a)) = v := by
  intro v
  induction v with
  | nil =>
    intro acc rem _ _
    refine ⟨List.replicate rem b, by simp, ?_, ?_, ?_⟩
    · intro z hz
      rw [List.mem_replicate] at hz
      exact hz.2 ▸ hcb.symm
    · simp
    · rw [List.map_replicate]
      exact quandleStripAux_replicate R (R.act a b) acc rem
  | cons x xs ih =>
    intro acc rem hv hrem
    have hxc : x ≠ R.act a b := hv x (List.mem_cons_self ..)
    have hxs : ∀ z ∈ xs, z ≠ R.act a b := fun z hz => hv z (List.mem_cons_of_mem _ hz)
    have hlen_le : xs.length ≤ rem := by simp at hrem; omega
    rcases encode_step R hq a b heng acc x hxc with
      ⟨u, hub, huc, hux⟩ | ⟨u, hub, huc, hux⟩
    · obtain ⟨rest, hlen, hno, hcnt, hstrip⟩ := ih acc rem hxs hlen_le
      refine ⟨u :: rest, ?_, ?_, ?_, ?_⟩
      · simp [hlen]; omega
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact huc
        · exact hno z hz'
      · simp [List.count_cons, beq_false_of_ne hub, hcnt]
      · simp only [List.map_cons, quandleStripAux]
        have hne : R.act a u ≠ R.act a b := fun heq => hub ((R.left_bijective a).1 heq)
        simp [hne, hux, hstrip]
    · have hrem1 : xs.length ≤ rem - 1 := by simp at hrem; omega
      have hrem_pos : 1 ≤ rem := by simp at hrem; omega
      obtain ⟨rest, hlen, hno, hcnt, hstrip⟩ := ih (acc + 1) (rem - 1) hxs hrem1
      refine ⟨b :: u :: rest, ?_, ?_, ?_, ?_⟩
      · simp [hlen]; omega
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hcb.symm
        · rcases List.mem_cons.mp hz' with rfl | hz''
          · exact huc
          · exact hno z hz''
      · simp only [List.count_cons, beq_self_eq_true, beq_false_of_ne hub, Bool.false_eq_true,
          ↓reduceIte, hcnt]
        omega
      · simp only [List.map_cons, quandleStripAux, ↓reduceIte]
        have hne : R.act a u ≠ R.act a b := fun heq => hub ((R.left_bijective a).1 heq)
        simp [hne, hux, hstrip]

/-- Filtration subspace `W_{n, k} = span {π(w) : w ∈ S^n, #_b(w) ≤ k}` inside `𝔅^n(Y, 1)`. -/
private noncomputable def filtSubspace {k Y : Type u} [Field k] [DecidableEq Y]
    (R : Rack Y) (b c : Y) (n k' : ℕ) :
    Submodule k (NicholsDeg (rackBraidMap k R) n) :=
  Submodule.span k
    {v | ∃ w : Fin n → Y, (∀ i, w i ≠ c) ∧
      (Finset.univ.filter (fun i => w i = b)).card ≤ k' ∧
      v = nicholsProj (rackBraidMap k R) n (wordTensor k w)}

private lemma filtSubspace_mono {k Y : Type u} [Field k] [DecidableEq Y]
    (R : Rack Y) (b c : Y) (n : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    filtSubspace (k := k) R b c n k₁ ≤ filtSubspace (k := k) R b c n k₂ := by
  apply Submodule.span_mono
  rintro v ⟨w, hwc, hcnt, rfl⟩
  exact ⟨w, hwc, le_trans hcnt h, rfl⟩

private lemma filtSubspace_le_wordSubspace {k Y : Type u} [Field k] [DecidableEq Y]
    (R : Rack Y) (b c : Y) (n k' : ℕ) :
    filtSubspace (k := k) R b c n k' ≤ wordSubspace k R c n := by
  apply Submodule.span_mono
  rintro v ⟨w, hwc, _, rfl⟩
  exact ⟨w, hwc, rfl⟩

private lemma list_ofFn_count_eq {Y : Type*} [DecidableEq Y] {n : ℕ} (w : Fin n → Y) (b : Y) :
    (List.ofFn w).count b = (Finset.univ.filter (fun i => w i = b)).card := by
  rw [List.count_eq_length_filter]
  have h1 : (List.ofFn w).filter (· == b) =
      ((List.finRange n).filter (fun i => w i == b)).map w := by
    rw [List.ofFn_eq_map, List.filter_map]
    rfl
  rw [h1, List.length_map]
  have hnd : ((List.finRange n).filter (fun i => w i == b)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

private lemma decodeOp_vanish_on_prev {k Y : Type u} [Field k] [Fintype Y] [DecidableEq Y]
    (R : Rack Y) (hq : R.IsQuandle) (a b : Y) {n m k' : ℕ} (h : n = m + k' + 1) (hk' : 1 ≤ k') :
    ∀ v ∈ filtSubspace (k := k) R b (R.act a b) n (k' - 1),
      decodeOp (k := k) R a (R.act a b) h v = 0 := by
  intro v hv
  refine Submodule.span_induction ?_ (map_zero _) (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun r x _ hx => by rw [map_smul, hx, smul_zero]) hv
  rintro _ ⟨w, hwc, hcnt, rfl⟩
  have hcast_eq : nicholsCast R h (nicholsProj (rackBraidMap k R) n (wordTensor k w)) =
      nicholsProj (rackBraidMap k R) (m + k' + 1)
        (tensorPowCast ((List.length_ofFn (f := w)).trans h) (listTensor k (List.ofFn w))) := by
    rw [wordTensor_eq_listTensor, nicholsCast_proj, qr_tensorPowCast_trans]
  change ((k'.factorial : k)⁻¹) •
    nicholsSkewDerivIter R (R.act a b) k' m
      (nicholsSkewDeriv R a (m + k')
        (nicholsCast R h (nicholsProj (rackBraidMap k R) n (wordTensor k w)))) = 0
  rw [hcast_eq, nicholsSkewDeriv_proj, nicholsSkewDerivIter_proj]
  rw [skewDeriv_listTensor R a (List.ofFn w) (m + k') ((List.length_ofFn (f := w)).trans h)]
  rw [map_sumListTensors]
  have hall_zero : ∀ x ∈ (derivList R a (List.ofFn w)).attach.map
      (fun ⟨t, ht⟩ => skewDerivIter k R (R.act a b) k' m
        (tensorPowCast (Nat.succ.inj ((derivList_length R a (List.ofFn w) t ht).trans
          ((List.length_ofFn (f := w)).trans h))) (listTensor k t))), x = 0 := by
    intro x hx
    obtain ⟨⟨t, ht⟩, _, rfl⟩ := List.mem_map.mp hx
    have hw_no_c : ∀ z ∈ List.ofFn w, z ≠ R.act a b := by
      intro z hz
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      exact hwc i
    have ht_cnt : t.count (R.act a b) < k' := by
      have h1 := derivList_count_c_le R a b (List.ofFn w) hw_no_c t ht
      rw [list_ofFn_count_eq w b] at h1
      omega
    exact ((proof_lem_2_3_skew_deriv R).2.2.2.2 (R.act a b) (hq (R.act a b)) t).1 k' m ht_cnt _
  rw [List.sum_eq_zero hall_zero, map_zero, smul_zero]

private lemma decodeOp_surj_wordSubspace {k Y : Type u} [Field k] [CharZero k] [Fintype Y]
    [DecidableEq Y]
    (R : Rack Y) (hq : R.IsQuandle) (a b : Y)
    (hcb : R.act a b ≠ b)
    (heng : R.act (R.act a b) (R.act a (R.act a b)) ≠ R.act a (R.act a b))
    {n m k' : ℕ} (h : n = m + k' + 1) (hmk : m + 1 ≤ k') :
    wordSubspace k R (R.act a b) m ≤
      LinearMap.range ((decodeOp (k := k) R a (R.act a b) h).domRestrict
        (filtSubspace (k := k) R b (R.act a b) n k')) := by
  have hab : a ≠ b := by
    intro heq; subst heq; exact hcb (hq a)
  have hac : a ≠ R.act a b := by
    intro heq
    have : R.act a a = R.act a b := (hq a).trans heq
    exact hab ((R.left_bijective a).1 this)
  rw [wordSubspace, Submodule.span_le]
  rintro _ ⟨v, hvc, rfl⟩
  let vl : List Y := List.ofFn v
  have hvl_len : vl.length = m := List.length_ofFn
  have hvl_noc : ∀ x ∈ vl, x ≠ R.act a b := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hvc i
  obtain ⟨tail, htail_len, htail_noc, htail_cnt, htail_strip⟩ :=
    exists_encoded_tail R hq a b hcb heng vl 1 (k' - 1) hvl_noc (by omega)
  let wl : List Y := a :: b :: tail
  have hwl_len : wl.length = n := by
    simp only [wl, List.length_cons, htail_len, hvl_len]
    omega
  have hwl_noc : ∀ z ∈ wl, z ≠ R.act a b := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz1
    · exact hac
    · rcases List.mem_cons.mp hz1 with rfl | hz2
      · exact hcb.symm
      · exact htail_noc z hz2
  have hwl_cnt : wl.count b = k' := by
    simp only [wl, List.count_cons, beq_false_of_ne hab, beq_self_eq_true, Bool.false_eq_true,
      ↓reduceIte, htail_cnt]
    omega
  let w : Fin n → Y := fun i => wl.get (i.cast hwl_len.symm)
  have hw_noc : ∀ i, w i ≠ R.act a b := fun i => hwl_noc _ (List.get_mem _ _)
  have hofFn_w : List.ofFn w = wl := by
    apply List.ext_getElem
    · simp [hwl_len]
    · intro i h1 h2
      simp [w]
  have hw_cnt : (Finset.univ.filter (fun i => w i = b)).card ≤ k' := by
    rw [← list_ofFn_count_eq, hofFn_w, hwl_cnt]
  have hmem_filt : nicholsProj (rackBraidMap k R) n (wordTensor k w) ∈
      filtSubspace (k := k) R b (R.act a b) n k' :=
    Submodule.subset_span ⟨w, hw_noc, hw_cnt, rfl⟩
  refine ⟨⟨nicholsProj (rackBraidMap k R) n (wordTensor k w), hmem_filt⟩, ?_⟩
  change ((k'.factorial : k)⁻¹) •
    nicholsSkewDerivIter R (R.act a b) k' m
      (nicholsSkewDeriv R a (m + k')
        (nicholsCast R h (nicholsProj (rackBraidMap k R) n (wordTensor k w)))) =
    nicholsProj (rackBraidMap k R) m (wordTensor k v)
  have hcast_eq : nicholsCast R h (nicholsProj (rackBraidMap k R) n (wordTensor k w)) =
      nicholsProj (rackBraidMap k R) (m + k' + 1)
        (tensorPowCast (hwl_len.trans h) (listTensor k wl)) := by
    rw [wordTensor_eq_listTensor, nicholsCast_proj, qr_tensorPowCast_trans]
    have heq_list : ∀ (L₁ L₂ : List Y) (hL : L₁ = L₂) (h₁ : L₁.length = m + k' + 1)
        (h₂ : L₂.length = m + k' + 1),
        tensorPowCast h₁ (listTensor k L₁) = tensorPowCast h₂ (listTensor k L₂) := by
      intro L₁ L₂ hL h₁ h₂; subst hL; rfl
    rw [heq_list (List.ofFn w) wl hofFn_w _ (hwl_len.trans h)]
  rw [hcast_eq, nicholsSkewDeriv_proj, nicholsSkewDerivIter_proj]
  rw [skewDeriv_listTensor R a wl (m + k') (hwl_len.trans h)]
  have hdl_wl : derivList R a wl =
      [(b :: tail).map (R.act a)] ++ ((derivList R a tail).map (fun t => a :: b :: t)) := by
    have hba : b ≠ a := Ne.symm hab
    simp [wl, derivList, hba, List.map_map, Function.comp_def]
  have hlen_lead : ((b :: tail).map (R.act a)).length = m + k' := by
    simp [htail_len, hvl_len]; omega
  have hlen_rest : ∀ t ∈ (derivList R a tail).map (fun t => a :: b :: t), t.length = m + k' := by
    intro t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    have h1 := derivList_length R a tail t' ht'
    simp [htail_len, hvl_len] at h1 ⊢
    omega
  have hsum_split :
      sumListTensors (k := k) (m + k') (derivList R a wl)
        (fun t ht => Nat.succ.inj ((derivList_length R a wl t ht).trans (hwl_len.trans h))) =
      tensorPowCast hlen_lead (listTensor k ((b :: tail).map (R.act a))) +
        sumListTensors (k := k) (m + k') ((derivList R a tail).map (fun t => a :: b :: t)) hlen_rest := by
    have h1 :
        sumListTensors (k := k) (m + k') (derivList R a wl)
          (fun t ht => Nat.succ.inj ((derivList_length R a wl t ht).trans (hwl_len.trans h))) =
        sumListTensors (k := k) (m + k')
          ([(b :: tail).map (R.act a)] ++ ((derivList R a tail).map (fun t => a :: b :: t)))
          (fun t ht => Nat.succ.inj ((derivList_length R a wl t (hdl_wl ▸ ht)).trans (hwl_len.trans h))) := by
      congr 1
    rw [h1, sumListTensors_append]
    simp [sumListTensors]
  rw [hsum_split, map_add]
  have hrest_zero :
      skewDerivIter k R (R.act a b) k' m
        (sumListTensors (k := k) (m + k') ((derivList R a tail).map (fun t => a :: b :: t)) hlen_rest) = 0 := by
    rw [map_sumListTensors]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨⟨t, ht⟩, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    have ht'_cnt : (a :: b :: t').count (R.act a b) < k' := by
      have h1 := derivList_count_c_le R a b tail htail_noc t' ht'
      simp only [List.count_cons, beq_false_of_ne hac, beq_false_of_ne hcb.symm,
        Bool.false_eq_true, ↓reduceIte]
      omega
    exact ((proof_lem_2_3_skew_deriv R).2.2.2.2 (R.act a b) (hq (R.act a b)) (a :: b :: t')).1 k' m ht'_cnt _
  rw [hrest_zero, add_zero]
  let lead : List Y := (b :: tail).map (R.act a)
  have hlead_cnt : lead.count (R.act a b) = k' := by
    change ((b :: tail).map (R.act a)).count (R.act a b) = k'
    rw [count_map_of_injective (R.left_bijective a).1 b (b :: tail)]
    simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, htail_cnt]
    omega
  have hlead_strip : quandleStrip R (R.act a b) lead = vl := by
    simp only [quandleStrip, lead, List.map_cons, quandleStripAux, ↓reduceIte]
    exact htail_strip
  obtain ⟨hK, hlead_eval⟩ :=
    ((proof_lem_2_3_skew_deriv (k := k) R).2.2.2.2 (R.act a b) (hq (R.act a b)) lead).2
  have hlead_eval' :
      skewDerivIter k R (R.act a b) k' m (tensorPowCast hlen_lead (listTensor k lead)) =
        (k'.factorial : k) • tensorPowCast hvl_len (listTensor k vl) := by
    have heq_len : (quandleStrip R (R.act a b) lead).length = m := by rw [hlead_strip, hvl_len]
    have htrans : ∀ (m₁ m₂ k₁ k₂ : ℕ) (hm : m₁ = m₂) (hk : k₁ = k₂)
        (h₁ : lead.length = m₁ + k₁) (h₂ : lead.length = m₂ + k₂)
        (z : TensorPow k (Y →₀ k) m₁),
        skewDerivIter k R (R.act a b) k₁ m₁ (tensorPowCast h₁ (listTensor k lead)) = (k₁.factorial : k) • z →
        skewDerivIter k R (R.act a b) k₂ m₂ (tensorPowCast h₂ (listTensor k lead)) =
          (k₂.factorial : k) • tensorPowCast hm z := by
      intro m₁ m₂ k₁ k₂ hm hk h₁ h₂ z hz
      subst hm; subst hk
      simpa [qr_tensorPowCast_rfl] using hz
    have hstep := htrans (quandleStrip R (R.act a b) lead).length m (lead.count (R.act a b)) k'
      heq_len hlead_cnt hK hlen_lead (listTensor k (quandleStrip R (R.act a b) lead)) hlead_eval
    have hstrip_cast : tensorPowCast heq_len (listTensor k (quandleStrip R (R.act a b) lead)) =
        tensorPowCast hvl_len (listTensor k vl) := by
      have : ∀ (L₁ L₂ : List Y) (hL : L₁ = L₂) (h₁ : L₁.length = m) (h₂ : L₂.length = m),
          tensorPowCast h₁ (listTensor k L₁) = tensorPowCast h₂ (listTensor k L₂) := by
        intro L₁ L₂ hL h₁ h₂; subst hL; rfl
      exact this _ _ hlead_strip heq_len hvl_len
    rwa [hstrip_cast] at hstep
  rw [hlead_eval', map_smul, smul_smul]
  have hfac_ne : (k'.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k')
  rw [inv_mul_cancel₀ hfac_ne, one_smul]
  rw [wordTensor_eq_listTensor v]

private lemma finrank_step_of_vanish_and_surj {k : Type u} [Field k]
    {M N : Type u} [AddCommGroup M] [Module k M] [Module.Finite k M]
    [AddCommGroup N] [Module k N]
    (A B : Submodule k M) (hAB : A ≤ B) (V : Submodule k N)
    (f : M →ₗ[k] N) (hvan : ∀ x ∈ A, f x = 0)
    (hsurj : V ≤ LinearMap.range (f.domRestrict B)) :
    Module.finrank k A + Module.finrank k V ≤ Module.finrank k B := by
  have : Module.Finite k B := inferInstance
  have h1 : Module.finrank k (LinearMap.range (f.domRestrict B)) +
      Module.finrank k (LinearMap.ker (f.domRestrict B)) = Module.finrank k B := by
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker (f.domRestrict B))
    rw [(f.domRestrict B).quotKerEquivRange.finrank_eq] at hq
    exact hq
  have hA_le_ker : A.submoduleOf B ≤ LinearMap.ker (f.domRestrict B) := by
    intro ⟨x, hxB⟩ hxA
    rw [LinearMap.mem_ker]
    exact hvan x hxA
  have hA_eq : Module.finrank k A = Module.finrank k (A.submoduleOf B) := by
    let e : A ≃ₗ[k] A.submoduleOf B := {
      toFun := fun x => ⟨⟨x.1, hAB x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    exact e.finrank_eq
  have hker_ge : Module.finrank k A ≤ Module.finrank k (LinearMap.ker (f.domRestrict B)) := by
    rw [hA_eq]
    exact Submodule.finrank_mono hA_le_ker
  have hrng_ge : Module.finrank k V ≤ Module.finrank k (LinearMap.range (f.domRestrict B)) :=
    Submodule.finrank_mono hsurj
  omega

private lemma quandle_recursion_step {k Y : Type u} [Field k] [CharZero k] [Fintype Y]
    (R : Rack Y) (hq : R.IsQuandle) (a b : Y)
    (hcb : R.act a b ≠ b)
    (heng : R.act (R.act a b) (R.act a (R.act a b)) ≠ R.act a (R.act a b))
    (n : ℕ) (hn : 2 ≤ n) :
    ∑ m ∈ Finset.range ((n - 2) / 2 + 1), wordSubspaceDim k R (R.act a b) m ≤
      wordSubspaceDim k R (R.act a b) n := by
  classical
  have : Module.Finite k (NicholsDeg (rackBraidMap k R) n) := module_finite_nicholsDeg R n
  have htel : ∀ r : ℕ, r ≤ (n - 2) / 2 + 1 →
      Module.finrank k (filtSubspace (k := k) R b (R.act a b) n (n - 1 - r)) +
        ∑ m ∈ Finset.range r, wordSubspaceDim k R (R.act a b) m ≤
      Module.finrank k (filtSubspace (k := k) R b (R.act a b) n (n - 1)) := by
    intro r
    induction r with
    | zero =>
      intro _; simp
    | succ r ih =>
      intro hr
      have hr' : r ≤ (n - 2) / 2 + 1 := by omega
      have hih := ih hr'
      rw [Finset.sum_range_succ]
      let k' := n - 1 - r
      have hk'_ge1 : 1 ≤ k' := by omega
      have hmk : r + 1 ≤ k' := by omega
      have h_eq : n = r + k' + 1 := by omega
      have hk'_sub : k' - 1 = n - 1 - (r + 1) := by omega
      have hstep := finrank_step_of_vanish_and_surj
        (filtSubspace (k := k) R b (R.act a b) n (k' - 1))
        (filtSubspace (k := k) R b (R.act a b) n k')
        (filtSubspace_mono R b (R.act a b) n (Nat.sub_le k' 1))
        (wordSubspace k R (R.act a b) r)
        (decodeOp (k := k) R a (R.act a b) h_eq)
        (decodeOp_vanish_on_prev R hq a b h_eq hk'_ge1)
        (decodeOp_surj_wordSubspace R hq a b hcb heng h_eq hmk)
      rw [hk'_sub] at hstep
      change Module.finrank k (filtSubspace (k := k) R b (R.act a b) n (n - 1 - (r + 1))) +
          wordSubspaceDim k R (R.act a b) r ≤
        Module.finrank k (filtSubspace (k := k) R b (R.act a b) n (n - 1 - r)) at hstep
      omega
  have hfin := htel ((n - 2) / 2 + 1) le_rfl
  have hle_V : Module.finrank k (filtSubspace (k := k) R b (R.act a b) n (n - 1)) ≤
      wordSubspaceDim k R (R.act a b) n :=
    Submodule.finrank_mono (filtSubspace_le_wordSubspace R b (R.act a b) n (n - 1))
  omega

/-! ### 5. Step 3: Explicit polynomial lower bounds, `(log n)^2` asymptotics, and `gkDim = ⊤` -/

private lemma sum_pow_ge_div (D L : ℕ) :
    (L : ℝ) ^ (D + 1) / ((D + 1 : ℕ) : ℝ) ≤ ∑ j ∈ Finset.range L, ((j + 1 : ℕ) : ℝ) ^ D := by
  have hpos : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, add_mul]
    have hdiff : ((L + 1 : ℕ) : ℝ) ^ (D + 1) - (L : ℝ) ^ (D + 1) ≤
        ((L + 1 : ℕ) : ℝ) ^ D * ((D + 1 : ℕ) : ℝ) := by
      have hgeom := geom_sum₂_mul ((L + 1 : ℕ) : ℝ) (L : ℝ) (D + 1)
      have hsub : ((L + 1 : ℕ) : ℝ) - (L : ℝ) = 1 := by push_cast; ring
      rw [hsub, mul_one] at hgeom
      rw [← hgeom]
      have hterm : ∀ i ∈ Finset.range (D + 1),
          ((L + 1 : ℕ) : ℝ) ^ i * (L : ℝ) ^ (D + 1 - 1 - i) ≤ ((L + 1 : ℕ) : ℝ) ^ D := by
        intro i hi
        have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hL_le : (L : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h1 : (L : ℝ) ^ (D - i) ≤ ((L + 1 : ℕ) : ℝ) ^ (D - i) :=
          pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le (D - i)
        calc ((L + 1 : ℕ) : ℝ) ^ i * (L : ℝ) ^ (D + 1 - 1 - i)
            = ((L + 1 : ℕ) : ℝ) ^ i * (L : ℝ) ^ (D - i) := by simp
          _ ≤ ((L + 1 : ℕ) : ℝ) ^ i * ((L + 1 : ℕ) : ℝ) ^ (D - i) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((L + 1 : ℕ) : ℝ) ^ (i + (D - i)) := (pow_add _ _ _).symm
          _ = ((L + 1 : ℕ) : ℝ) ^ D := by rw [Nat.add_sub_of_le hi']
      calc ∑ i ∈ Finset.range (D + 1), ((L + 1 : ℕ) : ℝ) ^ i * (L : ℝ) ^ (D + 1 - 1 - i)
          ≤ ∑ _i ∈ Finset.range (D + 1), ((L + 1 : ℕ) : ℝ) ^ D := Finset.sum_le_sum hterm
        _ = ((D + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ D := by simp
        _ = ((L + 1 : ℕ) : ℝ) ^ D * ((D + 1 : ℕ) : ℝ) := mul_comm _ _
    linarith

private lemma quandleShift_succ (D : ℕ) :
    quandleShift (D + 1) = 2 * quandleShift D + 4 := by
  simp only [quandleShift, pow_succ]
  have h1 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  omega

private lemma poly_lower_bound_of_recursion (g : ℕ → ℕ)
    (hg0 : g 0 = 1) (hg1 : 1 ≤ g 1)
    (hrec : ∀ n : ℕ, 2 ≤ n → ∑ m ∈ Finset.range ((n - 2) / 2 + 1), g m ≤ g n) :
    ∀ D n : ℕ,
      (max ((n : ℝ) - (quandleShift D : ℝ)) 0) ^ D /
          ((D.factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2)) ≤ (g n : ℝ) := by
  have hg_ge1 : ∀ n : ℕ, 1 ≤ g n := by
    intro n
    match n with
    | 0 => omega
    | 1 => exact hg1
    | n + 2 =>
      have h1 := hrec (n + 2) (by omega)
      have h0 : g 0 ≤ ∑ m ∈ Finset.range ((n + 2 - 2) / 2 + 1), g m :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      omega
  intro D
  induction D with
  | zero =>
    intro n
    simp only [quandleShift, pow_zero, Nat.sub_self, mul_zero, Nat.cast_zero, sub_zero,
      Nat.factorial_zero, Nat.cast_one, Nat.zero_mul, Nat.zero_div, one_mul, div_one]
    exact_mod_cast hg_ge1 n
  | succ D ih =>
    intro n
    by_cases hle : n ≤ quandleShift (D + 1)
    · have hmax : max ((n : ℝ) - (quandleShift (D + 1) : ℝ)) 0 = 0 := by
        apply max_eq_right
        have : (n : ℝ) ≤ (quandleShift (D + 1) : ℝ) := by exact_mod_cast hle
        linarith
      rw [hmax, zero_pow (Nat.succ_ne_zero D), zero_div]
      exact Nat.cast_nonneg _
    · push Not at hle
      have hAD1 : quandleShift (D + 1) = 2 * quandleShift D + 4 := quandleShift_succ D
      have hn2 : 2 ≤ n := by omega
      let M := (n - 2) / 2
      have hM_gt : quandleShift D < M := by omega
      let L := M - quandleShift D
      have h2L : n - quandleShift (D + 1) ≤ 2 * L := by omega
      have hsum_sub : ∑ j ∈ Finset.range L, (g (quandleShift D + j + 1) : ℝ) ≤ (g n : ℝ) := by
        have hnat : ∑ j ∈ Finset.range L, g (quandleShift D + j + 1) ≤
            ∑ m ∈ Finset.range (M + 1), g m := by
          have hinj : Function.Injective (fun j : ℕ => quandleShift D + j + 1) := by
            intro j₁ j₂ h; dsimp only at h; omega
          have hmap : ∑ j ∈ Finset.range L, g (quandleShift D + j + 1) =
              ∑ m ∈ (Finset.range L).map ⟨fun j => quandleShift D + j + 1, hinj⟩, g m := by
            rw [Finset.sum_map]; rfl
          rw [hmap]
          apply Finset.sum_le_sum_of_subset
          intro m hm
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hm
          rw [Finset.mem_range] at hj ⊢
          change quandleShift D + j + 1 < M + 1
          omega
        have hstep : ∑ j ∈ Finset.range L, g (quandleShift D + j + 1) ≤ g n :=
          le_trans hnat (hrec n hn2)
        exact_mod_cast hstep
      have hterm_ge : ∀ j ∈ Finset.range L,
          ((j + 1 : ℕ) : ℝ) ^ D / ((D.factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2)) ≤
            (g (quandleShift D + j + 1) : ℝ) := by
        intro j _
        have hih := ih (quandleShift D + j + 1)
        have hmax : max (((quandleShift D + j + 1 : ℕ) : ℝ) - (quandleShift D : ℝ)) 0 =
            ((j + 1 : ℕ) : ℝ) := by
          have : ((quandleShift D + j + 1 : ℕ) : ℝ) - (quandleShift D : ℝ) = ((j + 1 : ℕ) : ℝ) := by
            push_cast; ring
          rw [this, max_eq_left (Nat.cast_nonneg _)]
        rwa [hmax] at hih
      have hdenom_pos : (0 : ℝ) < (D.factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2) := by positivity
      have hsum_ge :
          (L : ℝ) ^ (D + 1) / (((D + 1).factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2)) ≤
            (g n : ℝ) := by
        calc (L : ℝ) ^ (D + 1) / (((D + 1).factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2))
            = ((L : ℝ) ^ (D + 1) / ((D + 1 : ℕ) : ℝ)) /
                ((D.factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2)) := by
              rw [Nat.factorial_succ, Nat.cast_mul, div_div]
              ring
          _ ≤ (∑ j ∈ Finset.range L, ((j + 1 : ℕ) : ℝ) ^ D) /
                ((D.factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2)) :=
              div_le_div_of_nonneg_right (sum_pow_ge_div D L) (le_of_lt hdenom_pos)
          _ = ∑ j ∈ Finset.range L,
                ((j + 1 : ℕ) : ℝ) ^ D / ((D.factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2)) := by
              simp only [div_eq_mul_inv, Finset.sum_mul]
          _ ≤ ∑ j ∈ Finset.range L, (g (quandleShift D + j + 1) : ℝ) :=
              Finset.sum_le_sum hterm_ge
          _ ≤ (g n : ℝ) := hsum_sub
      have hmax_n : max ((n : ℝ) - (quandleShift (D + 1) : ℝ)) 0 =
          (n : ℝ) - (quandleShift (D + 1) : ℝ) := by
        apply max_eq_left
        have : (quandleShift (D + 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hle
        linarith
      rw [hmax_n]
      have hhalf_le : ((n : ℝ) - (quandleShift (D + 1) : ℝ)) / 2 ≤ (L : ℝ) := by
        have hnat_cast : ((n - quandleShift (D + 1) : ℕ) : ℝ) ≤ (2 * L : ℕ) := by
          exact_mod_cast h2L
        rw [Nat.cast_sub (le_of_lt hle), Nat.cast_mul, Nat.cast_ofNat] at hnat_cast
        linarith
      have hpow_le : (((n : ℝ) - (quandleShift (D + 1) : ℝ)) / 2) ^ (D + 1) ≤ (L : ℝ) ^ (D + 1) :=
        pow_le_pow_left₀ (by
          have : (quandleShift (D + 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hle
          linarith) hhalf_le (D + 1)
      have hexp_eq : (D + 1) * (D + 1 + 1) / 2 = D * (D + 1) / 2 + (D + 1) := by
        have hmul : (D + 1) * (D + 2) = D * (D + 1) + 2 * (D + 1) := by ring
        change (D + 1) * (D + 2) / 2 = D * (D + 1) / 2 + (D + 1)
        rw [hmul, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
      calc ((n : ℝ) - (quandleShift (D + 1) : ℝ)) ^ (D + 1) /
              (((D + 1).factorial : ℝ) * (2 : ℝ) ^ ((D + 1) * (D + 1 + 1) / 2))
          = (((n : ℝ) - (quandleShift (D + 1) : ℝ)) / 2) ^ (D + 1) /
              (((D + 1).factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2)) := by
            rw [hexp_eq, pow_add, div_pow]
            ring
        _ ≤ (L : ℝ) ^ (D + 1) /
              (((D + 1).factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2)) :=
            div_le_div_of_nonneg_right hpow_le (by positivity)
        _ ≤ (g n : ℝ) := hsum_ge

private lemma factorial_le_pow_self : ∀ D : ℕ, D.factorial ≤ D ^ D
  | 0 => by simp
  | D + 1 => by
    have h := factorial_le_pow_self D
    have hpow : D ^ D ≤ (D + 1) ^ D := Nat.pow_le_pow_left (Nat.le_succ D) D
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (D + 1) (le_trans h hpow)

private lemma quandleShift_le_half_n {n D : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ))
    (hD_le : (D : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 - Real.sqrt (Real.log (n : ℝ)))
    (h3_le : 3 ≤ Real.sqrt (Real.log (n : ℝ)) * Real.log 2) :
    (quandleShift D : ℝ) ≤ (n : ℝ) / 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA_lt : (quandleShift D : ℝ) ≤ 4 * (2 : ℝ) ^ D := by
    simp only [quandleShift]
    have h2 : (4 * (2 ^ D - 1) : ℕ) ≤ 4 * 2 ^ D := Nat.mul_le_mul_left 4 (Nat.sub_le _ _)
    exact_mod_cast h2
  have h2D_eq : (2 : ℝ) ^ D = Real.exp ((D : ℝ) * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have hexp_le : Real.exp ((D : ℝ) * Real.log 2) ≤ (n : ℝ) * Real.exp (-3) := by
    have h1 : (D : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) - 3 := by
      have hmul := mul_le_mul_of_nonneg_right hD_le (le_of_lt hlog2_pos)
      have hsimp : (Real.log (n : ℝ) / Real.log 2 - Real.sqrt (Real.log (n : ℝ))) * Real.log 2 =
          Real.log (n : ℝ) - Real.sqrt (Real.log (n : ℝ)) * Real.log 2 := by
        field_simp
      linarith
    calc Real.exp ((D : ℝ) * Real.log 2)
        ≤ Real.exp (Real.log (n : ℝ) - 3) := Real.exp_le_exp.mpr h1
      _ = Real.exp (Real.log (n : ℝ)) * Real.exp (-3) := by rw [sub_eq_add_neg, Real.exp_add]
      _ = (n : ℝ) * Real.exp (-3) := by rw [Real.exp_log hn_pos]
  have h4e : 4 * Real.exp (-3) ≤ 1 / 2 := by
    have he3 : (8 : ℝ) ≤ Real.exp 3 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have h2 : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      rw [← Real.exp_nat_mul] at h2
      norm_num at h2 ⊢
      linarith
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp 3 := Real.exp_pos 3
    rw [show (4 : ℝ) * (Real.exp 3)⁻¹ = 4 / Real.exp 3 from by ring, div_le_iff₀ hpos]
    linarith
  calc (quandleShift D : ℝ) ≤ 4 * (2 : ℝ) ^ D := hA_lt
    _ = 4 * Real.exp ((D : ℝ) * Real.log 2) := by rw [h2D_eq]
    _ ≤ 4 * ((n : ℝ) * Real.exp (-3)) := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    _ = (n : ℝ) * (4 * Real.exp (-3)) := by ring
    _ ≤ (n : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left h4e (le_of_lt hn_pos)
    _ = (n : ℝ) / 2 := by ring

private lemma log_bound_from_poly (d : ℕ → ℕ)
    (hpoly : ∀ D n : ℕ,
      (max ((n : ℝ) - (quandleShift D : ℝ)) 0) ^ D /
          ((D.factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2)) ≤ (d n : ℝ)) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in Filter.atTop,
        (1 / (2 * Real.log 2) - ε) * (Real.log (n : ℝ)) ^ 2 ≤ Real.log (d n : ℝ) := by
  intro ε hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsql2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
  let C : ℝ := 2 * Real.log 2 + 2 + 2 / (Real.log 2 * Real.sqrt (Real.log 2))
  have hC_pos : 0 < C := by positivity
  let X0 : ℝ := max (max 16 ((3 / Real.log 2) ^ 2)) ((C / ε) ^ 2 + 1)
  let N0 : ℕ := Nat.ceil (Real.exp X0) + 2
  rw [Filter.eventually_atTop]
  refine ⟨N0, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hX0_le_x : X0 ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp X0 ≤ (n : ℝ) := by
      have : Nat.ceil (Real.exp X0) ≤ n := by omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
    calc X0 = Real.log (Real.exp X0) := (Real.log_exp X0).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos X0) h1
  set x := Real.log (n : ℝ) with hx_def
  have hx_ge16 : 16 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX0_le_x
  have hx_pos : 0 < x := by linarith
  have hsqx_ge4 : 4 ≤ Real.sqrt x := by
    have h1 : (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    have h2 : (4 : ℝ) ^ 2 = 16 := by norm_num
    rw [h1, h2]
    exact Real.sqrt_le_sqrt hx_ge16
  have hsqx_pos : 0 < Real.sqrt x := by linarith
  have hsqx_sq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx_pos)
  have h3_le : 3 ≤ Real.sqrt x * Real.log 2 := by
    have h1 : (3 / Real.log 2) ^ 2 ≤ x :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX0_le_x
    have h2 : 3 / Real.log 2 ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 / Real.log 2)]
      exact Real.sqrt_le_sqrt h1
    exact (div_le_iff₀ hlog2_pos).mp h2
  have hCeps_le : C / ε ≤ Real.sqrt x := by
    have h1 : (C / ε) ^ 2 ≤ x := by
      have : (C / ε) ^ 2 + 1 ≤ X0 := le_max_right _ _
      linarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ C / ε)]
    exact Real.sqrt_le_sqrt h1
  let target : ℝ := x / Real.log 2 - Real.sqrt x
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have htarget_ge1 : 1 ≤ target := by
    have hx_gt : x < x / Real.log 2 := (lt_div_iff₀ hlog2_pos).mpr (by nlinarith)
    have hsq_le : Real.sqrt x ≤ x / 4 := by
      calc Real.sqrt x = 4 * Real.sqrt x / 4 := by ring
        _ ≤ Real.sqrt x * Real.sqrt x / 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsqx_ge4 (le_of_lt hsqx_pos)) (by norm_num)
        _ = x / 4 := by rw [← sq, hsqx_sq]
    linarith
  let D : ℕ := Nat.floor target
  have hD_pos : 1 ≤ D := Nat.le_floor (by exact_mod_cast htarget_ge1)
  have hD_le : (D : ℝ) ≤ target := Nat.floor_le (by linarith)
  have hD_gt : target - 1 < (D : ℝ) := Nat.sub_one_lt_floor target
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hD_le_x : (D : ℝ) ≤ x / Real.log 2 := by linarith
  have hAD_le : (quandleShift D : ℝ) ≤ (n : ℝ) / 2 :=
    quandleShift_le_half_n hn_pos hD_le h3_le
  have hbase_ge : (n : ℝ) / 2 ≤ max ((n : ℝ) - (quandleShift D : ℝ)) 0 :=
    le_trans (by linarith) (le_max_left _ _)
  have hdn_ge : ((n : ℝ) / 2) ^ D / ((D.factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2)) ≤ (d n : ℝ) :=
    le_trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hbase_ge D) (by positivity)) (hpoly D n)
  have hlhs_pos : 0 < ((n : ℝ) / 2) ^ D / ((D.factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2)) := by
    positivity
  have hlog_ge : Real.log (((n : ℝ) / 2) ^ D / ((D.factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2))) ≤
      Real.log (d n : ℝ) := Real.log_le_log hlhs_pos hdn_ge
  rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow,
      Real.log_div (ne_of_gt hn_pos) (by norm_num)] at hlog_ge
  have hlog_fac : Real.log (D.factorial : ℝ) ≤ (D : ℝ) * Real.log (D : ℝ) := by
    have h1 : (D.factorial : ℝ) ≤ (D : ℝ) ^ D := by exact_mod_cast factorial_le_pow_self D
    calc Real.log (D.factorial : ℝ) ≤ Real.log ((D : ℝ) ^ D) :=
          Real.log_le_log (by positivity) h1
      _ = (D : ℝ) * Real.log (D : ℝ) := Real.log_pow (D : ℝ) D
  have hlogD_le : Real.log (D : ℝ) ≤ 2 * Real.sqrt (x / Real.log 2) := by
    have h1 : Real.log (D : ℝ) ≤ Real.log (x / Real.log 2) :=
      Real.log_le_log hD_pos_r hD_le_x
    have hsq_pos : 0 < Real.sqrt (x / Real.log 2) := Real.sqrt_pos.mpr (div_pos hx_pos hlog2_pos)
    have h2 : Real.log (x / Real.log 2) = 2 * Real.log (Real.sqrt (x / Real.log 2)) := by
      have hsq : Real.sqrt (x / Real.log 2) ^ 2 = x / Real.log 2 :=
        Real.sq_sqrt (le_of_lt (div_pos hx_pos hlog2_pos))
      calc Real.log (x / Real.log 2)
          = Real.log (Real.sqrt (x / Real.log 2) ^ 2) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt (x / Real.log 2)) := by rw [Real.log_pow]; norm_num
    have h3 : Real.log (Real.sqrt (x / Real.log 2)) ≤ Real.sqrt (x / Real.log 2) := by
      have := Real.log_le_sub_one_of_pos hsq_pos
      linarith
    linarith
  have htri_le : ((D * (D + 1) / 2 : ℕ) : ℝ) ≤ (D : ℝ) * ((D : ℝ) + 1) / 2 := by
    have hnat : 2 * (D * (D + 1) / 2) ≤ D * (D + 1) := Nat.mul_div_le _ 2
    have hcast : (2 : ℝ) * ((D * (D + 1) / 2 : ℕ) : ℝ) ≤ (D : ℝ) * ((D : ℝ) + 1) := by
      exact_mod_cast hnat
    linarith
  set r := x / Real.log 2 - (D : ℝ) with hr_def
  have hr_nn : 0 ≤ r := by linarith
  have hr_le : r ≤ Real.sqrt x + 1 := by linarith
  have hquad : (D : ℝ) * x - ((D : ℝ) * ((D : ℝ) + 1) / 2) * Real.log 2 =
      x ^ 2 / (2 * Real.log 2) - (Real.log 2 / 2) * r ^ 2 - (D : ℝ) * Real.log 2 / 2 := by
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
    rw [hr_def]
    field_simp
    ring
  have hr2_le : (Real.log 2 / 2) * r ^ 2 ≤ (2 * Real.log 2) * x := by
    have hr_le2 : r ≤ 2 * Real.sqrt x := by linarith
    have hsq1 : r ^ 2 ≤ (2 * Real.sqrt x) ^ 2 := pow_le_pow_left₀ hr_nn hr_le2 2
    have h4x : (2 * Real.sqrt x) ^ 2 = 4 * x := by rw [mul_pow, hsqx_sq]; ring
    have hmul := mul_le_mul_of_nonneg_left (h4x ▸ hsq1) (by positivity : (0 : ℝ) ≤ Real.log 2 / 2)
    linarith
  have hDlogD_le : (D : ℝ) * Real.log (D : ℝ) ≤
      (2 / (Real.log 2 * Real.sqrt (Real.log 2))) * (x * Real.sqrt x) := by
    have h1 : (D : ℝ) * Real.log (D : ℝ) ≤ (x / Real.log 2) * (2 * Real.sqrt (x / Real.log 2)) :=
      mul_le_mul hD_le_x hlogD_le (Real.log_nonneg (by exact_mod_cast hD_pos)) (by positivity)
    rw [Real.sqrt_div (le_of_lt hx_pos) (Real.log 2)] at h1
    have heq : (x / Real.log 2) * (2 * (Real.sqrt x / Real.sqrt (Real.log 2))) =
        (2 / (Real.log 2 * Real.sqrt (Real.log 2))) * (x * Real.sqrt x) := by ring
    exact heq ▸ h1
  have hDlog2_le : (D : ℝ) * Real.log 2 ≤ x := by
    have := mul_le_mul_of_nonneg_right hD_le_x (le_of_lt hlog2_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)] at this
  have hx_le_xsq : x ≤ x * Real.sqrt x := by
    calc x = x * 1 := (mul_one x).symm
      _ ≤ x * Real.sqrt x := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hx_pos)
  have herr_le : (Real.log 2 / 2) * r ^ 2 + (D : ℝ) * Real.log 2 / 2 +
      (D : ℝ) * Real.log 2 + (D : ℝ) * Real.log (D : ℝ) ≤ C * (x * Real.sqrt x) := by
    have h1 : (Real.log 2 / 2) * r ^ 2 ≤ (2 * Real.log 2) * (x * Real.sqrt x) :=
      le_trans hr2_le (mul_le_mul_of_nonneg_left hx_le_xsq (by positivity))
    have h2 : (D : ℝ) * Real.log 2 / 2 + (D : ℝ) * Real.log 2 ≤ 2 * (x * Real.sqrt x) := by
      have ha : (D : ℝ) * Real.log 2 / 2 + (D : ℝ) * Real.log 2 ≤ 2 * x := by linarith
      exact le_trans ha (mul_le_mul_of_nonneg_left hx_le_xsq (by norm_num))
    have hsum : (Real.log 2 / 2) * r ^ 2 + ((D : ℝ) * Real.log 2 / 2 + (D : ℝ) * Real.log 2) +
        (D : ℝ) * Real.log (D : ℝ) ≤
        (2 * Real.log 2) * (x * Real.sqrt x) + 2 * (x * Real.sqrt x) +
          (2 / (Real.log 2 * Real.sqrt (Real.log 2))) * (x * Real.sqrt x) :=
      add_le_add (add_le_add h1 h2) hDlogD_le
    have hCeq : (2 * Real.log 2) * (x * Real.sqrt x) + 2 * (x * Real.sqrt x) +
        (2 / (Real.log 2 * Real.sqrt (Real.log 2))) * (x * Real.sqrt x) =
        C * (x * Real.sqrt x) := by
      simp only [C]; ring
    linarith
  have hCx_le : C * (x * Real.sqrt x) ≤ ε * x ^ 2 := by
    have hC_le : C ≤ ε * Real.sqrt x := by
      have := (div_le_iff₀ hε).mp hCeps_le
      linarith
    calc C * (x * Real.sqrt x)
        ≤ (ε * Real.sqrt x) * (x * Real.sqrt x) :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ = ε * (x * Real.sqrt x ^ 2) := by ring
      _ = ε * x ^ 2 := by rw [hsqx_sq]; ring
  have hmul_tri : ((D * (D + 1) / 2 : ℕ) : ℝ) * Real.log 2 ≤
      ((D : ℝ) * ((D : ℝ) + 1) / 2) * Real.log 2 :=
    mul_le_mul_of_nonneg_right htri_le (le_of_lt hlog2_pos)
  have hmain : x ^ 2 / (2 * Real.log 2) - ε * x ^ 2 ≤ Real.log (d n : ℝ) := by
    have h1 : (D : ℝ) * (x - Real.log 2) -
        ((D : ℝ) * Real.log (D : ℝ) + ((D : ℝ) * ((D : ℝ) + 1) / 2) * Real.log 2) ≤
        Real.log (d n : ℝ) := by
      rw [← hx_def] at hlog_ge
      linarith
    have h2 : (D : ℝ) * (x - Real.log 2) -
        ((D : ℝ) * Real.log (D : ℝ) + ((D : ℝ) * ((D : ℝ) + 1) / 2) * Real.log 2) =
        x ^ 2 / (2 * Real.log 2) -
          ((Real.log 2 / 2) * r ^ 2 + (D : ℝ) * Real.log 2 / 2 +
            (D : ℝ) * Real.log 2 + (D : ℝ) * Real.log (D : ℝ)) := by
      linarith [hquad]
    linarith
  have hlhs_eq : (1 / (2 * Real.log 2) - ε) * x ^ 2 = x ^ 2 / (2 * Real.log 2) - ε * x ^ 2 := by ring
  rw [hlhs_eq]
  exact hmain

private lemma gkDim_eq_top_of_log_sq_bound (d : ℕ → ℕ)
    (hlog : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in Filter.atTop,
        (1 / (2 * Real.log 2) - ε) * (Real.log (n : ℝ)) ^ 2 ≤ Real.log (d n : ℝ)) :
    gkDim d = ⊤ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev := hlog (1 / (4 * Real.log 2)) (by positivity)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N0, hN0⟩ := hev
  rw [gkDim, eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense ?_
  intro a ha
  induction a using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd ha (lt_irrefl _)
  | coe B =>
    apply Filter.le_limsup_of_frequently_le
    · rw [Filter.frequently_atTop]
      intro M
      let N : ℕ := max (max M N0) (Nat.ceil (Real.exp (max 2 (4 * Real.log 2 * max B 0))) + 2)
      refine ⟨N, le_trans (le_max_left M N0) (le_max_left _ _), ?_⟩
      have hN_ge_N0 : N0 ≤ N := le_trans (le_max_right M N0) (le_max_left _ _)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by
        have : 0 < N := by omega
        exact_mod_cast this
      have hlogN_ge : max 2 (4 * Real.log 2 * max B 0) ≤ Real.log (N : ℝ) := by
        have hexp_le : Real.exp (max 2 (4 * Real.log 2 * max B 0)) ≤ (N : ℝ) := by
          have : Nat.ceil (Real.exp (max 2 (4 * Real.log 2 * max B 0))) ≤ N := by omega
          exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
        calc max 2 (4 * Real.log 2 * max B 0)
            = Real.log (Real.exp (max 2 (4 * Real.log 2 * max B 0))) := (Real.log_exp _).symm
          _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_le
      have hlogN_pos : 0 < Real.log (N : ℝ) :=
        lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hlogN_ge)
      have hbound := hN0 N hN_ge_N0
      have hcoef : 1 / (2 * Real.log 2) - 1 / (4 * Real.log 2) = 1 / (4 * Real.log 2) := by ring
      rw [hcoef] at hbound
      have hdN_pos : (0 : ℝ) < (d N : ℝ) := by
        by_contra hd0
        push Not at hd0
        have : (d N : ℝ) = 0 := le_antisymm hd0 (Nat.cast_nonneg _)
        rw [this, Real.log_zero] at hbound
        have hpos : 0 < 1 / (4 * Real.log 2) * (Real.log (N : ℝ)) ^ 2 := by positivity
        linarith
      have hsum_ge : (d N : ℝ) ≤ ∑ n ∈ Finset.range (N + 1), (d n : ℝ) :=
        Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self N))
      have hlog_sum : Real.log (d N : ℝ) ≤ Real.log (∑ n ∈ Finset.range (N + 1), (d n : ℝ)) :=
        Real.log_le_log hdN_pos hsum_ge
      have hreal_le : B ≤ Real.log (∑ n ∈ Finset.range (N + 1), (d n : ℝ)) / Real.log (N : ℝ) := by
        rw [le_div_iff₀ hlogN_pos]
        have hB_le : B ≤ (1 / (4 * Real.log 2)) * Real.log (N : ℝ) := by
          have h1 : 4 * Real.log 2 * max B 0 ≤ Real.log (N : ℝ) :=
            le_trans (le_max_right _ _) hlogN_ge
          have h2 : max B 0 ≤ (1 / (4 * Real.log 2)) * Real.log (N : ℝ) := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
            linarith
          exact le_trans (le_max_left B 0) h2
        calc B * Real.log (N : ℝ)
            ≤ ((1 / (4 * Real.log 2)) * Real.log (N : ℝ)) * Real.log (N : ℝ) :=
              mul_le_mul_of_nonneg_right hB_le (le_of_lt hlogN_pos)
          _ = (1 / (4 * Real.log 2)) * (Real.log (N : ℝ)) ^ 2 := by ring
          _ ≤ Real.log (d N : ℝ) := hbound
          _ ≤ Real.log (∑ n ∈ Finset.range (N + 1), (d n : ℝ)) := hlog_sum
      exact EReal.coe_le_coe_iff.mpr hreal_le
    · exact Filter.isBoundedUnder_of ⟨⊤, fun _ => le_top⟩

/-! ### 6. Main Theorem 4.2 (`proof_thm_4_2_quandle_recursion`) -/

/-- Proof of Theorem 4.2: universal super-polynomial filtration recursion for finite quandles
containing a non-2-Engel triple `(a, b, c = a ▷ b)`. -/
theorem proof_thm_4_2_quandle_recursion {k Y : Type u} [Field k] [CharZero k] [Fintype Y]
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
    gkDim (nicholsDim (rackBraidMap k R)) = ⊤ := by
  let c := R.act a b
  have hab : a ≠ b := by
    intro heq; subst heq; exact hcb (hq a)
  have hac : a ≠ c := by
    intro heq
    have : R.act a a = R.act a b := (hq a).trans heq
    exact hab ((R.left_bijective a).1 this)
  have hg0 : wordSubspaceDim k R c 0 = 1 := by
    have hker0 : LinearMap.ker (quantumSym (rackBraidMap k R) 0) = ⊥ := LinearMap.ker_id
    have hV0_top : wordSubspace k R c 0 = ⊤ := by
      rw [eq_top_iff]
      intro v _
      obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ v
      have h1 : nicholsProj (rackBraidMap k R) 0 (1 : k) ∈ wordSubspace k R c 0 :=
        Submodule.subset_span ⟨Fin.elim0, fun i => Fin.elim0 i, rfl⟩
      have hr : nicholsProj (rackBraidMap k R) 0 r =
          r • nicholsProj (rackBraidMap k R) 0 (1 : k) := by
        rw [← map_smul, smul_eq_mul, mul_one]
      change nicholsProj (rackBraidMap k R) 0 r ∈ wordSubspace k R c 0
      rw [hr]
      exact Submodule.smul_mem _ r h1
    rw [wordSubspaceDim, hV0_top, finrank_top]
    let e : NicholsDeg (rackBraidMap k R) 0 ≃ₗ[k] k :=
      (Submodule.quotEquivOfEqBot _ hker0)
    rw [e.finrank_eq, Module.finrank_self]
  have hg1 : 1 ≤ wordSubspaceDim k R c 1 := by
    have : Module.Finite k (NicholsDeg (rackBraidMap k R) 1) := module_finite_nicholsDeg R 1
    let w1 : Fin 1 → Y := fun _ => a
    have hw1_mem : nicholsProj (rackBraidMap k R) 1 (wordTensor k w1) ∈ wordSubspace k R c 1 :=
      Submodule.subset_span ⟨w1, fun _ => hac, rfl⟩
    have hw1_ne : nicholsProj (rackBraidMap k R) 1 (wordTensor k w1) ≠ 0 := by
      intro hzero
      have hker : wordTensor k w1 ∈ LinearMap.ker (quantumSym (rackBraidMap k R) 1) :=
        (Submodule.Quotient.mk_eq_zero _).mp hzero
      rw [LinearMap.mem_ker] at hker
      have hsym1 : quantumSym (rackBraidMap k R) 1 = LinearMap.id := by
        ext x; simp [quantumSym, rightMove]
      rw [hsym1, LinearMap.id_apply] at hker
      classical
      have hderiv := congrArg (skewDeriv k R a 0) hker
      rw [map_zero] at hderiv
      have hval : skewDeriv k R a 0 (wordTensor k w1) = (1 : k) := by
        change skewDeriv k R a 0 ((1 : k) ⊗ₜ[k] Finsupp.single a (1 : k)) = 1
        rw [(proof_lem_2_3_skew_deriv R).1 a a]
        simp
      rw [hval] at hderiv
      exact one_ne_zero hderiv
    have hnt : Nontrivial (wordSubspace k R c 1) :=
      ⟨⟨⟨_, hw1_mem⟩, 0, fun heq => hw1_ne (congrArg Subtype.val heq)⟩⟩
    exact Nat.succ_le_of_lt Module.finrank_pos
  have hrec : ∀ n : ℕ, 2 ≤ n →
      ∑ m ∈ Finset.range ((n - 2) / 2 + 1), wordSubspaceDim k R c m ≤ wordSubspaceDim k R c n :=
    quandle_recursion_step R hq a b hcb heng
  have hpoly : ∀ D n : ℕ,
      (max ((n : ℝ) - (quandleShift D : ℝ)) 0) ^ D /
          ((D.factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2)) ≤ (wordSubspaceDim k R c n : ℝ) :=
    poly_lower_bound_of_recursion (wordSubspaceDim k R c) hg0 hg1 hrec
  have hlog_g := log_bound_from_poly (wordSubspaceDim k R c) hpoly
  have hlog_le : ∀ n : ℕ,
      Real.log (wordSubspaceDim k R c n : ℝ) ≤ Real.log (nicholsDim (rackBraidMap k R) n : ℝ) := by
    intro n
    have hg_pos : (0 : ℝ) < (wordSubspaceDim k R c n : ℝ) := by
      have h0 := hpoly 0 n
      simp [quandleShift] at h0
      exact_mod_cast (by omega : 0 < wordSubspaceDim k R c n)
    exact Real.log_le_log hg_pos (by exact_mod_cast wordSubspaceDim_le_nicholsDim R c n)
  have hlog_chain : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in Filter.atTop,
        (1 / (2 * Real.log 2) - ε) * (Real.log (n : ℝ)) ^ 2 ≤
          Real.log (wordSubspaceDim k R c n : ℝ) ∧
        Real.log (wordSubspaceDim k R c n : ℝ) ≤
          Real.log (nicholsDim (rackBraidMap k R) n : ℝ) :=
    fun ε hε => (hlog_g ε hε).mono fun n hn => ⟨hn, hlog_le n⟩
  have hlog : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in Filter.atTop,
        (1 / (2 * Real.log 2) - ε) * (Real.log (n : ℝ)) ^ 2 ≤
          Real.log (nicholsDim (rackBraidMap k R) n : ℝ) :=
    fun ε hε => (hlog_chain ε hε).mono fun _ h => le_trans h.1 h.2
  have hgk := gkDim_eq_top_of_log_sq_bound (nicholsDim (rackBraidMap k R)) hlog
  exact ⟨⟨hg0, hg1⟩, hrec, hpoly, hlog_chain, hgk⟩

end Nichols072
