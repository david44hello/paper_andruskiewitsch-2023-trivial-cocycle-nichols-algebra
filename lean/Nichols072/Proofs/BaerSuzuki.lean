/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import Nichols072.Defs.Rack
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow

@[expose] public section

namespace Nichols072

private def conjSub {G : Type*} [Group G] (g : G) (H : Subgroup G) : Subgroup G :=
  Subgroup.map (MulAut.conj g).toMonoidHom H

private lemma mem_conjSub {G : Type*} [Group G] (g : G) (H : Subgroup G) (x : G) :
    x ∈ conjSub g H ↔ ∃ h ∈ H, g * h * g⁻¹ = x := by
  simp [conjSub, MulAut.conj_apply]

private lemma conjSub_mul {G : Type*} [Group G] (g₁ g₂ : G) (H : Subgroup G) :
    conjSub (g₁ * g₂) H = conjSub g₁ (conjSub g₂ H) := by
  ext x
  simp only [mem_conjSub]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨g₂ * h * g₂⁻¹, ⟨h, hh, rfl⟩, by group⟩
  · rintro ⟨y, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨h, hh, by group⟩

private lemma conjSub_one {G : Type*} [Group G] (H : Subgroup G) :
    conjSub (1 : G) H = H := by
  ext x
  simp [mem_conjSub]

private lemma conjSub_mono {G : Type*} [Group G] (g : G) {H K : Subgroup G} (h : H ≤ K) :
    conjSub g H ≤ conjSub g K :=
  Subgroup.map_mono h

private lemma isPGroup_conjSub {G : Type*} [Group G] {p : ℕ} {H : Subgroup G}
    (hH : IsPGroup p H) (g : G) : IsPGroup p (conjSub g H) :=
  hH.map (MulAut.conj g).toMonoidHom

private lemma mem_sup_induction {G : Type*} [Group G] {H K : Subgroup G} (P : G → Prop)
    {x : G} (hx : x ∈ H ⊔ K)
    (hH : ∀ a ∈ H, P a) (hK : ∀ b ∈ K, P b) (h1 : P 1)
    (hmul : ∀ a b, P a → P b → P (a * b)) (hinv : ∀ a, P a → P a⁻¹) : P x := by
  have hle : H ⊔ K ≤ Subgroup.closure ((H : Set G) ∪ (K : Set G)) :=
    sup_le (fun a ha => Subgroup.subset_closure (Or.inl ha))
      (fun b hb => Subgroup.subset_closure (Or.inr hb))
  have hx' := hle hx
  clear hx
  induction hx' using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with ha | hb
    · exact hH y ha
    · exact hK y hb
  | one => exact h1
  | mul a b _ _ ha hb => exact hmul a b ha hb
  | inv a _ ha => exact hinv a ha

private lemma subgroup_card_lt_of_lt {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (h : H < K) : Nat.card H < Nat.card K := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hsub : Finset.univ.filter (fun g : G => g ∈ H) ⊂ Finset.univ.filter (fun g : G => g ∈ K) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ g, h.le (Finset.mem_filter.mp hg).2⟩, ?_⟩
    intro heq
    apply ne_of_lt h
    ext g
    have := Finset.ext_iff.mp heq g
    simpa using this
  have h1 : Fintype.card H = (Finset.univ.filter (fun g : G => g ∈ H)).card :=
    Fintype.card_subtype _
  have h2 : Fintype.card K = (Finset.univ.filter (fun g : G => g ∈ K)).card :=
    Fintype.card_subtype _
  rw [h1, h2]
  exact Finset.card_lt_card hsub

private lemma normal_sup_of_normal {G : Type*} [Group G] (H K : Subgroup G)
    [H.Normal] [K.Normal] : (H ⊔ K).Normal := by
  constructor
  intro x hx g
  refine mem_sup_induction (fun y => g * y * g⁻¹ ∈ H ⊔ K) hx
    (fun a ha => Subgroup.mem_sup_left (Subgroup.Normal.conj_mem ‹H.Normal› a ha g))
    (fun b hb => Subgroup.mem_sup_right (Subgroup.Normal.conj_mem ‹K.Normal› b hb g))
    (by simp)
    (fun a b ha hb => by
      have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      rw [this]; exact (H ⊔ K).mul_mem ha hb)
    (fun a ha => by
      have : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
      rw [this]; exact (H ⊔ K).inv_mem ha)

private lemma exists_coatom_of_lt_top {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hH : H < ⊤) : ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M := by
  classical
  have : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let S : Finset (Subgroup G) := Finset.univ.filter (fun K => H ≤ K ∧ K < ⊤)
  have hSne : S.Nonempty := ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hH⟩⟩
  obtain ⟨M, hMS, hMmax⟩ := S.exists_max_image (fun K => Nat.card K) hSne
  have hMprop := (Finset.mem_filter.mp hMS).2
  refine ⟨M, ⟨ne_of_lt hMprop.2, ?_⟩, hMprop.1⟩
  intro K hMK
  by_contra hKtop
  have hKlt : K < ⊤ := lt_top_iff_ne_top.mpr hKtop
  have hKS : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hMprop.1 (le_of_lt hMK), hKlt⟩
  have hle : Nat.card K ≤ Nat.card M := hMmax K hKS
  have hlt : Nat.card M < Nat.card K := subgroup_card_lt_of_lt hMK
  omega

/-- Largest normal `p`-subgroup `O_p(G)` of a finite group `G`. -/
private noncomputable def pCore (p : ℕ) (G : Type*) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ IsPGroup p N}

private lemma le_pCore {G : Type*} [Group G] {p : ℕ} {N : Subgroup G}
    (hN : N.Normal) (hp : IsPGroup p N) : N ≤ pCore p G :=
  le_sSup ⟨hN, hp⟩

private lemma pCore_normal_and_isPGroup {G : Type*} [Group G] [Finite G] (p : ℕ) :
    (pCore p G).Normal ∧ IsPGroup p (pCore p G) := by
  classical
  have : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let S : Finset (Subgroup G) := Finset.univ.filter (fun N => N.Normal ∧ IsPGroup p N)
  have hEq : pCore p G = S.sup id := by
    apply le_antisymm
    · refine sSup_le ?_
      intro N hN
      exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ N, hN⟩)
    · refine Finset.sup_le ?_
      intro N hN
      exact le_sSup (Finset.mem_filter.mp hN).2
  rw [hEq]
  suffices h : ∀ T : Finset (Subgroup G), (∀ N ∈ T, N.Normal ∧ IsPGroup p N) →
      (T.sup id : Subgroup G).Normal ∧ IsPGroup p (T.sup id : Subgroup G) by
    exact h S (fun N hN => (Finset.mem_filter.mp hN).2)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sup_empty]
    exact ⟨inferInstance, IsPGroup.of_bot⟩
  | @insert A T hAT ih =>
    intro hAll
    rw [Finset.sup_insert]
    have hA := hAll A (Finset.mem_insert_self A T)
    have hT := ih (fun N hN => hAll N (Finset.mem_insert_of_mem hN))
    have : A.Normal := hA.1
    have : (T.sup id : Subgroup G).Normal := hT.1
    refine ⟨normal_sup_of_normal A (T.sup id), ?_⟩
    exact hA.2.to_sup_of_normal_right hT.2

private lemma pCore_map_mulEquiv {G : Type*} [Group G] [Finite G] (p : ℕ) (e : G ≃* G) :
    Subgroup.map e.toMonoidHom (pCore p G) = pCore p G := by
  have hle : ∀ f : G ≃* G, Subgroup.map f.toMonoidHom (pCore p G) ≤ pCore p G := by
    intro f
    have hcore := pCore_normal_and_isPGroup (G := G) p
    have hnorm : (Subgroup.map f.toMonoidHom (pCore p G)).Normal := by
      constructor
      rintro _ ⟨x, hx, rfl⟩ g
      refine ⟨f.symm g * x * (f.symm g)⁻¹, Subgroup.Normal.conj_mem hcore.1 x hx (f.symm g), ?_⟩
      simp
    exact le_pCore hnorm (hcore.2.map f.toMonoidHom)
  apply le_antisymm (hle e)
  intro x hx
  refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
  exact hle e.symm ⟨x, hx, rfl⟩

private lemma pCore_of_normal_le {G : Type*} [Group G] [Finite G] (p : ℕ)
    (K : Subgroup G) [K.Normal] :
    Subgroup.map K.subtype (pCore p K) ≤ pCore p G := by
  have hcoreK := pCore_normal_and_isPGroup (G := K) p
  have hp : IsPGroup p (Subgroup.map K.subtype (pCore p K)) := hcoreK.2.map K.subtype
  have hnorm : (Subgroup.map K.subtype (pCore p K)).Normal := by
    constructor
    rintro _ ⟨x, hx, rfl⟩ g
    let e : K ≃* K := {
      toFun := fun y => ⟨g * y.1 * g⁻¹, Subgroup.Normal.conj_mem ‹K.Normal› y.1 y.2 g⟩
      invFun := fun y => ⟨g⁻¹ * y.1 * g, by
        simpa using Subgroup.Normal.conj_mem ‹K.Normal› y.1 y.2 g⁻¹⟩
      left_inv := fun y => Subtype.ext (by group)
      right_inv := fun y => Subtype.ext (by group)
      map_mul' := fun y z => Subtype.ext (by
        change g * (y.1 * z.1) * g⁻¹ = (g * y.1 * g⁻¹) * (g * z.1 * g⁻¹)
        group)
    }
    have hmem : e x ∈ pCore p K := by
      rw [← pCore_map_mulEquiv p e]
      exact ⟨x, hx, rfl⟩
    exact ⟨e x, hmem, rfl⟩
  exact le_pCore hnorm hp

/-- Relative normal closure of `X` inside `L`: generated by `{l * x * l⁻¹ | l ∈ L, x ∈ X}`. -/
private def relNormalClosure {G : Type*} [Group G] (L X : Subgroup G) : Subgroup G :=
  Subgroup.closure {g : G | ∃ l ∈ L, ∃ x ∈ X, g = l * x * l⁻¹}

private lemma le_relNormalClosure {G : Type*} [Group G] (L X : Subgroup G) :
    X ≤ relNormalClosure L X := by
  intro x hx
  exact Subgroup.subset_closure ⟨1, L.one_mem, x, hx, by group⟩

private lemma relNormalClosure_le {G : Type*} [Group G] {L X : Subgroup G} (hXL : X ≤ L) :
    relNormalClosure L X ≤ L := by
  rw [relNormalClosure, Subgroup.closure_le]
  rintro g ⟨l, hl, x, hx, rfl⟩
  exact L.mul_mem (L.mul_mem hl (hXL hx)) (L.inv_mem hl)

private lemma relNormalClosure_le_of_normalized {G : Type*} [Group G] {L X K : Subgroup G}
    (hXK : X ≤ K) (hnorm : ∀ l ∈ L, ∀ k ∈ K, l * k * l⁻¹ ∈ K) :
    relNormalClosure L X ≤ K := by
  rw [relNormalClosure, Subgroup.closure_le]
  rintro g ⟨l, hl, x, hx, rfl⟩
  exact hnorm l hl x (hXK hx)

private lemma le_normalizer_of_relNormalClosure_eq {G : Type*} [Group G] {L X : Subgroup G}
    (heq : relNormalClosure L X = X) : L ≤ Subgroup.normalizer (X : Set G) := by
  intro l hl
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    have hmem : l * x * l⁻¹ ∈ relNormalClosure L X :=
      Subgroup.subset_closure ⟨l, hl, x, hx, rfl⟩
    rwa [heq] at hmem
  · intro hx
    have hmem : l⁻¹ * (l * x * l⁻¹) * (l⁻¹)⁻¹ ∈ relNormalClosure L X :=
      Subgroup.subset_closure ⟨l⁻¹, L.inv_mem hl, l * x * l⁻¹, hx, rfl⟩
    rw [heq] at hmem
    simpa [mul_assoc] using hmem

private lemma relNormalClosure_lt_of_nilpotent {G : Type*} [Group G] [Finite G]
    {L X : Subgroup G} (hXL : X < L) (hnil : Group.IsNilpotent L) :
    relNormalClosure L X < L := by
  have hsub_lt : X.subgroupOf L < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply ne_of_lt hXL
    apply le_antisymm (le_of_lt hXL)
    intro l hl
    have : (⟨l, hl⟩ : L) ∈ X.subgroupOf L := by rw [htop]; trivial
    exact this
  obtain ⟨K, hKcoat, hXK⟩ := exists_coatom_of_lt_top hsub_lt
  have hKnorm : K.Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := L)).out 1 3 rfl rfl).mp hnil K hKcoat
  let K' : Subgroup G := Subgroup.map L.subtype K
  have hXK' : X ≤ K' := by
    intro x hx
    exact ⟨⟨x, (le_of_lt hXL) hx⟩, hXK hx, rfl⟩
  have hK'lt : K' < L := by
    refine lt_of_le_of_ne ?_ ?_
    · rintro _ ⟨k, _, rfl⟩; exact k.2
    · intro heq
      apply hKcoat.1
      rw [eq_top_iff]
      intro l _
      have : l.1 ∈ K' := by rw [heq]; exact l.2
      obtain ⟨k, hk, hkl⟩ := this
      have : k = l := Subtype.ext hkl
      rwa [← this]
  have hnormK' : ∀ l ∈ L, ∀ k ∈ K', l * k * l⁻¹ ∈ K' := by
    rintro l hl _ ⟨k, hk, rfl⟩
    refine ⟨⟨l, hl⟩ * k * ⟨l, hl⟩⁻¹, Subgroup.Normal.conj_mem hKnorm k hk ⟨l, hl⟩, rfl⟩
  exact lt_of_le_of_lt (relNormalClosure_le_of_normalized hXK' hnormK') hK'lt

/-- Descending normal-closure chain `L_0 = M`, `L_{n+1} = relNormalClosure L_n X`. -/
private def descChain {G : Type*} [Group G] (M X : Subgroup G) : ℕ → Subgroup G
  | 0 => M
  | n + 1 => relNormalClosure (descChain M X n) X

private lemma le_descChain {G : Type*} [Group G] {M X : Subgroup G} (hXM : X ≤ M) :
    ∀ n, X ≤ descChain M X n
  | 0 => hXM
  | _ + 1 => le_relNormalClosure _ _

private lemma descChain_antitone_step {G : Type*} [Group G] {M X : Subgroup G} (hXM : X ≤ M)
    (n : ℕ) : descChain M X (n + 1) ≤ descChain M X n :=
  relNormalClosure_le (le_descChain hXM n)

private lemma descChain_le_self {G : Type*} [Group G] {M X : Subgroup G} (hXM : X ≤ M) :
    ∀ n, descChain M X n ≤ M
  | 0 => le_rfl
  | n + 1 => le_trans (descChain_antitone_step hXM n) (descChain_le_self hXM n)

private lemma descChain_reaches {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {M X : Subgroup G} (hXM : X ≤ M) (hXp : X ≤ Subgroup.map M.subtype (pCore p M)) :
    ∃ n : ℕ, descChain M X n = X := by
  let P : Subgroup G := Subgroup.map M.subtype (pCore p M)
  have hcoreM := pCore_normal_and_isPGroup (G := M) p
  have hP_p : IsPGroup p P := hcoreM.2.map M.subtype
  have hP_norm : ∀ m ∈ M, ∀ z ∈ P, m * z * m⁻¹ ∈ P := by
    rintro m hm _ ⟨z, hz, rfl⟩
    exact ⟨⟨m, hm⟩ * z * ⟨m, hm⟩⁻¹, Subgroup.Normal.conj_mem hcoreM.1 z hz ⟨m, hm⟩, rfl⟩
  have h1_le_P : descChain M X 1 ≤ P :=
    relNormalClosure_le_of_normalized hXp hP_norm
  have hge1_le_P : ∀ k : ℕ, descChain M X (k + 1) ≤ P := by
    intro k
    induction k with
    | zero => exact h1_le_P
    | succ k ih => exact le_trans (descChain_antitone_step hXM (k + 1)) ih
  suffices h : ∀ c k : ℕ, Nat.card (descChain M X (k + 1)) ≤ c → ∃ n, descChain M X n = X by
    exact h (Nat.card (descChain M X 1)) 0 le_rfl
  intro c
  induction c with
  | zero =>
    intro k hk
    have hpos : 0 < Nat.card (descChain M X (k + 1)) := Nat.card_pos
    omega
  | succ c ih =>
    intro k hk
    by_cases heq : descChain M X (k + 1) = X
    · exact ⟨k + 1, heq⟩
    · have hXlt : X < descChain M X (k + 1) :=
        lt_of_le_of_ne (le_descChain hXM (k + 1)) (Ne.symm heq)
      have hPsub : IsPGroup p (descChain M X (k + 1)) := hP_p.to_le (hge1_le_P k)
      have hnil : Group.IsNilpotent (descChain M X (k + 1)) := hPsub.isNilpotent
      have hlt : descChain M X (k + 2) < descChain M X (k + 1) :=
        relNormalClosure_lt_of_nilpotent hXlt hnil
      have hcard_lt : Nat.card (descChain M X (k + 2)) < Nat.card (descChain M X (k + 1)) :=
        subgroup_card_lt_of_lt hlt
      exact ih (k + 1) (Nat.le_of_lt_succ (lt_of_lt_of_le hcard_lt hk))

/-- Conjugate-generated subgroups: `X = ⟨⋃ g ∈ S, conjSub g P⟩` for some `S : Set G`. -/
private def IsConjGen {G : Type*} [Group G] (P X : Subgroup G) : Prop :=
  ∃ S : Set G, X = Subgroup.closure (⋃ g ∈ S, (conjSub g P : Set G))

private lemma isConjGen_self {G : Type*} [Group G] (P : Subgroup G) : IsConjGen P P := by
  refine ⟨{1}, ?_⟩
  simp [conjSub_one]

private lemma isConjGen_relNormalClosure {G : Type*} [Group G] {P L X : Subgroup G}
    (hX : IsConjGen P X) : IsConjGen P (relNormalClosure L X) := by
  obtain ⟨S, rfl⟩ := hX
  refine ⟨{k : G | ∃ l ∈ L, ∃ s ∈ S, k = l * s}, ?_⟩
  apply le_antisymm
  · rw [relNormalClosure, Subgroup.closure_le]
    rintro _ ⟨l, hl, x, hx, rfl⟩
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      simp only [Set.mem_iUnion] at hy
      obtain ⟨s, hs, hy_conj⟩ := hy
      apply Subgroup.subset_closure
      simp only [Set.mem_iUnion]
      refine ⟨l * s, ⟨l, hl, s, hs, rfl⟩, ?_⟩
      rw [conjSub_mul, SetLike.mem_coe, mem_conjSub]
      exact ⟨y, hy_conj, rfl⟩
    | one => simp
    | mul a b _ _ ha hb =>
      have : l * (a * b) * l⁻¹ = (l * a * l⁻¹) * (l * b * l⁻¹) := by group
      rw [this]
      exact Subgroup.mul_mem _ ha hb
    | inv a _ ha =>
      have : l * a⁻¹ * l⁻¹ = (l * a * l⁻¹)⁻¹ := by group
      rw [this]
      exact Subgroup.inv_mem _ ha
  · rw [Subgroup.closure_le]
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨k, ⟨l, hl, s, hs, rfl⟩, hy_conj⟩ := hy
    rw [conjSub_mul, SetLike.mem_coe, mem_conjSub] at hy_conj
    obtain ⟨z, hz, rfl⟩ := hy_conj
    refine Subgroup.subset_closure ⟨l, hl, z, ?_, rfl⟩
    apply Subgroup.subset_closure
    simp only [Set.mem_iUnion]
    exact ⟨s, hs, hz⟩

private lemma conjGen_le_of_conj_le {G : Type*} [Group G] {P X K Q : Subgroup G}
    (hX : IsConjGen P X) (hXK : X ≤ K)
    (hQ : ∀ g : G, conjSub g P ≤ K → conjSub g P ≤ Q) :
    X ≤ Q := by
  obtain ⟨S, rfl⟩ := hX
  rw [Subgroup.closure_le]
  intro y hy
  simp only [Set.mem_iUnion] at hy
  obtain ⟨g, hg, hy_mem⟩ := hy
  have hgK : conjSub g P ≤ K := by
    intro z hz
    apply hXK
    apply Subgroup.subset_closure
    simp only [Set.mem_iUnion]
    exact ⟨g, hg, hz⟩
  exact hQ g hgK hy_mem

/-- `p`-group Baer–Suzuki theorem (Isaacs, Theorem 2.12): if `P` is a `p`-subgroup of a finite
group `G` such that `⟨P, P^g⟩` is a `p`-group for every `g ∈ G`, then `P ≤ O_p(G)`. -/
private lemma baer_pgroup_aux :
    ∀ n : ℕ, ∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ n →
      ∀ (p : ℕ) [Fact p.Prime] (P : Subgroup G),
        IsPGroup p P →
        (∀ g : G, IsPGroup p (P ⊔ conjSub g P : Subgroup G)) →
        P ≤ pCore p G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcard p _ P hP hpair
    by_contra hnot
    have hIH_conj : ∀ (K : Subgroup G), K < ⊤ → ∀ g : G, conjSub g P ≤ K →
        conjSub g P ≤ Subgroup.map K.subtype (pCore p K) := by
      intro K hKlt g hgK
      have hKcard : Nat.card K < n :=
        lt_of_lt_of_le
          ((subgroup_card_lt_of_lt hKlt).trans_eq (Nat.card_congr Subgroup.topEquiv.toEquiv)) hcard
      let Pg : Subgroup K := (conjSub g P).subgroupOf K
      have hPg_p : IsPGroup p Pg := (isPGroup_conjSub hP g).comap_subtype
      have hPg_pair : ∀ k : K, IsPGroup p (Pg ⊔ conjSub k Pg : Subgroup K) := by
        intro k
        have hmap_le : Subgroup.map K.subtype (Pg ⊔ conjSub k Pg) ≤
            conjSub g (P ⊔ conjSub (g⁻¹ * k.1 * g) P) := by
          rw [Subgroup.map_sup]
          refine sup_le ?_ ?_
          · rintro _ ⟨⟨x, hxK⟩, hxPg, rfl⟩
            change x ∈ conjSub g P at hxPg
            rw [mem_conjSub] at hxPg ⊢
            obtain ⟨a, ha, rfl⟩ := hxPg
            exact ⟨a, Subgroup.mem_sup_left ha, rfl⟩
          · rintro _ ⟨y, hy, rfl⟩
            rw [SetLike.mem_coe, mem_conjSub] at hy
            obtain ⟨⟨x, hxK⟩, hxPg, rfl⟩ := hy
            change x ∈ conjSub g P at hxPg
            rw [mem_conjSub] at hxPg
            obtain ⟨a, ha, rfl⟩ := hxPg
            rw [mem_conjSub]
            refine ⟨(g⁻¹ * k.1 * g) * a * (g⁻¹ * k.1 * g)⁻¹,
              Subgroup.mem_sup_right ?_, by simp only [Subgroup.coe_subtype, Subgroup.coe_mul, InvMemClass.coe_inv]; group⟩
            rw [mem_conjSub]
            exact ⟨a, ha, rfl⟩
        have hsup_p : IsPGroup p (Subgroup.map K.subtype (Pg ⊔ conjSub k Pg)) :=
          (isPGroup_conjSub (hpair (g⁻¹ * k.1 * g)) g).to_le hmap_le
        exact (hsup_p.comap_of_injective K.subtype K.subtype_injective).to_le
          (fun x hx => ⟨x, hx, rfl⟩)
      have hle_core : Pg ≤ pCore p K := ih (Nat.card K) hKcard K le_rfl p Pg hPg_p hPg_pair
      intro x hx
      exact ⟨⟨x, hgK hx⟩, hle_core hx, rfl⟩
    have huniq_coatom : ∀ M₁ M₂ : Subgroup G, IsCoatom M₁ → IsCoatom M₂ → P ≤ M₁ → P ≤ M₂ → M₁ = M₂ := by
      intro M₁ M₂ hM₁ hM₂ hPM₁ hPM₂
      by_contra hne
      classical
      have : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
      let IsGood : Subgroup G → Prop := fun X =>
        P ≤ X ∧ X < ⊤ ∧ IsConjGen P X ∧
        ∃ A B : Subgroup G, IsCoatom A ∧ IsCoatom B ∧ A ≠ B ∧ X ≤ A ∧ X ≤ B
      have hGoodP : IsGood P :=
        ⟨le_rfl, lt_of_le_of_lt hPM₁ (lt_top_iff_ne_top.mpr hM₁.1), isConjGen_self P,
          M₁, M₂, hM₁, hM₂, hne, hPM₁, hPM₂⟩
      let S : Finset (Subgroup G) := Finset.univ.filter IsGood
      have hSne : S.Nonempty := ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ P, hGoodP⟩⟩
      obtain ⟨X, hXS, hXmax⟩ := S.exists_max_image (fun K => Nat.card K) hSne
      obtain ⟨hPX, _hXlt, hXgen, A, B, hA, hB, hAB, hXA, hXB⟩ := (Finset.mem_filter.mp hXS).2
      have hXA_core : X ≤ Subgroup.map A.subtype (pCore p A) :=
        conjGen_le_of_conj_le hXgen hXA
          (fun g hgA => hIH_conj A (lt_top_iff_ne_top.mpr hA.1) g hgA)
      have hXp : IsPGroup p X :=
        ((pCore_normal_and_isPGroup (G := A) p).2.map A.subtype).to_le hXA_core
      have hXnotNorm : ¬ X.Normal := by
        intro hXn
        exact hnot (le_trans hPX (le_pCore hXn hXp))
      have hnorm_lt : Subgroup.normalizer (X : Set G) < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        apply hXnotNorm
        constructor
        intro x hx g
        have hg : g ∈ Subgroup.normalizer (X : Set G) := by rw [htop]; trivial
        exact (Subgroup.mem_normalizer_iff.mp hg x).mp hx
      obtain ⟨C, hC, hNormC⟩ := exists_coatom_of_lt_top hnorm_lt
      have hPick : ∃ M : Subgroup G, IsCoatom M ∧ M ≠ C ∧ X ≤ M ∧
          X ≤ Subgroup.map M.subtype (pCore p M) := by
        by_cases hAC : A = C
        · subst hAC
          have hXB_core : X ≤ Subgroup.map B.subtype (pCore p B) :=
            conjGen_le_of_conj_le hXgen hXB
              (fun g hgB => hIH_conj B (lt_top_iff_ne_top.mpr hB.1) g hgB)
          exact ⟨B, hB, Ne.symm hAB, hXB, hXB_core⟩
        · exact ⟨A, hA, hAC, hXA, hXA_core⟩
      obtain ⟨M, hM, hMC, hXM, hXM_core⟩ := hPick
      have hex := descChain_reaches hXM hXM_core
      let s := Nat.find hex
      have hs_eq : descChain M X s = X := Nat.find_spec hex
      have hs_pos : 0 < s := by
        by_contra hs0
        have hs0' : s = 0 := by omega
        rw [hs0'] at hs_eq
        change M = X at hs_eq
        have hMA : M ≤ A := hs_eq ▸ hXA
        have hMB : M ≤ B := hs_eq ▸ hXB
        have h1 : M = A := by
          rcases eq_or_lt_of_le hMA with rfl | hlt
          · rfl
          · exact absurd (hM.2 A hlt) hA.1
        have h2 : M = B := by
          rcases eq_or_lt_of_le hMB with rfl | hlt
          · rfl
          · exact absurd (hM.2 B hlt) hB.1
        exact hAB (h1.symm.trans h2)
      have hs_gt1 : 1 < s := by
        by_contra hle1
        have hs1 : s = 1 := by omega
        rw [hs1] at hs_eq
        change relNormalClosure M X = X at hs_eq
        have hMC_le : M ≤ C := le_trans (le_normalizer_of_relNormalClosure_eq hs_eq) hNormC
        rcases eq_or_lt_of_le hMC_le with rfl | hlt
        · exact hMC rfl
        · exact hC.1 (hM.2 C hlt)
      let Y := descChain M X (s - 1)
      have hY_ne_X : Y ≠ X := Nat.find_min hex (by omega)
      have hX_lt_Y : X < Y := lt_of_le_of_ne (le_descChain hXM (s - 1)) (Ne.symm hY_ne_X)
      have hY_le_M : Y ≤ M := descChain_le_self hXM (s - 1)
      have hY_eq_rel : relNormalClosure Y X = X := by
        have : s - 1 + 1 = s := by omega
        change descChain M X (s - 1 + 1) = X
        rw [this]
        exact hs_eq
      have hY_le_C : Y ≤ C := le_trans (le_normalizer_of_relNormalClosure_eq hY_eq_rel) hNormC
      have hY_gen : IsConjGen P Y := by
        have hsm : s - 1 = (s - 2) + 1 := by omega
        change IsConjGen P (descChain M X (s - 1))
        rw [hsm]
        exact isConjGen_relNormalClosure hXgen
      have hGoodY : IsGood Y :=
        ⟨le_trans hPX (le_of_lt hX_lt_Y),
         lt_of_le_of_lt hY_le_M (lt_top_iff_ne_top.mpr hM.1),
         hY_gen, M, C, hM, hC, hMC, hY_le_M, hY_le_C⟩
      have hle_card : Nat.card Y ≤ Nat.card X :=
        hXmax Y (Finset.mem_filter.mpr ⟨Finset.mem_univ Y, hGoodY⟩)
      have hlt_card : Nat.card X < Nat.card Y := subgroup_card_lt_of_lt hX_lt_Y
      omega
    have hPlt : P < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply hnot
      rw [htop]
      exact le_pCore (inferInstance : (⊤ : Subgroup G).Normal) (htop ▸ hP)
    obtain ⟨M, hM, hPM⟩ := exists_coatom_of_lt_top hPlt
    have hconj_le_M : ∀ g : G, conjSub g P ≤ M := by
      intro g
      have hsup_lt : (P ⊔ conjSub g P : Subgroup G) < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        apply hnot
        have hGp : IsPGroup p (⊤ : Subgroup G) := htop ▸ hpair g
        exact le_trans le_top (le_pCore (inferInstance : (⊤ : Subgroup G).Normal) hGp)
      obtain ⟨M', hM', hsupM'⟩ := exists_coatom_of_lt_top hsup_lt
      have hMM' : M = M' := huniq_coatom M M' hM hM' hPM (le_trans le_sup_left hsupM')
      rw [hMM']
      exact le_trans le_sup_right hsupM'
    let N : Subgroup G := Subgroup.normalClosure (P : Set G)
    have hN_le_M : N ≤ M := by
      rw [show N = Subgroup.closure (Group.conjugatesOfSet (P : Set G)) from rfl, Subgroup.closure_le]
      intro y hy
      rw [Group.mem_conjugatesOfSet_iff] at hy
      obtain ⟨a, ha, hconj⟩ := hy
      rw [isConj_iff] at hconj
      obtain ⟨g, rfl⟩ := hconj
      exact hconj_le_M g ((mem_conjSub g P _).mpr ⟨a, ha, rfl⟩)
    have hNlt : N < ⊤ := lt_of_le_of_lt hN_le_M (lt_top_iff_ne_top.mpr hM.1)
    have hPN : P ≤ N := Subgroup.subset_normalClosure
    have hP_in_coreN : P ≤ Subgroup.map N.subtype (pCore p N) := by
      have := hIH_conj N hNlt 1 (by simpa [conjSub_one] using hPN)
      simpa [conjSub_one] using this
    exact hnot (le_trans hP_in_coreN (pCore_of_normal_le p N))

private lemma baer_pgroup {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Subgroup G) (hP : IsPGroup p P)
    (hpair : ∀ g : G, IsPGroup p (P ⊔ conjSub g P : Subgroup G)) :
    P ≤ pCore p G :=
  baer_pgroup_aux (Nat.card G) G le_rfl p P hP hpair

private lemma coprime_normal_sup_equiv {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) [H.Normal] [K.Normal]
    (hcop : Nat.Coprime (Nat.card H) (Nat.card K)) :
    Nonempty ((H × K) ≃* (H ⊔ K : Subgroup G)) := by
  have hdisj : H ⊓ K = ⊥ := by
    rw [Subgroup.eq_bot_iff_card]
    have h1 : Nat.card (H ⊓ K : Subgroup G) ∣ Nat.card H := Subgroup.card_dvd_of_le inf_le_left
    have h2 : Nat.card (H ⊓ K : Subgroup G) ∣ Nat.card K := Subgroup.card_dvd_of_le inf_le_right
    exact Nat.eq_one_of_dvd_coprimes hcop h1 h2
  have hcomm : ∀ a ∈ H, ∀ b ∈ K, a * b = b * a := by
    intro a ha b hb
    have h1' : a * (b * a⁻¹ * b⁻¹) ∈ H :=
      H.mul_mem ha (Subgroup.Normal.conj_mem ‹H.Normal› a⁻¹ (H.inv_mem ha) b)
    have h2' : (a * b * a⁻¹) * b⁻¹ ∈ K :=
      K.mul_mem (Subgroup.Normal.conj_mem ‹K.Normal› b hb a) (K.inv_mem hb)
    have hmem : a * b * a⁻¹ * b⁻¹ ∈ H ⊓ K := by
      refine ⟨?_, h2'⟩
      simpa [mul_assoc] using h1'
    rw [hdisj, Subgroup.mem_bot] at hmem
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = 1 * (b * a) := by rw [hmem]
      _ = b * a := one_mul _
  let φ : H × K →* (H ⊔ K : Subgroup G) := {
    toFun := fun x => ⟨x.1.1 * x.2.1, Subgroup.mul_mem _ (Subgroup.mem_sup_left x.1.2)
      (Subgroup.mem_sup_right x.2.2)⟩
    map_one' := Subtype.ext (mul_one 1)
    map_mul' := fun x y => by
      apply Subtype.ext
      change (x.1.1 * y.1.1) * (x.2.1 * y.2.1) = (x.1.1 * x.2.1) * (y.1.1 * y.2.1)
      have hc := hcomm y.1.1 y.1.2 x.2.1 x.2.2
      calc (x.1.1 * y.1.1) * (x.2.1 * y.2.1)
          = x.1.1 * (y.1.1 * x.2.1) * y.2.1 := by group
        _ = x.1.1 * (x.2.1 * y.1.1) * y.2.1 := by rw [hc]
        _ = (x.1.1 * x.2.1) * (y.1.1 * y.2.1) := by group
  }
  have hsurj : Function.Surjective φ := by
    intro ⟨z, hz⟩
    have hex : ∃ a ∈ H, ∃ b ∈ K, a * b = z := by
      refine mem_sup_induction (fun y => ∃ a ∈ H, ∃ b ∈ K, a * b = y) hz
        (fun a ha => ⟨a, ha, 1, K.one_mem, mul_one a⟩)
        (fun b hb => ⟨1, H.one_mem, b, hb, one_mul b⟩)
        ⟨1, H.one_mem, 1, K.one_mem, mul_one 1⟩
        ?_ ?_
      · rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂, H.mul_mem ha₁ ha₂, b₁ * b₂, K.mul_mem hb₁ hb₂, ?_⟩
        have hc := hcomm a₂ ha₂ b₁ hb₁
        calc (a₁ * a₂) * (b₁ * b₂) = a₁ * (a₂ * b₁) * b₂ := by group
          _ = a₁ * (b₁ * a₂) * b₂ := by rw [hc]
          _ = (a₁ * b₁) * (a₂ * b₂) := by group
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨a⁻¹, H.inv_mem ha, b⁻¹, K.inv_mem hb, ?_⟩
        have hc := hcomm a⁻¹ (H.inv_mem ha) b⁻¹ (K.inv_mem hb)
        rw [hc, mul_inv_rev]
    obtain ⟨a, ha, b, hb, rfl⟩ := hex
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  have hinj : Function.Injective φ := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    have hval : a₁.1 * b₁.1 = a₂.1 * b₂.1 := congrArg Subtype.val heq
    have hmem : a₂.1⁻¹ * a₁.1 ∈ H ⊓ K := by
      refine ⟨H.mul_mem (H.inv_mem a₂.2) a₁.2, ?_⟩
      have : a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ := by
        calc a₂.1⁻¹ * a₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) * b₁.1⁻¹ := by group
          _ = a₂.1⁻¹ * (a₂.1 * b₂.1) * b₁.1⁻¹ := by rw [hval]
          _ = b₂.1 * b₁.1⁻¹ := by group
      rw [this]
      exact K.mul_mem b₂.2 (K.inv_mem b₁.2)
    rw [hdisj, Subgroup.mem_bot] at hmem
    have ha : a₁ = a₂ := Subtype.ext (by
      calc a₁.1 = a₂.1 * (a₂.1⁻¹ * a₁.1) := by group
        _ = a₂.1 * 1 := by rw [hmem]
        _ = a₂.1 := mul_one _)
    subst ha
    have hb : b₁ = b₂ := Subtype.ext (mul_left_cancel hval)
    subst hb
    rfl
  exact ⟨MulEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩

/-- Every element of a finite group is a product of prime-power elements in its cyclic subgroup. -/
private lemma mem_sup_pCore_of_prime_parts {G : Type*} [Group G] [Finite G]
    (S : Finset ℕ) {x : G}
    (hord : ∀ p : ℕ, p.Prime → p ∣ orderOf x → p ∈ S)
    (hpart : ∀ p ∈ S, ∀ y ∈ Subgroup.zpowers x, IsPGroup p (Subgroup.zpowers y) → y ∈ pCore p G) :
    x ∈ (S.sup (fun p => pCore p G) : Subgroup G) := by
  have hfin : IsOfFinOrder x := isOfFinOrder_of_finite x
  suffices h : ∀ m : ℕ, 0 < m → ∀ y ∈ Subgroup.zpowers x, orderOf y ∣ m →
      (∀ p : ℕ, p.Prime → p ∣ m → p ∈ S) → y ∈ (S.sup (fun p => pCore p G) : Subgroup G) by
    exact h (orderOf x) hfin.orderOf_pos x (Subgroup.mem_zpowers x) dvd_rfl hord
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm y hy hy_dvd hm_primes
    by_cases hm1 : m = 1
    · subst hm1
      have : orderOf y = 1 := Nat.dvd_one.mp hy_dvd
      rw [orderOf_eq_one_iff.mp this]
      exact Subgroup.one_mem _
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      have : Fact p.Prime := ⟨hp⟩
      let k := m.factorization p
      have hk_pos : 0 < k := Nat.Prime.factorization_pos_of_dvd hp (Nat.ne_of_gt hm) hpm
      let a := p ^ k
      let b := m / a
      have ha_dvd : a ∣ m := Nat.ordProj_dvd m p
      have hab : a * b = m := Nat.mul_div_cancel' ha_dvd
      have hcop : Nat.Coprime a b := by
        have hnot : ¬ p ∣ b := by
          intro hpb
          have : p ^ (k + 1) ∣ m := by
            rw [pow_succ, ← hab]
            exact mul_dvd_mul_left a hpb
          have hle := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm)).mp this
          omega
        exact (hp.coprime_iff_not_dvd.mpr hnot).pow_left k
      have hbez := Nat.gcd_eq_gcd_ab a b
      rw [hcop.gcd_eq_one] at hbez
      let u : ℤ := Nat.gcdA a b
      let v : ℤ := Nat.gcdB a b
      have huv : (a : ℤ) * u + (b : ℤ) * v = 1 := by
        simpa [u, v] using hbez.symm
      let y1 : G := y ^ ((b : ℤ) * v)
      let y2 : G := y ^ ((a : ℤ) * u)
      have hy_eq : y = y1 * y2 := by
        calc y = y ^ (1 : ℤ) := (zpow_one y).symm
          _ = y ^ ((b : ℤ) * v + (a : ℤ) * u) := by rw [add_comm, huv]
          _ = y1 * y2 := zpow_add y _ _
      have hy1_mem : y1 ∈ Subgroup.zpowers x := Subgroup.zpow_mem _ hy _
      have hy2_mem : y2 ∈ Subgroup.zpowers x := Subgroup.zpow_mem _ hy _
      have hy_pow_m : y ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp hy_dvd
      have hy1_a : y1 ^ a = 1 := by
        rw [← zpow_natCast, show y1 = y ^ ((b : ℤ) * v) from rfl, ← zpow_mul]
        have heq : (b : ℤ) * v * (a : ℤ) = (m : ℤ) * v := by
          rw [← hab]; push_cast; ring
        rw [heq, zpow_mul, zpow_natCast, hy_pow_m, one_zpow]
      have hy2_b : y2 ^ b = 1 := by
        rw [← zpow_natCast, show y2 = y ^ ((a : ℤ) * u) from rfl, ← zpow_mul]
        have heq : (a : ℤ) * u * (b : ℤ) = (m : ℤ) * u := by
          rw [← hab]; push_cast; ring
        rw [heq, zpow_mul, zpow_natCast, hy_pow_m, one_zpow]
      have hy1_ord : orderOf y1 ∣ p ^ k := orderOf_dvd_iff_pow_eq_one.mpr hy1_a
      have hy2_ord : orderOf y2 ∣ b := orderOf_dvd_iff_pow_eq_one.mpr hy2_b
      have hpS : p ∈ S := hm_primes p hp hpm
      have hy1_pg : IsPGroup p (Subgroup.zpowers y1) := by
        rw [isPGroup_iff_card_dvd_pow]
        refine ⟨k, ?_⟩
        rw [Nat.card_zpowers]
        exact hy1_ord
      have hy1_core : y1 ∈ (S.sup (fun q => pCore q G) : Subgroup G) := by
        have h1 : y1 ∈ pCore p G := hpart p hpS y1 hy1_mem hy1_pg
        exact (Finset.le_sup (f := fun q => pCore q G) hpS) h1
      have ha_gt1 : 1 < a := one_lt_pow₀ hp.one_lt (Nat.ne_of_gt hk_pos)
      have hb_pos : 0 < b := by
        by_contra hb0
        push Not at hb0
        have hb' : b = 0 := Nat.eq_zero_of_le_zero hb0
        rw [hb', mul_zero] at hab
        exact Nat.ne_of_gt hm hab.symm
      have hb_lt : b < m := by
        rw [← hab]
        exact lt_mul_of_one_lt_left hb_pos ha_gt1
      have hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q ∈ S := by
        intro q hq hqb
        exact hm_primes q hq (dvd_trans hqb ⟨a, by rw [mul_comm, hab]⟩)
      have hy2_core : y2 ∈ (S.sup (fun q => pCore q G) : Subgroup G) :=
        ih b hb_lt hb_pos y2 hy2_mem hy2_ord hb_primes
      rw [hy_eq]
      exact Subgroup.mul_mem _ hy1_core hy2_core

private lemma sup_pCore_normal_nilpotent_card {G : Type*} [Group G] [Finite G]
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (S.sup (fun p => pCore p G) : Subgroup G).Normal ∧
    Group.IsNilpotent (S.sup (fun p => pCore p G) : Subgroup G) ∧
    ∀ q : ℕ, q.Prime → q ∣ Nat.card (S.sup (fun p => pCore p G) : Subgroup G) → q ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    change (⊥ : Subgroup G).Normal ∧ Group.IsNilpotent (⊥ : Subgroup G) ∧
      ∀ q : ℕ, q.Prime → q ∣ Nat.card (⊥ : Subgroup G) → q ∈ (∅ : Finset ℕ)
    refine ⟨inferInstance, inferInstance, ?_⟩
    intro q hq hqdvd
    have hcard1 : Nat.card (⊥ : Subgroup G) = 1 := Subgroup.card_bot
    rw [hcard1] at hqdvd
    exact absurd (Nat.dvd_one.mp hqdvd) hq.ne_one
  | @insert p T hpT ih =>
    rw [Finset.sup_insert]
    have hp : p.Prime := hS p (Finset.mem_insert_self p T)
    have : Fact p.Prime := ⟨hp⟩
    have hT := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    have hcore := pCore_normal_and_isPGroup (G := G) p
    have : (pCore p G).Normal := hcore.1
    have : (T.sup (fun q => pCore q G) : Subgroup G).Normal := hT.1
    have : Group.IsNilpotent (pCore p G) := hcore.2.isNilpotent
    have : Group.IsNilpotent (T.sup (fun q => pCore q G) : Subgroup G) := hT.2.1
    have hcop : Nat.Coprime (Nat.card (pCore p G))
        (Nat.card (T.sup (fun q => pCore q G) : Subgroup G)) := by
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hcore.2
      rw [hk]
      refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left k
      intro hpdvd
      exact hpT (hT.2.2 p hp hpdvd)
    obtain ⟨e⟩ := coprime_normal_sup_equiv (pCore p G) (T.sup (fun q => pCore q G)) hcop
    refine ⟨normal_sup_of_normal _ _, (Group.isNilpotent_congr e).mp inferInstance, ?_⟩
    intro q hq hqdvd
    have hcard_eq : Nat.card (pCore p G ⊔ (T.sup (fun r => pCore r G) : Subgroup G) : Subgroup G) =
        Nat.card (pCore p G) * Nat.card (T.sup (fun r => pCore r G) : Subgroup G) := by
      rw [← Nat.card_prod]
      exact (Nat.card_congr e.toEquiv).symm
    rw [hcard_eq] at hqdvd
    rcases hq.dvd_mul.mp hqdvd with hq1 | hq2
    · obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hcore.2
      rw [hk] at hq1
      have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq1)
      subst this
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hT.2.2 q hq hq2)

/-- Baer's Theorem (Isaacs, Finite Group Theory, Theorem 2.12): in a finite group `G`,
if `⟨H, g H g⁻¹⟩` is nilpotent for every `g ∈ G`, then the normal closure of `H` in `G`
is nilpotent. -/
theorem baer_theorem {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hH : ∀ g : G, Group.IsNilpotent (H ⊔ Subgroup.map (MulAut.conj g).toMonoidHom H : Subgroup G)) :
    Group.IsNilpotent (Subgroup.normalClosure (H : Set G)) := by
  let S : Finset ℕ := (Nat.card G).primeFactors
  have hS : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  let F : Subgroup G := S.sup (fun p => pCore p G)
  have hF := sup_pCore_normal_nilpotent_card (G := G) S hS
  have : F.Normal := hF.1
  have : Group.IsNilpotent F := hF.2.1
  have hHF : H ≤ F := by
    intro x hx
    have hord_dvd : orderOf x ∣ Nat.card G := orderOf_dvd_natCard x
    have hord_in_S : ∀ p : ℕ, p.Prime → p ∣ orderOf x → p ∈ S := by
      intro p hp hpd
      exact Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpd hord_dvd, Nat.ne_of_gt Nat.card_pos⟩
    apply mem_sup_pCore_of_prime_parts S hord_in_S
    intro p hpS y hy hpg
    have hp : p.Prime := hS p hpS
    have : Fact p.Prime := ⟨hp⟩
    have hyH : y ∈ H := Subgroup.zpowers_le.mpr hx hy
    have hPy : Subgroup.zpowers y ≤ H := Subgroup.zpowers_le.mpr hyH
    have hpair_y : ∀ g : G, IsPGroup p (Subgroup.zpowers y ⊔ conjSub g (Subgroup.zpowers y) : Subgroup G) := by
      intro g
      let K : Subgroup G := H ⊔ conjSub g H
      have : Group.IsNilpotent K := hH g
      obtain P : Sylow p K := Classical.arbitrary _
      have hPnorm : (P : Subgroup K).Normal := inferInstance
      have _ := Sylow.unique_of_normal P hPnorm
      have hleK1 : Subgroup.zpowers y ≤ K := le_trans hPy le_sup_left
      have hleK2 : conjSub g (Subgroup.zpowers y) ≤ K :=
        le_trans (conjSub_mono g hPy) le_sup_right
      have h1 : (Subgroup.zpowers y).subgroupOf K ≤ (P : Subgroup K) := by
        obtain ⟨Q, hQ⟩ := (hpg.comap_subtype (K := K)).exists_le_sylow
        have hQP : Q = P := Subsingleton.elim Q P
        rwa [← hQP]
      have h2 : (conjSub g (Subgroup.zpowers y)).subgroupOf K ≤ (P : Subgroup K) := by
        obtain ⟨Q, hQ⟩ := ((isPGroup_conjSub hpg g).comap_subtype (K := K)).exists_le_sylow
        have hQP : Q = P := Subsingleton.elim Q P
        rwa [← hQP]
      have hsup_le : Subgroup.zpowers y ⊔ conjSub g (Subgroup.zpowers y) ≤
          Subgroup.map K.subtype (P : Subgroup K) := by
        refine sup_le ?_ ?_
        · intro z hz
          exact ⟨⟨z, hleK1 hz⟩, h1 hz, rfl⟩
        · intro z hz
          exact ⟨⟨z, hleK2 hz⟩, h2 hz, rfl⟩
      exact (P.isPGroup'.map K.subtype).to_le hsup_le
    exact baer_pgroup (Subgroup.zpowers y) hpg hpair_y (Subgroup.mem_zpowers y)
  have hnc_le_F : Subgroup.normalClosure (H : Set G) ≤ F :=
    Subgroup.normalClosure_le_normal hHF
  let N : Subgroup F := (Subgroup.normalClosure (H : Set G)).subgroupOf F
  let e : Subgroup.normalClosure (H : Set G) ≃* N := {
    toFun := fun x => ⟨⟨x.1, hnc_le_F x.2⟩, x.2⟩
    invFun := fun y => ⟨y.1.1, y.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
  }
  exact (Group.isNilpotent_congr e).mpr inferInstance

/-- A finite nilpotent group generated by a single conjugacy class is abelian. -/
private lemma comm_of_nilpotent_of_normalClosure_singleton_aux :
    ∀ n : ℕ, ∀ (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G],
      Nat.card G ≤ n → ∀ x : G, Subgroup.normalClosure ({x} : Set G) = ⊤ →
      ∀ a b : G, a * b = b * a := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ _ hcard x hgen
    by_cases hsub : Subsingleton G
    · intro a b; exact Subsingleton.elim _ _
    · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
      have hZ_ne : Subgroup.center G ≠ ⊥ := Group.IsNilpotent.center_ne_bot G
      let Q := G ⧸ Subgroup.center G
      let π : G →* Q := QuotientGroup.mk' (Subgroup.center G)
      have hQcard : Nat.card Q < n := by
        have hmul := Subgroup.card_mul_index (Subgroup.center G)
        have hZgt1 : 1 < Nat.card (Subgroup.center G) :=
          (Subgroup.one_lt_card_iff_ne_bot _).mpr hZ_ne
        have hQeq : Nat.card Q = (Subgroup.center G).index := by
          rw [Subgroup.index_eq_card]
        have hQpos : 0 < Nat.card Q := Nat.card_pos
        have hlt : Nat.card Q < Nat.card G := by
          rw [hQeq]
          calc (Subgroup.center G).index
              = 1 * (Subgroup.center G).index := (one_mul _).symm
            _ < Nat.card (Subgroup.center G) * (Subgroup.center G).index :=
                Nat.mul_lt_mul_of_pos_right hZgt1 (hQeq ▸ hQpos)
            _ = Nat.card G := hmul
        exact lt_of_lt_of_le hlt hcard
      have hQgen : Subgroup.normalClosure ({π x} : Set Q) = ⊤ := by
        rw [eq_top_iff]
        intro q _
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) q
        have hg : g ∈ Subgroup.closure (Group.conjugatesOfSet ({x} : Set G)) := by
          change g ∈ Subgroup.normalClosure ({x} : Set G)
          rw [hgen]; trivial
        suffices ∀ w, w ∈ Subgroup.closure (Group.conjugatesOfSet ({x} : Set G)) →
            π w ∈ Subgroup.normalClosure ({π x} : Set Q) by
          exact this g hg
        intro w hw
        induction hw using Subgroup.closure_induction with
        | mem y hy =>
          rw [Group.mem_conjugatesOfSet_iff] at hy
          obtain ⟨a, ha, hconj⟩ := hy
          rw [Set.mem_singleton_iff] at ha
          rw [ha] at hconj
          rw [isConj_iff] at hconj
          obtain ⟨c, rfl⟩ := hconj
          rw [map_mul, map_mul, map_inv]
          exact Subgroup.Normal.conj_mem (inferInstance : (Subgroup.normalClosure ({π x} : Set Q)).Normal)
            (π x) (Subgroup.subset_normalClosure (Set.mem_singleton (π x))) (π c)
        | one => rw [map_one]; exact Subgroup.one_mem _
        | mul a b _ _ ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
        | inv a _ ha => rw [map_inv]; exact Subgroup.inv_mem _ ha
      have hQcomm : ∀ u v : Q, u * v = v * u :=
        ih (Nat.card Q) hQcard Q le_rfl (π x) hQgen
      have hQcyc : ∀ q : Q, q ∈ Subgroup.zpowers (π x) := by
        intro q
        have hq : q ∈ Subgroup.closure (Group.conjugatesOfSet ({π x} : Set Q)) := by
          change q ∈ Subgroup.normalClosure ({π x} : Set Q)
          rw [hQgen]; trivial
        induction hq using Subgroup.closure_induction with
        | mem y hy =>
          rw [Group.mem_conjugatesOfSet_iff] at hy
          obtain ⟨a, ha, hconj⟩ := hy
          rw [Set.mem_singleton_iff] at ha
          rw [ha] at hconj
          rw [isConj_iff] at hconj
          obtain ⟨c, rfl⟩ := hconj
          have : c * π x * c⁻¹ = π x := by
            rw [hQcomm c (π x), mul_assoc, mul_inv_cancel, mul_one]
          rw [this]
          exact Subgroup.mem_zpowers (π x)
        | one => exact Subgroup.one_mem _
        | mul a b _ _ ha hb => exact Subgroup.mul_mem _ ha hb
        | inv a _ ha => exact Subgroup.inv_mem _ ha
      have hdecomp : ∀ g : G, ∃ (k : ℤ) (z : G), z ∈ Subgroup.center G ∧ g = x ^ k * z := by
        intro g
        obtain ⟨k, hk⟩ := hQcyc (π g)
        dsimp only at hk
        have hmem : (x ^ k)⁻¹ * g ∈ Subgroup.center G := by
          rw [← QuotientGroup.eq_one_iff]
          change π ((x ^ k)⁻¹ * g) = 1
          rw [map_mul, map_inv, map_zpow, hk, inv_mul_cancel]
        exact ⟨k, (x ^ k)⁻¹ * g, hmem, by group⟩
      intro a b
      obtain ⟨ka, za, hza, rfl⟩ := hdecomp a
      obtain ⟨kb, zb, hzb, rfl⟩ := hdecomp b
      rw [Subgroup.mem_center_iff] at hza hzb
      calc (x ^ ka * za) * (x ^ kb * zb)
          = x ^ ka * (za * x ^ kb) * zb := by group
        _ = x ^ ka * (x ^ kb * za) * zb := by rw [← hza (x ^ kb)]
        _ = (x ^ ka * x ^ kb) * (za * zb) := by group
        _ = (x ^ kb * x ^ ka) * (zb * za) := by
            rw [← zpow_add, add_comm, zpow_add, ← hza zb]
        _ = x ^ kb * (x ^ ka * zb) * za := by group
        _ = x ^ kb * (zb * x ^ ka) * za := by rw [hzb (x ^ ka)]
        _ = (x ^ kb * zb) * (x ^ ka * za) := by group

/-- A 2-generator subgroup `⟨x, u⟩` whose commutator `[x, u]` commutes with both `x` and `u`
is nilpotent (of class at most 2). -/
private lemma isNilpotent_of_commutator_central {G : Type*} [Group G] (x u : G)
    (hx : x * (x * u * x⁻¹ * u⁻¹) = (x * u * x⁻¹ * u⁻¹) * x)
    (hu : u * (x * u * x⁻¹ * u⁻¹) = (x * u * x⁻¹ * u⁻¹) * u) :
    Group.IsNilpotent (Subgroup.zpowers x ⊔ Subgroup.zpowers u : Subgroup G) := by
  let K : Subgroup G := Subgroup.zpowers x ⊔ Subgroup.zpowers u
  let c : G := x * u * x⁻¹ * u⁻¹
  have hxK : x ∈ K := Subgroup.mem_sup_left (Subgroup.mem_zpowers x)
  have huK : u ∈ K := Subgroup.mem_sup_right (Subgroup.mem_zpowers u)
  have hcK : c ∈ K := K.mul_mem (K.mul_mem (K.mul_mem hxK huK) (K.inv_mem hxK)) (K.inv_mem huK)
  have hc_comm : ∀ g ∈ K, g * c = c * g := by
    intro g hg
    refine mem_sup_induction (fun y => y * c = c * y) hg
      (fun a ha => by obtain ⟨k, rfl⟩ := ha; exact Commute.zpow_left hx k)
      (fun b hb => by obtain ⟨k, rfl⟩ := hb; exact Commute.zpow_left hu k)
      (by simp)
      (fun a b ha hb => by
        calc a * b * c = a * (b * c) := mul_assoc _ _ _
          _ = a * (c * b) := by rw [hb]
          _ = (a * c) * b := (mul_assoc _ _ _).symm
          _ = (c * a) * b := by rw [ha]
          _ = c * (a * b) := mul_assoc _ _ _)
      (fun a ha => (Commute.inv_left (show Commute a c from ha)))
  have hcZ : (⟨c, hcK⟩ : K) ∈ Subgroup.center K := by
    rw [Subgroup.mem_center_iff]
    intro ⟨g, hg⟩
    exact Subtype.ext (hc_comm g hg)
  let Q := K ⧸ Subgroup.center K
  let π : K →* Q := QuotientGroup.mk' (Subgroup.center K)
  have hπxu : π ⟨x, hxK⟩ * π ⟨u, huK⟩ = π ⟨u, huK⟩ * π ⟨x, hxK⟩ := by
    have hc1 : π ⟨c, hcK⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr hcZ
    have hmul : π ⟨x, hxK⟩ * π ⟨u, huK⟩ * (π ⟨x, hxK⟩)⁻¹ * (π ⟨u, huK⟩)⁻¹ = 1 := by
      rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
      exact hc1
    calc π ⟨x, hxK⟩ * π ⟨u, huK⟩
        = (π ⟨x, hxK⟩ * π ⟨u, huK⟩ * (π ⟨x, hxK⟩)⁻¹ * (π ⟨u, huK⟩)⁻¹) *
            (π ⟨u, huK⟩ * π ⟨x, hxK⟩) := by group
      _ = 1 * (π ⟨u, huK⟩ * π ⟨x, hxK⟩) := by rw [hmul]
      _ = π ⟨u, huK⟩ * π ⟨x, hxK⟩ := one_mul _
  have hQcomm : ∀ a b : Q, a * b = b * a := by
    have hgenQ : ∀ q : Q, q ∈ Subgroup.zpowers (π ⟨x, hxK⟩) ⊔ Subgroup.zpowers (π ⟨u, huK⟩) := by
      intro q
      obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center K) q
      suffices ∀ y (hy : y ∈ K), π ⟨y, hy⟩ ∈ Subgroup.zpowers (π ⟨x, hxK⟩) ⊔ Subgroup.zpowers (π ⟨u, huK⟩) by
        exact this g hg
      intro y hy
      have hK_eq : K = Subgroup.closure ((Subgroup.zpowers x : Set G) ∪ (Subgroup.zpowers u : Set G)) := by
        apply le_antisymm
        · exact sup_le (fun a ha => Subgroup.subset_closure (Or.inl ha))
            (fun b hb => Subgroup.subset_closure (Or.inr hb))
        · rw [Subgroup.closure_le]
          rintro z (hz | hz)
          · exact Subgroup.mem_sup_left hz
          · exact Subgroup.mem_sup_right hz
      have hy' : y ∈ Subgroup.closure ((Subgroup.zpowers x : Set G) ∪ (Subgroup.zpowers u : Set G)) :=
        hK_eq ▸ hy
      induction hy' using Subgroup.closure_induction with
      | mem z hz =>
        rcases hz with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · refine Subgroup.mem_sup_left ⟨k, ?_⟩
          have : (⟨x ^ k, Subgroup.mem_sup_left ⟨k, rfl⟩⟩ : K) = (⟨x, hxK⟩ : K) ^ k :=
            Subtype.ext rfl
          rw [this, map_zpow]
        · refine Subgroup.mem_sup_right ⟨k, ?_⟩
          have : (⟨u ^ k, Subgroup.mem_sup_right ⟨k, rfl⟩⟩ : K) = (⟨u, huK⟩ : K) ^ k :=
            Subtype.ext rfl
          rw [this, map_zpow]
      | one => exact Subgroup.one_mem _
      | mul a b ha hb iha ihb =>
        have ha' : a ∈ K := hK_eq.symm ▸ ha
        have hb' : b ∈ K := hK_eq.symm ▸ hb
        have hmulK : π ⟨a * b, K.mul_mem ha' hb'⟩ = π ⟨a, ha'⟩ * π ⟨b, hb'⟩ := rfl
        rw [hmulK]
        exact Subgroup.mul_mem _ (iha ha') (ihb hb')
      | inv a ha iha =>
        have ha' : a ∈ K := hK_eq.symm ▸ ha
        have hinvK : π ⟨a⁻¹, K.inv_mem ha'⟩ = (π ⟨a, ha'⟩)⁻¹ := rfl
        rw [hinvK]
        exact Subgroup.inv_mem _ (iha ha')
    have hcomm_x : ∀ q : Q, π ⟨x, hxK⟩ * q = q * π ⟨x, hxK⟩ := by
      intro q
      refine mem_sup_induction (fun y => π ⟨x, hxK⟩ * y = y * π ⟨x, hxK⟩) (hgenQ q)
        (fun a ha => by obtain ⟨k, rfl⟩ := ha; exact Commute.zpow_right rfl k)
        (fun b hb => by obtain ⟨k, rfl⟩ := hb; exact Commute.zpow_right hπxu k)
        (by simp)
        (fun a b ha hb => by
          calc π ⟨x, hxK⟩ * (a * b) = (π ⟨x, hxK⟩ * a) * b := (mul_assoc _ _ _).symm
            _ = (a * π ⟨x, hxK⟩) * b := by rw [ha]
            _ = a * (π ⟨x, hxK⟩ * b) := mul_assoc _ _ _
            _ = a * (b * π ⟨x, hxK⟩) := by rw [hb]
            _ = (a * b) * π ⟨x, hxK⟩ := (mul_assoc _ _ _).symm)
        (fun a ha => (Commute.inv_right (show Commute (π ⟨x, hxK⟩) a from ha)))
    have hcomm_u : ∀ q : Q, π ⟨u, huK⟩ * q = q * π ⟨u, huK⟩ := by
      intro q
      refine mem_sup_induction (fun y => π ⟨u, huK⟩ * y = y * π ⟨u, huK⟩) (hgenQ q)
        (fun a ha => by obtain ⟨k, rfl⟩ := ha; exact Commute.zpow_right hπxu.symm k)
        (fun b hb => by obtain ⟨k, rfl⟩ := hb; exact Commute.zpow_right rfl k)
        (by simp)
        (fun a b ha hb => by
          calc π ⟨u, huK⟩ * (a * b) = (π ⟨u, huK⟩ * a) * b := (mul_assoc _ _ _).symm
            _ = (a * π ⟨u, huK⟩) * b := by rw [ha]
            _ = a * (π ⟨u, huK⟩ * b) := mul_assoc _ _ _
            _ = a * (b * π ⟨u, huK⟩) := by rw [hb]
            _ = (a * b) * π ⟨u, huK⟩ := (mul_assoc _ _ _).symm)
        (fun a ha => (Commute.inv_right (show Commute (π ⟨u, huK⟩) a from ha)))
    intro a b
    refine mem_sup_induction (fun y => y * b = b * y) (hgenQ a)
      (fun s hs => by obtain ⟨k, rfl⟩ := hs; exact Commute.zpow_left (hcomm_x b) k)
      (fun t ht => by obtain ⟨k, rfl⟩ := ht; exact Commute.zpow_left (hcomm_u b) k)
      (by simp)
      (fun s t hs ht => by
        calc s * t * b = s * (t * b) := mul_assoc _ _ _
          _ = s * (b * t) := by rw [ht]
          _ = (s * b) * t := (mul_assoc _ _ _).symm
          _ = (b * s) * t := by rw [hs]
          _ = b * (s * t) := mul_assoc _ _ _)
      (fun s hs => (Commute.inv_left (show Commute s b from hs)))
  let : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hQcomm }
  exact Group.of_quotient_center_nilpotent inferInstance

private lemma phi_conj_eq {Y : Type*} (R : Rack Y) (x y : Y) :
    R.phi x * R.phi y * (R.phi x)⁻¹ = R.phi (R.act x y) := by
  ext z
  simp only [Equiv.Perm.mul_apply]
  have hinv : R.act x ((R.phi x)⁻¹ z) = z := by
    change R.phi x ((R.phi x)⁻¹ z) = z
    exact (R.phi x).apply_symm_apply z
  change R.act x (R.act y ((R.phi x)⁻¹ z)) = R.act (R.act x y) z
  rw [R.self_distrib, hinv]

private lemma inn_conj_phi {Y : Type*} (R : Rack Y) {g : Equiv.Perm Y} (hg : g ∈ R.Inn) (y : Y) :
    g * R.phi y * g⁻¹ = R.phi (g y) := by
  induction hg using Subgroup.closure_induction generalizing y with
  | mem p hp =>
    obtain ⟨x, rfl⟩ := hp
    exact phi_conj_eq R x y
  | one => simp
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    have hmul : (g₁ * g₂) * R.phi y * (g₁ * g₂)⁻¹ = g₁ * (g₂ * R.phi y * g₂⁻¹) * g₁⁻¹ := by group
    rw [hmul, ih₂ y, ih₁ (g₂ y)]
    rfl
  | inv g₁ _ ih₁ =>
    have h1 := ih₁ (g₁⁻¹ y)
    have h2 : g₁ (g₁⁻¹ y) = y := g₁.apply_symm_apply y
    rw [h2] at h1
    calc g₁⁻¹ * R.phi y * (g₁⁻¹)⁻¹
        = g₁⁻¹ * (g₁ * R.phi (g₁⁻¹ y) * g₁⁻¹) * g₁ := by rw [h1, inv_inv]
      _ = R.phi (g₁⁻¹ y) := by group

/-- Proof of Lemma 4.1: existence of a non-2-Engel triple `(a, b, c = a ▷ b)` in every
finite indecomposable quandle with `|Y| > 1` (not assumed faithful). -/
theorem proof_lem_4_1_non_2_engel {Y : Type*} [Fintype Y] (R : Rack Y)
    (hq : R.IsQuandle) (hind : R.IsIndecomposable) (hcard : 1 < Fintype.card Y) :
    (∀ a b : Y,
      R.act b (R.act a b) = R.act a b ↔
        R.act (R.act a b) (R.act a (R.act a b)) = R.act a (R.act a b)) ∧
    ∃ a b : Y, R.act a b ≠ b ∧ R.act b (R.act a b) ≠ R.act a b := by
  have hequiv : ∀ a b : Y,
      R.act b (R.act a b) = R.act a b ↔
        R.act (R.act a b) (R.act a (R.act a b)) = R.act a (R.act a b) := by
    intro a b
    have hinj := (R.left_bijective a).1
    constructor
    · intro h
      have := congrArg (R.act a) h
      rwa [R.self_distrib] at this
    · intro h
      apply hinj
      rwa [R.self_distrib]
  refine ⟨hequiv, ?_⟩
  by_contra hno
  push Not at hno
  have hall : ∀ a b : Y, R.act b (R.act a b) = R.act a b := by
    intro a b
    by_cases hcb : R.act a b = b
    · rw [hcb, hq b]
    · exact hno a b hcb
  obtain ⟨y0⟩ := hind.1
  let G := R.Inn
  have : Finite G := inferInstance
  let x0 : G := ⟨R.phi y0, Subgroup.subset_closure ⟨y0, rfl⟩⟩
  have hphi_mem : ∀ y : Y, R.phi y ∈ R.Inn := fun y => Subgroup.subset_closure ⟨y, rfl⟩
  have hgen : Subgroup.normalClosure ({x0} : Set G) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨g, hg⟩ _
    suffices ∀ (p : Equiv.Perm Y) (hp : p ∈ R.Inn), (⟨p, hp⟩ : G) ∈ Subgroup.normalClosure ({x0} : Set G) by
      exact this g hg
    intro p hp
    induction hp using Subgroup.closure_induction with
    | mem q hq' =>
      obtain ⟨y, rfl⟩ := hq'
      obtain ⟨k, hk, hky⟩ := hind.2 y0 y
      have hconj : (⟨k, hk⟩ : G) * x0 * (⟨k, hk⟩ : G)⁻¹ = ⟨R.phi y, hphi_mem y⟩ := by
        apply Subtype.ext
        change k * R.phi y0 * k⁻¹ = R.phi y
        rw [inn_conj_phi R hk y0, hky]
      rw [← hconj]
      exact Subgroup.Normal.conj_mem (inferInstance : (Subgroup.normalClosure ({x0} : Set G)).Normal)
        x0 (Subgroup.subset_normalClosure (Set.mem_singleton x0)) ⟨k, hk⟩
    | one => exact Subgroup.one_mem _
    | mul a b ha hb iha ihb => exact Subgroup.mul_mem _ iha ihb
    | inv a ha iha => exact Subgroup.inv_mem _ iha
  let H : Subgroup G := Subgroup.zpowers x0
  have hpair : ∀ g : G, Group.IsNilpotent (H ⊔ Subgroup.map (MulAut.conj g).toMonoidHom H : Subgroup G) := by
    intro g
    let y : Y := g.1 y0
    let u : G := g * x0 * g⁻¹
    have hu_val : u.1 = R.phi y := by
      change g.1 * R.phi y0 * g.1⁻¹ = R.phi (g.1 y0)
      exact inn_conj_phi R g.2 y0
    have hconjH : Subgroup.map (MulAut.conj g).toMonoidHom H = Subgroup.zpowers u := by
      ext z
      simp only [Subgroup.mem_map, H, Subgroup.mem_zpowers_iff]
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, by simp [u, conj_zpow]⟩
      · rintro ⟨k, rfl⟩
        exact ⟨x0 ^ k, ⟨k, rfl⟩, by simp [u, conj_zpow]⟩
    rw [hconjH]
    have hu_comm_xux : u * (x0 * u * x0⁻¹) = (x0 * u * x0⁻¹) * u := by
      have h1 : u * (x0 * u * x0⁻¹) * u⁻¹ = x0 * u * x0⁻¹ := by
        apply Subtype.ext
        change u.1 * (x0.1 * u.1 * x0.1⁻¹) * u.1⁻¹ = x0.1 * u.1 * x0.1⁻¹
        rw [hu_val]
        change R.phi y * (R.phi y0 * R.phi y * (R.phi y0)⁻¹) * (R.phi y)⁻¹ =
          R.phi y0 * R.phi y * (R.phi y0)⁻¹
        rw [phi_conj_eq R y0 y, phi_conj_eq R y (R.act y0 y), hall y0 y]
      calc u * (x0 * u * x0⁻¹) = (u * (x0 * u * x0⁻¹) * u⁻¹) * u := by group
        _ = (x0 * u * x0⁻¹) * u := by rw [h1]
    have hx_comm_uxu : x0 * (u * x0 * u⁻¹) = (u * x0 * u⁻¹) * x0 := by
      have h1 : x0 * (u * x0 * u⁻¹) * x0⁻¹ = u * x0 * u⁻¹ := by
        apply Subtype.ext
        change x0.1 * (u.1 * x0.1 * u.1⁻¹) * x0.1⁻¹ = u.1 * x0.1 * u.1⁻¹
        rw [hu_val]
        change R.phi y0 * (R.phi y * R.phi y0 * (R.phi y)⁻¹) * (R.phi y0)⁻¹ =
          R.phi y * R.phi y0 * (R.phi y)⁻¹
        rw [phi_conj_eq R y y0, phi_conj_eq R y0 (R.act y y0), hall y y0]
      calc x0 * (u * x0 * u⁻¹) = (x0 * (u * x0 * u⁻¹) * x0⁻¹) * x0 := by group
        _ = (u * x0 * u⁻¹) * x0 := by rw [h1]
    have hcu : u * (x0 * u * x0⁻¹ * u⁻¹) = (x0 * u * x0⁻¹ * u⁻¹) * u := by
      calc u * (x0 * u * x0⁻¹ * u⁻¹)
          = (u * (x0 * u * x0⁻¹)) * u⁻¹ := by group
        _ = ((x0 * u * x0⁻¹) * u) * u⁻¹ := by rw [hu_comm_xux]
        _ = (x0 * u * x0⁻¹ * u⁻¹) * u := by group
    have hcx : x0 * (x0 * u * x0⁻¹ * u⁻¹) = (x0 * u * x0⁻¹ * u⁻¹) * x0 := by
      have hinv_comm : x0 * (u * x0 * u⁻¹ * x0⁻¹) = (u * x0 * u⁻¹ * x0⁻¹) * x0 := by
        calc x0 * (u * x0 * u⁻¹ * x0⁻¹)
            = (x0 * (u * x0 * u⁻¹)) * x0⁻¹ := by group
          _ = ((u * x0 * u⁻¹) * x0) * x0⁻¹ := by rw [hx_comm_uxu]
          _ = (u * x0 * u⁻¹ * x0⁻¹) * x0 := by group
      have hinv_eq : (x0 * u * x0⁻¹ * u⁻¹)⁻¹ = u * x0 * u⁻¹ * x0⁻¹ := by group
      have hc' : Commute x0 (u * x0 * u⁻¹ * x0⁻¹) := hinv_comm
      have hc'' := hc'.inv_right
      rwa [← hinv_eq, inv_inv] at hc''
    exact isNilpotent_of_commutator_central x0 u hcx hcu
  have hnc_nil := baer_theorem H hpair
  have hnc_top : Subgroup.normalClosure (H : Set G) = ⊤ := by
    rw [eq_top_iff, ← hgen]
    exact Subgroup.normalClosure_mono (Set.singleton_subset_iff.mpr (Subgroup.mem_zpowers x0))
  have : Group.IsNilpotent G := by
    rw [← Group.isNilpotent_top, ← hnc_top]
    exact hnc_nil
  have hGcomm : ∀ a b : G, a * b = b * a :=
    comm_of_nilpotent_of_normalClosure_singleton_aux (Nat.card G) G le_rfl x0 hgen
  have hphi_eq : ∀ y : Y, R.phi y = R.phi y0 := by
    intro y
    obtain ⟨g, hg, hgy⟩ := hind.2 y0 y
    have h1 : (⟨g, hg⟩ : G) * x0 * (⟨g, hg⟩ : G)⁻¹ = x0 := by
      rw [hGcomm ⟨g, hg⟩ x0, mul_assoc, mul_inv_cancel, mul_one]
    have h2 := congrArg Subtype.val h1
    change g * R.phi y0 * g⁻¹ = R.phi y0 at h2
    rw [inn_conj_phi R hg y0, hgy] at h2
    exact h2
  have hphi_one : ∀ y : Y, R.phi y = 1 := by
    intro y
    ext z
    rw [hphi_eq y, ← hphi_eq z]
    change R.act z z = z
    exact hq z
  have hInn_one : ∀ g ∈ R.Inn, g = 1 := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem p hp =>
      obtain ⟨y, rfl⟩ := hp
      exact hphi_one y
    | one => rfl
    | mul a b _ _ ha hb => rw [ha, hb, mul_one]
    | inv a _ ha => rw [ha, inv_one]
  obtain ⟨y1, hy1⟩ := Fintype.exists_ne_of_one_lt_card hcard y0
  obtain ⟨g, hg, hgy⟩ := hind.2 y0 y1
  rw [hInn_one g hg] at hgy
  exact hy1 hgy.symm

end Nichols072
