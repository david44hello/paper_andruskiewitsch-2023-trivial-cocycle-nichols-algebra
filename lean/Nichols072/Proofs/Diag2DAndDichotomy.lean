/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Nichols072.Defs.PartitionsAndWords
public import Nichols072.Proofs.BaerSuzuki
public import Nichols072.Proofs.FunctorialityAndSkew
public import Nichols072.Proofs.QuandleRecursion

@[expose] public section

open scoped TensorProduct

namespace Nichols072

universe u

section GKDimHelpers

/-! ### Part A: Gelfand–Kirillov dimension helpers -/

lemma gkDim_mono {d₁ d₂ : ℕ → ℕ} (h : ∀ n, d₁ n ≤ d₂ n)
    (hpos : ∀ᶠ N : ℕ in Filter.atTop, (0 : ℝ) < ∑ n ∈ Finset.range (N + 1), (d₁ n : ℝ)) :
    gkDim d₁ ≤ gkDim d₂ := by
  unfold gkDim
  refine Filter.limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hpos, Filter.eventually_ge_atTop 2] with N h1 hN
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hle : ∑ n ∈ Finset.range (N + 1), (d₁ n : ℝ) ≤
      ∑ n ∈ Finset.range (N + 1), (d₂ n : ℝ) :=
    Finset.sum_le_sum fun n _ => by exact_mod_cast h n
  have hlog : Real.log (∑ n ∈ Finset.range (N + 1), (d₁ n : ℝ)) ≤
      Real.log (∑ n ∈ Finset.range (N + 1), (d₂ n : ℝ)) :=
    Real.log_le_log h1 hle
  exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right hlog hlogN.le)

lemma choose_ge_pow_div_fact (m D : ℕ) :
    ((m - D : ℕ) : ℝ) ^ D / (D.factorial : ℝ) ≤ (m.choose D : ℝ) := by
  have h1 : (m - D) ^ D ≤ m.descFactorial D := by
    induction D with
    | zero => simp
    | succ d ih =>
      rw [Nat.descFactorial_succ, pow_succ]
      have hle : (m - (d + 1)) ^ d ≤ (m - d) ^ d := Nat.pow_le_pow_left (by omega) d
      calc (m - (d + 1)) ^ d * (m - (d + 1))
          ≤ (m - d) ^ d * (m - d) := Nat.mul_le_mul hle (by omega)
        _ ≤ m.descFactorial d * (m - d) := Nat.mul_le_mul_right _ ih
        _ = (m - d) * m.descFactorial d := Nat.mul_comm _ _
  have h2 : (m - D) ^ D ≤ D.factorial * m.choose D := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact h1
  have hpos : (0 : ℝ) < (D.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos D
  rw [div_le_iff₀ hpos]
  calc ((m - D : ℕ) : ℝ) ^ D
      = (((m - D) ^ D : ℕ) : ℝ) := by norm_cast
    _ ≤ ((D.factorial * m.choose D : ℕ) : ℝ) := by exact_mod_cast h2
    _ = (m.choose D : ℝ) * (D.factorial : ℝ) := by push_cast; ring

lemma choose_le_sum_distinctPartitions (D N : ℕ) :
    (N / D).choose D ≤ ∑ n ∈ Finset.range (N + 1), distinctPartitions n := by
  let S := (Finset.Icc 1 (N / D)).powersetCard D
  let T := (Finset.range (N + 1)).sigma (fun n => Nat.Partition.distincts n)
  have hcardS : S.card = (N / D).choose D := by
    simp [S, Finset.card_powersetCard, Nat.card_Icc]
  have hcardT : T.card = ∑ n ∈ Finset.range (N + 1), distinctPartitions n := by
    simp [T, Finset.card_sigma, distinctPartitions]
  rw [← hcardS, ← hcardT]
  have hmap : ∀ s ∈ S, ∃ p : Σ n : ℕ, Nat.Partition n, p ∈ T ∧ p.2.parts = s.val := by
    intro s hs
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
    have hpos : ∀ {i}, i ∈ s.val → 0 < i := fun {i} hi =>
      (Finset.mem_Icc.mp (hsub hi)).1
    let p : Nat.Partition (∑ x ∈ s, x) := ⟨s.val, hpos, by rw [Finset.sum_eq_multiset_sum]; simp⟩
    have hsum_le : ∑ x ∈ s, x ≤ N := by
      calc ∑ x ∈ s, x
          ≤ ∑ _x ∈ s, (N / D) := Finset.sum_le_sum fun x hx => (Finset.mem_Icc.mp (hsub hx)).2
        _ = s.card * (N / D) := by simp
        _ = D * (N / D) := by rw [hcard]
        _ ≤ N := Nat.mul_div_le N D
    refine ⟨⟨∑ x ∈ s, x, p⟩, ?_, rfl⟩
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hsum_le), ?_⟩
    simp [Nat.Partition.distincts, p, s.nodup]
  choose g hgT hgp using hmap
  classical
  let dummy : Σ n : ℕ, Nat.Partition n := ⟨0, ⟨0, fun hi => absurd hi (Multiset.notMem_zero _), rfl⟩⟩
  refine Finset.card_le_card_of_injOn (fun s => if h : s ∈ S then g s h else dummy) ?_ ?_
  · intro s hs
    have hs' : s ∈ S := hs
    simp only [hs', ↓reduceDIte]
    exact hgT s hs'
  · intro s₁ hs₁ s₂ hs₂ heq
    have hs₁' : s₁ ∈ S := hs₁
    have hs₂' : s₂ ∈ S := hs₂
    simp only [hs₁', hs₂', ↓reduceDIte] at heq
    have hp1 := hgp s₁ hs₁'
    have hp2 := hgp s₂ hs₂'
    have hparts : (g s₁ hs₁').2.parts = (g s₂ hs₂').2.parts := by rw [heq]
    rw [hp1, hp2] at hparts
    exact Finset.val_injective hparts

lemma gkDim_eq_top_of_distinctPartitions_le {d : ℕ → ℕ}
    (h : ∀ n : ℕ, distinctPartitions n ≤ d n) :
    gkDim d = ⊤ := by
  have hge : ∀ B : ℝ, (B : EReal) ≤ gkDim d := by
    intro B
    let D : ℕ := max 1 (Nat.ceil (max B 0) + 2)
    have hD1 : 1 ≤ D := le_max_left _ _
    have hDB : B + 1 < (D : ℝ) := by
      have h1 : B ≤ max B 0 := le_max_left _ _
      have h2 : max B 0 ≤ (Nat.ceil (max B 0) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (max B 0) + 2 : ℕ) ≤ D := le_max_right _ _
      have h3' : (Nat.ceil (max B 0) : ℝ) + 2 ≤ (D : ℝ) := by exact_mod_cast h3
      linarith
    have hev : ∀ᶠ N : ℕ in Filter.atTop,
        (B : EReal) ≤
          ((Real.log (∑ n ∈ Finset.range (N + 1), (d n : ℝ)) / Real.log (N : ℝ)) : EReal) := by
      have hC_lim : Filter.Tendsto
          (fun N : ℕ => ((D : ℝ) * Real.log (4 * (D : ℝ)) + Real.log (D.factorial : ℝ)) /
            Real.log (N : ℝ))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      have hC_lt : ∀ᶠ N : ℕ in Filter.atTop,
          ((D : ℝ) * Real.log (4 * (D : ℝ)) + Real.log (D.factorial : ℝ)) /
            Real.log (N : ℝ) < 1 :=
        hC_lim.eventually (gt_mem_nhds zero_lt_one)
      filter_upwards [hC_lt, Filter.eventually_ge_atTop (max 2 (4 * D * (D + 1)))] with N hC hN
      have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
      have hN4 : 4 * D * (D + 1) ≤ N := le_trans (le_max_right _ _) hN
      have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hfact_pos : (0 : ℝ) < (D.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos D
      have hbase_le : (N : ℝ) / (4 * (D : ℝ)) ≤ ((N / D - D : ℕ) : ℝ) := by
        have hq : 4 * (D + 1) ≤ N / D := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        have hrem : N < D * (N / D + 1) := by
          nlinarith [Nat.div_add_mod N D, Nat.mod_lt N (by omega : 0 < D)]
        have hsub : D * (N / D - D) + D * D = D * (N / D) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have hnat : N ≤ 4 * D * (N / D - D) := by nlinarith
        rw [div_le_iff₀ (by positivity)]
        have : (N : ℝ) ≤ (4 * D * (N / D - D) : ℕ) := by exact_mod_cast hnat
        push_cast at this
        linarith
      have hpow_pos : (0 : ℝ) < ((N : ℝ) / (4 * (D : ℝ))) ^ D / (D.factorial : ℝ) := by
        positivity
      have hsum_ge : ((N : ℝ) / (4 * (D : ℝ))) ^ D / (D.factorial : ℝ) ≤
          ∑ n ∈ Finset.range (N + 1), (d n : ℝ) := by
        have h1 : ((N : ℝ) / (4 * (D : ℝ))) ^ D / (D.factorial : ℝ) ≤
            ((N / D - D : ℕ) : ℝ) ^ D / (D.factorial : ℝ) := by
          gcongr
        have h2 := choose_ge_pow_div_fact (N / D) D
        have h3 : ((N / D).choose D : ℝ) ≤
            ∑ n ∈ Finset.range (N + 1), (distinctPartitions n : ℝ) := by
          have hnat := choose_le_sum_distinctPartitions D N
          have : (((N / D).choose D : ℕ) : ℝ) ≤
              ((∑ n ∈ Finset.range (N + 1), distinctPartitions n : ℕ) : ℝ) := by
            exact_mod_cast hnat
          simpa using this
        have h4 : ∑ n ∈ Finset.range (N + 1), (distinctPartitions n : ℝ) ≤
            ∑ n ∈ Finset.range (N + 1), (d n : ℝ) :=
          Finset.sum_le_sum fun n _ => by exact_mod_cast h n
        linarith
      have hlog_ge :
          (D : ℝ) * Real.log (N : ℝ) -
            ((D : ℝ) * Real.log (4 * (D : ℝ)) + Real.log (D.factorial : ℝ)) ≤
          Real.log (∑ n ∈ Finset.range (N + 1), (d n : ℝ)) := by
        have hlg := Real.log_le_log hpow_pos hsum_ge
        rw [Real.log_div (by positivity) hfact_pos.ne', Real.log_pow,
          Real.log_div hNpos.ne' (by positivity)] at hlg
        linarith
      have hdiv : (D : ℝ) - ((D : ℝ) * Real.log (4 * (D : ℝ)) + Real.log (D.factorial : ℝ)) /
            Real.log (N : ℝ) ≤
          Real.log (∑ n ∈ Finset.range (N + 1), (d n : ℝ)) / Real.log (N : ℝ) := by
        have := div_le_div_of_nonneg_right hlog_ge hlogN.le
        rw [sub_div, mul_div_cancel_right₀ _ hlogN.ne'] at this
        exact this
      have hB_le : B ≤ Real.log (∑ n ∈ Finset.range (N + 1), (d n : ℝ)) / Real.log (N : ℝ) := by
        linarith
      exact EReal.coe_le_coe_iff.mpr hB_le
    unfold gkDim
    exact Filter.le_limsup_of_le (by isBoundedDefault) (by
      intro b hb
      rcases (hev.and hb).exists with ⟨N, h1, h2⟩
      exact h1.trans h2)
  by_contra hne
  have hlt : gkDim d < ⊤ := lt_top_iff_ne_top.mpr hne
  rcases EReal.exists_between_coe_real hlt with ⟨r, hr, _⟩
  exact not_le_of_gt hr (hge r)

lemma sum_choose_hockey (d : ℕ) (hd : 1 ≤ d) :
    ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), (n + d - 1).choose (d - 1) = (N + d).choose d
  | 0 => by
    cases d with
    | zero => omega
    | succ d' => simp
  | N + 1 => by
    rw [Finset.sum_range_succ, sum_choose_hockey d hd N]
    cases d with
    | zero => omega
    | succ d' =>
      have h1 : N + 1 + (d' + 1) - 1 = N + d' + 1 := by omega
      have h2 : N + 1 + (d' + 1) = (N + d' + 1) + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ]
      simp only [Nat.add_sub_cancel]
      rw [show N + (d' + 1) = N + d' + 1 by omega, Nat.add_comm]

lemma gkDim_choose (d : ℕ) (hd : 1 ≤ d) :
    gkDim (fun n => (n + d - 1).choose (d - 1)) = (d : EReal) := by
  have htend : Filter.Tendsto
      (fun N : ℕ =>
        Real.log (∑ n ∈ Finset.range (N + 1), (((n + d - 1).choose (d - 1) : ℕ) : ℝ)) /
          Real.log (N : ℝ))
      Filter.atTop (nhds (d : ℝ)) := by
    have hlow : Filter.Tendsto
        (fun N : ℕ => (d : ℝ) - Real.log (d.factorial : ℝ) / Real.log (N : ℝ))
        Filter.atTop (nhds (d : ℝ)) := by
      have h0 : Filter.Tendsto (fun N : ℕ => Real.log (d.factorial : ℝ) / Real.log (N : ℝ))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub h0
    have hhi : Filter.Tendsto
        (fun N : ℕ => (d : ℝ) * (Real.log ((N + d : ℕ) : ℝ) / Real.log (N : ℝ)))
        Filter.atTop (nhds (d : ℝ)) := by
      have hratio : Filter.Tendsto
          (fun N : ℕ => Real.log ((N + d : ℕ) : ℝ) / Real.log (N : ℝ))
          Filter.atTop (nhds 1) := by
        have hrewrite : ∀ᶠ N : ℕ in Filter.atTop,
            Real.log ((N + d : ℕ) : ℝ) / Real.log (N : ℝ) =
              1 + Real.log (1 + (d : ℝ) / (N : ℝ)) / Real.log (N : ℝ) := by
          filter_upwards [Filter.eventually_ge_atTop 2] with N hN
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
          have hlogN : Real.log (N : ℝ) ≠ 0 :=
            (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
          have hmul : ((N + d : ℕ) : ℝ) = (N : ℝ) * (1 + (d : ℝ) / (N : ℝ)) := by
            push_cast; field_simp
          rw [hmul, Real.log_mul hNpos.ne' (by positivity), add_div, div_self hlogN]
        rw [Filter.tendsto_congr' hrewrite]
        have h1 : Filter.Tendsto (fun N : ℕ => Real.log (1 + (d : ℝ) / (N : ℝ)))
            Filter.atTop (nhds (Real.log 1)) := by
          have hdiv : Filter.Tendsto (fun N : ℕ => (1 : ℝ) + (d : ℝ) / (N : ℝ))
              Filter.atTop (nhds (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
          rw [add_zero] at hdiv
          exact (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
        rw [Real.log_one] at h1
        have h2 : Filter.Tendsto
            (fun N : ℕ => Real.log (1 + (d : ℝ) / (N : ℝ)) / Real.log (N : ℝ))
            Filter.atTop (nhds 0) := by
          have hinv : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ))⁻¹) Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp
              (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
          simpa [div_eq_mul_inv] using h1.mul hinv
        simpa using tendsto_const_nhds.add h2
      simpa using tendsto_const_nhds.mul hratio
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      have hsum : ∑ n ∈ Finset.range (N + 1), (((n + d - 1).choose (d - 1) : ℕ) : ℝ) =
          (((N + d).choose d : ℕ) : ℝ) := by
        exact_mod_cast sum_choose_hockey d hd N
      rw [hsum]
      have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hfact_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
      have hge := choose_ge_pow_div_fact (N + d) d
      rw [Nat.add_sub_cancel] at hge
      have hlg := Real.log_le_log (by positivity) hge
      rw [Real.log_div (by positivity) hfact_pos.ne', Real.log_pow] at hlg
      have hdiv := div_le_div_of_nonneg_right hlg hlogN.le
      rw [sub_div, mul_div_cancel_right₀ _ hlogN.ne'] at hdiv
      exact hdiv
    · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      have hsum : ∑ n ∈ Finset.range (N + 1), (((n + d - 1).choose (d - 1) : ℕ) : ℝ) =
          (((N + d).choose d : ℕ) : ℝ) := by
        exact_mod_cast sum_choose_hockey d hd N
      rw [hsum]
      have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hch_pos : (0 : ℝ) < ((N + d).choose d : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : d ≤ N + d)
      have hch_le : ((N + d).choose d : ℝ) ≤ ((N + d : ℕ) : ℝ) ^ d := by
        have hnat : (N + d).choose d ≤ (N + d) ^ d := by
          calc (N + d).choose d
              ≤ (N + d).descFactorial d := by
                rw [Nat.descFactorial_eq_factorial_mul_choose]
                exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos d)
            _ ≤ (N + d) ^ d := Nat.descFactorial_le_pow (N + d) d
        exact_mod_cast hnat
      have hlg := Real.log_le_log hch_pos hch_le
      rw [Real.log_pow] at hlg
      have hdiv := div_le_div_of_nonneg_right hlg hlogN.le
      simpa [mul_div_assoc] using hdiv
  unfold gkDim
  exact (EReal.tendsto_coe.mpr htend).limsup_eq

end GKDimHelpers

section Diag2D

/-! ### Part B: Theorem 3.1 (2D diagonal lower bound `dim 𝔅^n ≥ q(n)` and `GKdim = ∞`) -/

noncomputable def diagV0 (k : Type u) [Field k] : Fin 2 →₀ k := Finsupp.single 0 (1 : k)
noncomputable def diagV1 (k : Type u) [Field k] : Fin 2 →₀ k := Finsupp.single 1 (1 : k)

noncomputable def diagSigma (k : Type u) [Field k] (ζ μ : k) (a : Fin 2) :
    (Fin 2 →₀ k) →ₗ[k] (Fin 2 →₀ k) :=
  Finsupp.lsum k fun b =>
    LinearMap.toSpanSingleton k (Fin 2 →₀ k)
      ((if b = 0 then (1 : k) else if a = 0 then ζ else μ) • Finsupp.single b (1 : k))

noncomputable def diagSigmaTensor (k : Type u) [Field k] (ζ μ : k) (a : Fin 2) :
    (n : ℕ) → TensorPow k (Fin 2 →₀ k) n →ₗ[k] TensorPow k (Fin 2 →₀ k) n
  | 0 => LinearMap.id
  | n + 1 => TensorProduct.map (diagSigmaTensor k ζ μ a n) (diagSigma k ζ μ a)

noncomputable def diagSkewDeriv (k : Type u) [Field k] (ζ μ : k) (a : Fin 2) :
    (n : ℕ) → TensorPow k (Fin 2 →₀ k) (n + 1) →ₗ[k] TensorPow k (Fin 2 →₀ k) n
  | 0 => TensorProduct.lift (((LinearMap.mul k k).flip.comp (Finsupp.lapply a)).flip)
  | n + 1 =>
    let f₁ : TensorPow k (Fin 2 →₀ k) (n + 2) →ₗ[k] TensorPow k (Fin 2 →₀ k) (n + 1) :=
      TensorProduct.lift
        (((LinearMap.lsmul k (TensorPow k (Fin 2 →₀ k) (n + 1))).comp (Finsupp.lapply a)).flip)
    let f₂ : TensorPow k (Fin 2 →₀ k) (n + 2) →ₗ[k] TensorPow k (Fin 2 →₀ k) (n + 1) :=
      TensorProduct.map (diagSkewDeriv k ζ μ a n) (diagSigma k ζ μ a)
    f₁ + f₂

noncomputable def diagSkewDeriv0Iter (k : Type u) [Field k] (ζ μ : k) :
    (M n : ℕ) → TensorPow k (Fin 2 →₀ k) (n + M) →ₗ[k] TensorPow k (Fin 2 →₀ k) n
  | 0, _ => LinearMap.id
  | M + 1, n => (diagSkewDeriv0Iter k ζ μ M n).comp (diagSkewDeriv k ζ μ 0 (n + M))

lemma diagSigma_v0 {k : Type u} [Field k] (ζ μ : k) (a : Fin 2) :
    diagSigma k ζ μ a (diagV0 k) = diagV0 k := by
  simp [diagSigma, diagV0]

lemma diagSigma_v1_zero {k : Type u} [Field k] (ζ μ : k) :
    diagSigma k ζ μ 0 (diagV1 k) = ζ • diagV1 k := by
  simp [diagSigma, diagV1]

lemma diagSigma_v1_one {k : Type u} [Field k] (ζ μ : k) :
    diagSigma k ζ μ 1 (diagV1 k) = μ • diagV1 k := by
  simp [diagSigma, diagV1]

lemma diag2DBraidMap_single_tmul {k : Type u} [Field k] (ζ μ : k) (a : Fin 2)
    (w : Fin 2 →₀ k) :
    diag2DBraidMap k ζ μ (Finsupp.single a (1 : k) ⊗ₜ[k] w) =
      diagSigma k ζ μ a w ⊗ₜ[k] Finsupp.single a (1 : k) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w₁ w₂ h₁ h₂ =>
    rw [TensorProduct.tmul_add, map_add, h₁, h₂, map_add, TensorProduct.add_tmul]
  | single b r =>
    have h1 : Finsupp.single b r = r • Finsupp.single b (1 : k) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, TensorProduct.tmul_smul, map_smul, map_smul, ← TensorProduct.smul_tmul']
    congr 1
    fin_cases a <;> fin_cases b <;> simp [diag2DBraidMap, diagSigma, TensorProduct.smul_tmul']

lemma diagSkewDeriv_zero_tmul {k : Type u} [Field k] (ζ μ : k) (a : Fin 2)
    (r : k) (w : Fin 2 →₀ k) :
    diagSkewDeriv k ζ μ a 0 (r ⊗ₜ[k] w) = r * w a := by
  unfold diagSkewDeriv
  rw [TensorProduct.lift.tmul]
  simp [mul_comm]

lemma diagSkewDeriv_succ_tmul {k : Type u} [Field k] (ζ μ : k) (a : Fin 2) (n : ℕ)
    (u : TensorPow k (Fin 2 →₀ k) (n + 1)) (w : Fin 2 →₀ k) :
    diagSkewDeriv k ζ μ a (n + 1) (u ⊗ₜ[k] w) =
      w a • u + diagSkewDeriv k ζ μ a n u ⊗ₜ[k] diagSigma k ζ μ a w := by
  conv_lhs => unfold diagSkewDeriv
  simp only [LinearMap.add_apply]
  rw [TensorProduct.lift.tmul, TensorProduct.map_tmul]
  simp

lemma rightMove_diag2D_eq {k : Type u} [Field k] (ζ μ : k) :
    ∀ (n : ℕ) (z : TensorPow k (Fin 2 →₀ k) (n + 1)),
      rightMove (diag2DBraidMap k ζ μ) (n + 1) z =
        ∑ a : Fin 2, diagSkewDeriv k ζ μ a n z ⊗ₜ[k] Finsupp.single a (1 : k)
  | 0, z => by
    induction z using tensorPow_inductionOn with
    | add x y hx hy =>
      simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib] at hx hy ⊢
      rw [hx, hy]
    | tmul r w =>
      simp only [rightMove, LinearMap.id_apply]
      have hw : w = ∑ a : Fin 2, w a • Finsupp.single a (1 : k) := by
        ext x; simp
      conv_lhs => rw [hw]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [diagSkewDeriv_zero_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul,
        mul_comm]
  | n + 1, z => by
    induction z using tensorPow_inductionOn with
    | add x y hx hy =>
      simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib] at hx hy ⊢
      rw [hx, hy]
    | tmul u w =>
      have h1 : u ⊗ₜ[k] w = ∑ a : Fin 2, (w a • u) ⊗ₜ[k] Finsupp.single a (1 : k) := by
        have hw : w = ∑ a : Fin 2, w a • Finsupp.single a (1 : k) := by
          ext x; simp
        conv_lhs => rw [hw]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      simp only [rightMove, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply]
      rw [LinearMap.rTensor_tmul, rightMove_diag2D_eq ζ μ n u, TensorProduct.sum_tmul, map_sum]
      conv_lhs => rw [h1]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [diagSkewDeriv_succ_tmul, TensorProduct.add_tmul, lastBraid_tmul_tmul,
        diag2DBraidMap_single_tmul, TensorProduct.assoc_symm_tmul]

lemma quantumSym_diag2D_eq_zero_iff {k : Type u} [Field k] (ζ μ : k)
    (n : ℕ) (z : TensorPow k (Fin 2 →₀ k) (n + 1)) :
    quantumSym (diag2DBraidMap k ζ μ) (n + 1) z = 0 ↔
      ∀ a : Fin 2, quantumSym (diag2DBraidMap k ζ μ) n (diagSkewDeriv k ζ μ a n z) = 0 := by
  have hsym : quantumSym (diag2DBraidMap k ζ μ) (n + 1) z =
      ∑ a : Fin 2, quantumSym (diag2DBraidMap k ζ μ) n (diagSkewDeriv k ζ μ a n z) ⊗ₜ[k]
        Finsupp.single a (1 : k) := by
    conv_lhs => unfold quantumSym
    rw [LinearMap.comp_apply, rightMove_diag2D_eq, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact LinearMap.rTensor_tmul (Fin 2 →₀ k) (quantumSym (diag2DBraidMap k ζ μ) n)
      (Finsupp.single a (1 : k)) (diagSkewDeriv k ζ μ a n z)
  rw [hsym]
  constructor
  · intro hz a
    let proj : TensorPow k (Fin 2 →₀ k) (n + 1) →ₗ[k] TensorPow k (Fin 2 →₀ k) n :=
      (TensorProduct.rid k (TensorPow k (Fin 2 →₀ k) n)).toLinearMap.comp
        (LinearMap.lTensor (TensorPow k (Fin 2 →₀ k) n) (Finsupp.lapply a))
    have h0 : proj (∑ a' : Fin 2,
        quantumSym (diag2DBraidMap k ζ μ) n (diagSkewDeriv k ζ μ a' n z) ⊗ₜ[k]
          Finsupp.single a' (1 : k)) = 0 := by
      rw [hz, map_zero]
    rw [map_sum] at h0
    have hterm : ∀ a' : Fin 2,
        proj (quantumSym (diag2DBraidMap k ζ μ) n (diagSkewDeriv k ζ μ a' n z) ⊗ₜ[k]
          Finsupp.single a' (1 : k)) =
        if a' = a then quantumSym (diag2DBraidMap k ζ μ) n (diagSkewDeriv k ζ μ a' n z) else 0 := by
      intro a'
      simp only [proj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [LinearMap.lTensor_tmul, Finsupp.lapply_apply, TensorProduct.rid_tmul, Finsupp.single_apply]
      by_cases h : a' = a <;> simp [h]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  · intro ha
    simp [ha]

noncomputable def diagNicholsDeriv (k : Type u) [Field k] (ζ μ : k) (a : Fin 2) (n : ℕ) :
    NicholsDeg (diag2DBraidMap k ζ μ) (n + 1) →ₗ[k] NicholsDeg (diag2DBraidMap k ζ μ) n :=
  Submodule.mapQ
    (LinearMap.ker (quantumSym (diag2DBraidMap k ζ μ) (n + 1)))
    (LinearMap.ker (quantumSym (diag2DBraidMap k ζ μ) n))
    (diagSkewDeriv k ζ μ a n)
    (fun z hz => by
      simp only [Submodule.mem_comap, LinearMap.mem_ker] at hz ⊢
      exact (quantumSym_diag2D_eq_zero_iff ζ μ n z).mp hz a)

noncomputable def diagNicholsDeriv0Iter (k : Type u) [Field k] (ζ μ : k) :
    (M n : ℕ) →
      NicholsDeg (diag2DBraidMap k ζ μ) (n + M) →ₗ[k] NicholsDeg (diag2DBraidMap k ζ μ) n
  | 0, _ => LinearMap.id
  | M + 1, n => (diagNicholsDeriv0Iter k ζ μ M n).comp (diagNicholsDeriv k ζ μ 0 (n + M))

lemma diagNicholsDeriv_proj {k : Type u} [Field k] (ζ μ : k) (a : Fin 2) (n : ℕ)
    (z : TensorPow k (Fin 2 →₀ k) (n + 1)) :
    diagNicholsDeriv k ζ μ a n (nicholsProj (diag2DBraidMap k ζ μ) (n + 1) z) =
      nicholsProj (diag2DBraidMap k ζ μ) n (diagSkewDeriv k ζ μ a n z) := rfl

lemma diagNicholsDeriv0Iter_proj {k : Type u} [Field k] (ζ μ : k) :
    ∀ (M n : ℕ) (z : TensorPow k (Fin 2 →₀ k) (n + M)),
      diagNicholsDeriv0Iter k ζ μ M n (nicholsProj (diag2DBraidMap k ζ μ) (n + M) z) =
        nicholsProj (diag2DBraidMap k ζ μ) n (diagSkewDeriv0Iter k ζ μ M n z)
  | 0, _, _ => rfl
  | M + 1, n, z => by
    change diagNicholsDeriv0Iter k ζ μ M n
      (diagNicholsDeriv k ζ μ 0 (n + M) (nicholsProj (diag2DBraidMap k ζ μ) (n + M + 1) z)) = _
    rw [diagNicholsDeriv_proj, diagNicholsDeriv0Iter_proj ζ μ M n]
    rfl

lemma diagSkewDeriv_product_rule {k : Type u} [Field k] (ζ μ : k) (a : Fin 2) (m : ℕ) :
    ∀ (n : ℕ) (u : TensorPow k (Fin 2 →₀ k) (m + 1)) (v : TensorPow k (Fin 2 →₀ k) (n + 1)),
      diagSkewDeriv k ζ μ a (m + 1 + n)
          (tensorPowMul k (Fin 2 →₀ k) (m + 1) (n + 1) u v) =
        tensorPowMul k (Fin 2 →₀ k) (m + 1) n u (diagSkewDeriv k ζ μ a n v) +
        tensorPowCast (Nat.add_right_comm m n 1)
          (tensorPowMul k (Fin 2 →₀ k) m (n + 1) (diagSkewDeriv k ζ μ a m u)
            (diagSigmaTensor k ζ μ a (n + 1) v))
  | 0, u, v => by
    induction v using tensorPow_inductionOn with
    | add x₁ x₂ h₁ h₂ =>
      simp only [map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]; abel
    | tmul r w =>
      have hl : tensorPowMul k (Fin 2 →₀ k) (m + 1) 1 u (r ⊗ₜ[k] w) = (r • u) ⊗ₜ[k] w := rfl
      have hr1 : tensorPowMul k (Fin 2 →₀ k) (m + 1) 0 u (diagSkewDeriv k ζ μ a 0 (r ⊗ₜ[k] w)) =
          (r * w a) • u := by
        rw [diagSkewDeriv_zero_tmul, tensorPowMul_zero]
      have hr2 : diagSigmaTensor k ζ μ a 1 (r ⊗ₜ[k] w) = r ⊗ₜ[k] diagSigma k ζ μ a w := by
        conv_lhs => unfold diagSigmaTensor
        rw [TensorProduct.map_tmul]; rfl
      have hr3 : tensorPowMul k (Fin 2 →₀ k) m 1 (diagSkewDeriv k ζ μ a m u)
          (r ⊗ₜ[k] diagSigma k ζ μ a w) =
          (r • diagSkewDeriv k ζ μ a m u) ⊗ₜ[k] diagSigma k ζ μ a w := rfl
      rw [hl, hr1, hr2, hr3, diagSkewDeriv_succ_tmul, tensorPowCast_rfl, map_smul, smul_smul,
        mul_comm]
  | n + 1, u, v => by
    induction v using tensorPow_inductionOn with
    | add x₁ x₂ h₁ h₂ =>
      simp only [map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]; abel
    | tmul v' w =>
      have ih := diagSkewDeriv_product_rule ζ μ a m n u v'
      have hsig : diagSigmaTensor k ζ μ a (n + 2) (v' ⊗ₜ[k] w) =
          diagSigmaTensor k ζ μ a (n + 1) v' ⊗ₜ[k] diagSigma k ζ μ a w := by
        conv_lhs => unfold diagSigmaTensor
        rw [TensorProduct.map_tmul]
      have hsd_lhs :
          diagSkewDeriv k ζ μ a (m + 1 + (n + 1))
            (tensorPowMul k (Fin 2 →₀ k) (m + 1) (n + 1) u v' ⊗ₜ[k] w) =
            w a • tensorPowMul k (Fin 2 →₀ k) (m + 1) (n + 1) u v' +
            diagSkewDeriv k ζ μ a (m + 1 + n)
              (tensorPowMul k (Fin 2 →₀ k) (m + 1) (n + 1) u v') ⊗ₜ[k] diagSigma k ζ μ a w :=
        diagSkewDeriv_succ_tmul ζ μ a (m + 1 + n) _ w
      rw [tensorPowMul_succ_tmul, hsd_lhs, diagSkewDeriv_succ_tmul, map_add, map_smul,
        tensorPowMul_succ_tmul, hsig, tensorPowMul_succ_tmul,
        tensorPowCast_succ_tmul (k := k) (V := Fin 2 →₀ k) (Nat.add_right_comm m n 1), ih,
        TensorProduct.add_tmul]
      abel

noncomputable def v0Pow (k : Type u) [Field k] : (m : ℕ) → TensorPow k (Fin 2 →₀ k) m
  | 0 => (1 : k)
  | m + 1 => v0Pow k m ⊗ₜ[k] diagV0 k

noncomputable def commY (k : Type u) [Field k] (ζ : k) :
    (j : ℕ) → TensorPow k (Fin 2 →₀ k) (j + 1)
  | 0 => (1 : k) ⊗ₜ[k] diagV1 k
  | j + 1 =>
    tensorPowCast (k := k) (V := Fin 2 →₀ k) (Nat.add_comm 1 (j + 1))
      (tensorPowMul k (Fin 2 →₀ k) 1 (j + 1) ((1 : k) ⊗ₜ[k] diagV0 k) (commY k ζ j)) -
    ζ • (commY k ζ j ⊗ₜ[k] diagV0 k)

lemma tensorPowCast_mul_left {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    {m₁ m₂ n : ℕ} (hm : m₁ = m₂) (u : TensorPow k V m₁) (v : TensorPow k V n) :
    tensorPowCast (k := k) (V := V) (congrArg (· + n) hm) (tensorPowMul k V m₁ n u v) =
      tensorPowMul k V m₂ n (tensorPowCast (k := k) (V := V) hm u) v := by
  subst hm; rfl

lemma tensorPowMul_one_left_zero {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V] :
    ∀ (n : ℕ) (v : TensorPow k V n),
      tensorPowCast (k := k) (V := V) (zero_add n) (tensorPowMul k V 0 n (1 : k) v) = v
  | 0, v => by
    rw [tensorPowMul_zero, smul_eq_mul, mul_one, tensorPowCast_rfl]
  | n + 1, v => by
    induction v using tensorPow_inductionOn with
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [hx, hy]
    | tmul u w =>
      have hc : zero_add (n + 1) = congrArg Nat.succ (zero_add n) := rfl
      rw [tensorPowMul_succ_tmul, hc, tensorPowCast_succ_tmul (zero_add n),
        tensorPowMul_one_left_zero n u]

lemma tensorPowMul_scalar_left_zero {k : Type u} [Field k] {V : Type u} [AddCommGroup V]
    [Module k V] (r : k) (n : ℕ) (v : TensorPow k V n) :
    tensorPowCast (k := k) (V := V) (zero_add n) (tensorPowMul k V 0 n r v) = r • v := by
  have h1 : tensorPowMul k V 0 n r v = r • tensorPowMul k V 0 n (1 : k) v := by
    have hr : r = r • (1 : k) := by simp
    conv_lhs => rw [hr, map_smul, LinearMap.smul_apply]
  rw [h1, map_smul, tensorPowMul_one_left_zero]

lemma diagSigmaTensor_mul {k : Type u} [Field k] (ζ μ : k) (a : Fin 2) (m : ℕ) :
    ∀ (n : ℕ) (u : TensorPow k (Fin 2 →₀ k) m) (v : TensorPow k (Fin 2 →₀ k) n),
      diagSigmaTensor k ζ μ a (m + n) (tensorPowMul k (Fin 2 →₀ k) m n u v) =
        tensorPowMul k (Fin 2 →₀ k) m n (diagSigmaTensor k ζ μ a m u)
          (diagSigmaTensor k ζ μ a n v)
  | 0, u, r => by
    change diagSigmaTensor k ζ μ a m (r • u) = r • diagSigmaTensor k ζ μ a m u
    exact map_smul _ r u
  | n + 1, u, v => by
    induction v using tensorPow_inductionOn with
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [hx, hy]
    | tmul v' w =>
      have h1 : diagSigmaTensor k ζ μ a (m + (n + 1))
          (tensorPowMul k (Fin 2 →₀ k) m n u v' ⊗ₜ[k] w) =
          diagSigmaTensor k ζ μ a (m + n) (tensorPowMul k (Fin 2 →₀ k) m n u v') ⊗ₜ[k]
            diagSigma k ζ μ a w := by
        conv_lhs => unfold diagSigmaTensor
        rw [TensorProduct.map_tmul]
        rfl
      have h2 : diagSigmaTensor k ζ μ a (n + 1) (v' ⊗ₜ[k] w) =
          diagSigmaTensor k ζ μ a n v' ⊗ₜ[k] diagSigma k ζ μ a w := by
        conv_lhs => unfold diagSigmaTensor
        rw [TensorProduct.map_tmul]
      rw [tensorPowMul_succ_tmul, h1, h2, tensorPowMul_succ_tmul, diagSigmaTensor_mul ζ μ a m n u v']

lemma diagSigmaTensor_cast {k : Type u} [Field k] (ζ μ : k) (a : Fin 2)
    {m n : ℕ} (h : m = n) (u : TensorPow k (Fin 2 →₀ k) m) :
    diagSigmaTensor k ζ μ a n (tensorPowCast (k := k) (V := Fin 2 →₀ k) h u) =
      tensorPowCast (k := k) (V := Fin 2 →₀ k) h (diagSigmaTensor k ζ μ a m u) := by
  subst h; rfl

lemma diagSkewDeriv_cast {k : Type u} [Field k] (ζ μ : k) (a : Fin 2)
    {m n : ℕ} (h : m = n) (u : TensorPow k (Fin 2 →₀ k) (m + 1)) :
    diagSkewDeriv k ζ μ a n (tensorPowCast (k := k) (V := Fin 2 →₀ k) (congrArg Nat.succ h) u) =
      tensorPowCast (k := k) (V := Fin 2 →₀ k) h (diagSkewDeriv k ζ μ a m u) := by
  subst h; rfl

lemma diagSkewDeriv_cast_eq {k : Type u} [Field k] (ζ μ : k) (a : Fin 2)
    {m n : ℕ} (h : m + 1 = n + 1) (u : TensorPow k (Fin 2 →₀ k) (m + 1)) :
    diagSkewDeriv k ζ μ a n (tensorPowCast (k := k) (V := Fin 2 →₀ k) h u) =
      tensorPowCast (k := k) (V := Fin 2 →₀ k) (Nat.succ.inj h) (diagSkewDeriv k ζ μ a m u) := by
  have h' : m = n := Nat.succ.inj h; subst h'; rfl

lemma diagSkewDeriv0Iter_cast {k : Type u} [Field k] (ζ μ : k)
    {M₁ M₂ n₁ n₂ : ℕ} (hM : M₁ = M₂) (hn : n₁ = n₂)
    (v : TensorPow k (Fin 2 →₀ k) (n₁ + M₁)) :
    tensorPowCast (k := k) (V := Fin 2 →₀ k) hn (diagSkewDeriv0Iter k ζ μ M₁ n₁ v) =
      diagSkewDeriv0Iter k ζ μ M₂ n₂
        (tensorPowCast (k := k) (V := Fin 2 →₀ k) (by omega : n₁ + M₁ = n₂ + M₂) v) := by
  subst hM; subst hn; rfl

lemma diagSigmaTensor_commY {k : Type u} [Field k] (ζ μ : k) (a : Fin 2) :
    ∀ j : ℕ, diagSigmaTensor k ζ μ a (j + 1) (commY k ζ j) =
      (if a = 0 then ζ else μ) • commY k ζ j
  | 0 => by
    conv_lhs => unfold commY diagSigmaTensor
    rw [TensorProduct.map_tmul]
    fin_cases a
    · simp [diagSigmaTensor, diagSigma_v1_zero, TensorProduct.tmul_smul, commY]
    · simp [diagSigmaTensor, diagSigma_v1_one, TensorProduct.tmul_smul, commY]
  | j + 1 => by
    have ih := diagSigmaTensor_commY ζ μ a j
    conv_lhs => unfold commY
    rw [map_sub, map_smul, diagSigmaTensor_cast, diagSigmaTensor_mul]
    have h1 : diagSigmaTensor k ζ μ a 1 ((1 : k) ⊗ₜ[k] diagV0 k) = (1 : k) ⊗ₜ[k] diagV0 k := by
      conv_lhs => unfold diagSigmaTensor
      rw [TensorProduct.map_tmul, diagSigma_v0]; rfl
    have h2 : diagSigmaTensor k ζ μ a (j + 2) (commY k ζ j ⊗ₜ[k] diagV0 k) =
        diagSigmaTensor k ζ μ a (j + 1) (commY k ζ j) ⊗ₜ[k] diagV0 k := by
      conv_lhs => unfold diagSigmaTensor
      rw [TensorProduct.map_tmul, diagSigma_v0]
    rw [h1, ih, map_smul, map_smul, h2, ih, ← TensorProduct.smul_tmul', smul_comm, ← smul_sub]
    rfl

lemma diagSkewDeriv_zero_v0Pow {k : Type u} [Field k] (ζ μ : k) :
    ∀ m : ℕ, diagSkewDeriv k ζ μ 0 m (v0Pow k (m + 1)) = ((m + 1 : ℕ) : k) • v0Pow k m
  | 0 => by
    unfold v0Pow
    rw [diagSkewDeriv_zero_tmul]
    simp [diagV0]; rfl
  | m + 1 => by
    conv_lhs => unfold v0Pow
    rw [diagSkewDeriv_succ_tmul, diagSkewDeriv_zero_v0Pow ζ μ m, diagSigma_v0]
    have h0 : diagV0 k 0 = 1 := by simp [diagV0]
    rw [h0, one_smul, ← TensorProduct.smul_tmul']
    change v0Pow k (m + 1) + ((m + 1 : ℕ) : k) • v0Pow k (m + 1) =
      ((m + 1 + 1 : ℕ) : k) • v0Pow k (m + 1)
    push_cast
    module

lemma v0_mul_v0Pow {k : Type u} [Field k] :
    ∀ m : ℕ,
      tensorPowCast (k := k) (V := Fin 2 →₀ k) (Nat.add_comm 1 m)
        (tensorPowMul k (Fin 2 →₀ k) 1 m ((1 : k) ⊗ₜ[k] diagV0 k) (v0Pow k m)) =
      v0Pow k (m + 1)
  | 0 => by
    unfold v0Pow
    rw [tensorPowMul_zero, one_smul, tensorPowCast_rfl]; rfl
  | m + 1 => by
    have hc : Nat.add_comm 1 (m + 1) = congrArg Nat.succ (Nat.add_comm 1 m) := rfl
    conv_lhs => unfold v0Pow
    rw [tensorPowMul_succ_tmul, hc, tensorPowCast_succ_tmul (Nat.add_comm 1 m), v0_mul_v0Pow m]
    rfl

lemma diagSkewDeriv_commY {k : Type u} [Field k] (ζ μ : k) :
    ∀ j : ℕ,
      diagSkewDeriv k ζ μ 0 j (commY k ζ j) = 0 ∧
      diagSkewDeriv k ζ μ 1 j (commY k ζ j) = (1 - ζ) ^ j • v0Pow k j
  | 0 => by
    constructor
    · unfold commY
      rw [diagSkewDeriv_zero_tmul]; simp [diagV1]
    · unfold commY v0Pow
      rw [diagSkewDeriv_zero_tmul]; simp [diagV1]
  | j + 1 => by
    obtain ⟨ih0, ih1⟩ := diagSkewDeriv_commY ζ μ j
    constructor
    · conv_lhs => unfold commY
      rw [map_sub, map_smul, diagSkewDeriv_cast_eq ζ μ 0]
      have hpr : diagSkewDeriv k ζ μ 0 (Nat.add 1 j)
          (tensorPowMul k (Fin 2 →₀ k) 1 (j + 1) ((1 : k) ⊗ₜ[k] diagV0 k) (commY k ζ j)) =
          tensorPowCast (k := k) (V := Fin 2 →₀ k) (Nat.add_right_comm 0 j 1)
            (tensorPowMul k (Fin 2 →₀ k) 0 (j + 1) (1 : k) (ζ • commY k ζ j)) := by
        have h0 := diagSkewDeriv_product_rule ζ μ 0 0 j ((1 : k) ⊗ₜ[k] diagV0 k) (commY k ζ j)
        have h00 : diagSkewDeriv k ζ μ 0 0 ((1 : k) ⊗ₜ[k] diagV0 k) = (1 : k) := by
          rw [diagSkewDeriv_zero_tmul]; simp [diagV0]
        simp only [ih0, map_zero, zero_add, h00] at h0
        rw [diagSigmaTensor_commY, ite_eq_left_iff.mpr (fun h => absurd rfl h)] at h0
        exact h0
      rw [hpr, map_smul, map_smul, map_smul, tensorPowCast_trans, tensorPowMul_one_left_zero]
      rw [diagSkewDeriv_succ_tmul, ih0, TensorProduct.zero_tmul, add_zero]
      have hv0 : diagV0 k 0 = 1 := by simp [diagV0]
      rw [hv0, one_smul, sub_self]
    · conv_lhs => unfold commY
      rw [map_sub, map_smul, diagSkewDeriv_cast_eq ζ μ 1]
      have hpr : diagSkewDeriv k ζ μ 1 (Nat.add 1 j)
          (tensorPowMul k (Fin 2 →₀ k) 1 (j + 1) ((1 : k) ⊗ₜ[k] diagV0 k) (commY k ζ j)) =
          (1 - ζ) ^ j • tensorPowMul k (Fin 2 →₀ k) 1 j ((1 : k) ⊗ₜ[k] diagV0 k) (v0Pow k j) := by
        have h0 := diagSkewDeriv_product_rule ζ μ 1 0 j ((1 : k) ⊗ₜ[k] diagV0 k) (commY k ζ j)
        have h10 : diagSkewDeriv k ζ μ 1 0 ((1 : k) ⊗ₜ[k] diagV0 k) = 0 := by
          rw [diagSkewDeriv_zero_tmul]; simp [diagV0]
        rw [ih1, h10, map_zero, LinearMap.zero_apply, map_zero, add_zero, map_smul] at h0
        exact h0
      rw [hpr, map_smul, v0_mul_v0Pow]
      rw [diagSkewDeriv_succ_tmul, ih1, diagSigma_v0]
      have hv0 : diagV0 k 1 = 0 := by simp [diagV0]
      rw [hv0, zero_smul, zero_add, ← TensorProduct.smul_tmul', smul_smul]
      change (1 - ζ) ^ j • v0Pow k (j + 1) - (ζ * (1 - ζ) ^ j) • v0Pow k (j + 1) =
        (1 - ζ) ^ (j + 1) • v0Pow k (j + 1)
      rw [← sub_smul, pow_succ]
      congr 1
      ring

def listDeg : List ℕ → ℕ
  | [] => 0
  | j :: L => listDeg L + (j + 1)

noncomputable def prodY (k : Type u) [Field k] (ζ : k) :
    (L : List ℕ) → TensorPow k (Fin 2 →₀ k) (listDeg L)
  | [] => (1 : k)
  | j :: L => tensorPowMul k (Fin 2 →₀ k) (listDeg L) (j + 1) (prodY k ζ L) (commY k ζ j)

lemma diagSkewDeriv_zero_mul_right_zero {k : Type u} [Field k] (ζ μ : k)
    (m n : ℕ) (u : TensorPow k (Fin 2 →₀ k) (m + 1)) (v : TensorPow k (Fin 2 →₀ k) (n + 1))
    (hu : diagSkewDeriv k ζ μ 0 m u = 0) (hv : diagSkewDeriv k ζ μ 0 n v = 0) :
    diagSkewDeriv k ζ μ 0 (m + 1 + n) (tensorPowMul k (Fin 2 →₀ k) (m + 1) (n + 1) u v) = 0 := by
  rw [diagSkewDeriv_product_rule, hu, hv, map_zero, map_zero, LinearMap.zero_apply, map_zero,
    add_zero]

lemma diagSkewDeriv_zero_prodY {k : Type u} [Field k] (ζ μ : k) :
    ∀ (L : List ℕ) (m : ℕ) (hm : listDeg L = m + 1),
      diagSkewDeriv k ζ μ 0 m (tensorPowCast (k := k) (V := Fin 2 →₀ k) hm (prodY k ζ L)) = 0
  | [], m, hm => by simp [listDeg] at hm
  | j :: L, m, hm => by
    cases L with
    | nil =>
      have hm' : m = j := by simp [listDeg] at hm; omega
      subst m
      have hcast : tensorPowCast (k := k) (V := Fin 2 →₀ k) hm (prodY k ζ [j]) = commY k ζ j :=
        tensorPowMul_one_left_zero (j + 1) (commY k ζ j)
      rw [hcast]
      exact (diagSkewDeriv_commY ζ μ j).1
    | cons a t =>
      set d := listDeg t + a
      have hm' : m = d + 1 + j := by simp [listDeg] at hm; omega
      subst m
      have hu : diagSkewDeriv k ζ μ 0 d (prodY k ζ (a :: t)) = 0 := by
        have := diagSkewDeriv_zero_prodY ζ μ (a :: t) d rfl
        exact this
      have hcast :
          tensorPowCast (k := k) (V := Fin 2 →₀ k) hm (prodY k ζ (j :: a :: t)) =
            tensorPowMul k (Fin 2 →₀ k) (d + 1) (j + 1) (prodY k ζ (a :: t)) (commY k ζ j) := by
        exact tensorPowCast_rfl _
      rw [hcast]
      exact diagSkewDeriv_zero_mul_right_zero ζ μ d j _ _ hu (diagSkewDeriv_commY ζ μ j).1

lemma diagSkewDeriv0Iter_mul_commY {k : Type u} [Field k] (ζ μ : k) :
    ∀ (M d j : ℕ) (u : TensorPow k (Fin 2 →₀ k) (d + M)),
      diagSkewDeriv0Iter k ζ μ M (d + (j + 1))
        (tensorPowCast (k := k) (V := Fin 2 →₀ k) (by omega : d + M + (j + 1) = d + (j + 1) + M)
          (tensorPowMul k (Fin 2 →₀ k) (d + M) (j + 1) u (commY k ζ j))) =
        ζ ^ M • tensorPowMul k (Fin 2 →₀ k) d (j + 1) (diagSkewDeriv0Iter k ζ μ M d u) (commY k ζ j)
  | 0, d, j, u => by
    simp only [diagSkewDeriv0Iter, LinearMap.id_apply, pow_zero, one_smul]
    exact tensorPowCast_rfl _
  | M + 1, d, j, u => by
    have hstep :
        diagSkewDeriv k ζ μ 0 (d + (j + 1) + M)
          (tensorPowCast (k := k) (V := Fin 2 →₀ k)
            (by omega : d + (M + 1) + (j + 1) = d + (j + 1) + M + 1)
            (tensorPowMul k (Fin 2 →₀ k) (d + (M + 1)) (j + 1) u (commY k ζ j))) =
          ζ • tensorPowCast (k := k) (V := Fin 2 →₀ k)
            (by omega : d + M + (j + 1) = d + (j + 1) + M)
            (tensorPowMul k (Fin 2 →₀ k) (d + M) (j + 1) (diagSkewDeriv k ζ μ 0 (d + M) u)
              (commY k ζ j)) := by
      rw [diagSkewDeriv_cast_eq ζ μ 0]
      change tensorPowCast (k := k) (V := Fin 2 →₀ k) _
        (diagSkewDeriv k ζ μ 0 (d + M + 1 + j)
          (tensorPowMul k (Fin 2 →₀ k) (d + M + 1) (j + 1) u (commY k ζ j))) = _
      have hpr := diagSkewDeriv_product_rule ζ μ 0 (d + M) j u (commY k ζ j)
      rw [hpr, (diagSkewDeriv_commY ζ μ j).1, map_zero, zero_add,
        diagSigmaTensor_commY ζ μ 0 j, ite_eq_left_iff.mpr (fun h => absurd rfl h),
        map_smul, map_smul, map_smul, tensorPowCast_trans]
    change diagSkewDeriv0Iter k ζ μ M (d + (j + 1))
      (diagSkewDeriv k ζ μ 0 (d + (j + 1) + M) _) = _
    rw [hstep, map_smul, diagSkewDeriv0Iter_mul_commY ζ μ M d j (diagSkewDeriv k ζ μ 0 (d + M) u),
      smul_smul, ← pow_succ']
    rfl

lemma diagSkewDeriv0Iter_mul_commY_of_lt {k : Type u} [Field k] (ζ μ : k) :
    ∀ (a M j d : ℕ) (u : TensorPow k (Fin 2 →₀ k) a),
      a < M → ∀ (hm : a + (j + 1) = d + M),
      diagSkewDeriv0Iter k ζ μ M d
        (tensorPowCast (k := k) (V := Fin 2 →₀ k) hm
          (tensorPowMul k (Fin 2 →₀ k) a (j + 1) u (commY k ζ j))) = 0
  | 0, M, j, d, u, hlt, hm => by
    cases M with
    | zero => omega
    | succ M' =>
      have hcast :
          tensorPowCast (k := k) (V := Fin 2 →₀ k) hm
            (tensorPowMul k (Fin 2 →₀ k) 0 (j + 1) u (commY k ζ j)) =
          u • tensorPowCast (k := k) (V := Fin 2 →₀ k) (by omega : j + 1 = d + M' + 1)
            (commY k ζ j) := by
        rw [← map_smul, ← tensorPowMul_scalar_left_zero u (j + 1), tensorPowCast_trans]
      rw [hcast, map_smul]
      change u • diagSkewDeriv0Iter k ζ μ M' d (diagSkewDeriv k ζ μ 0 (d + M') _) = 0
      have hc : (by omega : j + 1 = d + M' + 1) = congrArg Nat.succ (by omega : j = d + M') := rfl
      rw [hc, diagSkewDeriv_cast ζ μ 0 (by omega : j = d + M'),
        (diagSkewDeriv_commY ζ μ j).1, map_zero, map_zero, smul_zero]
  | a + 1, M, j, d, u, hlt, hm => by
    cases M with
    | zero => omega
    | succ M' =>
      have hstep :
          diagSkewDeriv k ζ μ 0 (d + M')
            (tensorPowCast (k := k) (V := Fin 2 →₀ k) hm
              (tensorPowMul k (Fin 2 →₀ k) (a + 1) (j + 1) u (commY k ζ j))) =
            ζ • tensorPowCast (k := k) (V := Fin 2 →₀ k) (by omega : a + (j + 1) = d + M')
              (tensorPowMul k (Fin 2 →₀ k) a (j + 1) (diagSkewDeriv k ζ μ 0 a u) (commY k ζ j)) := by
        have hc : hm = congrArg Nat.succ (by omega : a + 1 + j = d + M') := rfl
        rw [hc, diagSkewDeriv_cast ζ μ 0 (by omega : a + 1 + j = d + M'),
          diagSkewDeriv_product_rule ζ μ 0 a j u (commY k ζ j),
          (diagSkewDeriv_commY ζ μ j).1, map_zero, zero_add,
          diagSigmaTensor_commY ζ μ 0 j, ite_eq_left_iff.mpr (fun h => absurd rfl h),
          map_smul, map_smul, map_smul, tensorPowCast_trans]
      change diagSkewDeriv0Iter k ζ μ M' d (diagSkewDeriv k ζ μ 0 (d + M') _) = 0
      rw [hstep, map_smul, diagSkewDeriv0Iter_mul_commY_of_lt ζ μ a M' j d _ (by omega) (by omega),
        smul_zero]

lemma diagSkewDeriv0Iter_mul_v0Pow {k : Type u} [Field k] (ζ μ : k) :
    ∀ (M d j : ℕ) (u : TensorPow k (Fin 2 →₀ k) d),
      (∀ d' (hd' : d = d' + 1),
        diagSkewDeriv k ζ μ 0 d' (tensorPowCast (k := k) (V := Fin 2 →₀ k) hd' u) = 0) →
      (j < M → ∀ (hm : d + j = (d + j - M) + M),
        diagSkewDeriv0Iter k ζ μ M (d + j - M)
          (tensorPowCast (k := k) (V := Fin 2 →₀ k) hm
            (tensorPowMul k (Fin 2 →₀ k) d j u (v0Pow k j))) = 0) ∧
      (∀ hj : j = M,
        diagSkewDeriv0Iter k ζ μ M d
          (tensorPowCast (k := k) (V := Fin 2 →₀ k) (by omega : d + j = d + M)
            (tensorPowMul k (Fin 2 →₀ k) d j u (v0Pow k j))) =
        (M.factorial : k) • u) := by
  intro M
  induction M with
  | zero =>
    intro d j u _
    refine ⟨fun h => by omega, fun hj => ?_⟩
    subst hj
    simp only [diagSkewDeriv0Iter, LinearMap.id_apply, Nat.factorial_zero, Nat.cast_one, one_smul]
    rw [tensorPowCast_rfl]
    unfold v0Pow
    rw [tensorPowMul_zero, one_smul]
  | succ M ih =>
    intro d j u hu
    refine ⟨fun hlt hm => ?_, fun hj => ?_⟩
    · cases j with
      | zero =>
        cases d with
        | zero => omega
        | succ d' =>
          have h1 : tensorPowCast (k := k) (V := Fin 2 →₀ k) hm
              (tensorPowMul k (Fin 2 →₀ k) (d' + 1) 0 u (v0Pow k 0)) =
              tensorPowCast (k := k) (V := Fin 2 →₀ k) hm u := by
            unfold v0Pow
            rw [tensorPowMul_zero, one_smul]
          rw [h1]
          change diagSkewDeriv0Iter k ζ μ M (d' + 1 + 0 - (M + 1))
            (diagSkewDeriv k ζ μ 0 (d' + 1 + 0 - (M + 1) + M) _) = 0
          have hc : hm = congrArg Nat.succ (by omega : d' = d' + 1 + 0 - (M + 1) + M) := rfl
          rw [hc, diagSkewDeriv_cast ζ μ 0 (by omega : d' = d' + 1 + 0 - (M + 1) + M)]
          have hu0 := hu d' rfl
          rw [tensorPowCast_rfl] at hu0
          rw [hu0, map_zero, map_zero]
      | succ j' =>
        have hstep :
            diagSkewDeriv k ζ μ 0 (d + (j' + 1) - (M + 1) + M)
              (tensorPowCast (k := k) (V := Fin 2 →₀ k) hm
                (tensorPowMul k (Fin 2 →₀ k) d (j' + 1) u (v0Pow k (j' + 1)))) =
              ((j' + 1 : ℕ) : k) •
                tensorPowCast (k := k) (V := Fin 2 →₀ k)
                  (by omega : d + j' = d + (j' + 1) - (M + 1) + M)
                  (tensorPowMul k (Fin 2 →₀ k) d j' u (v0Pow k j')) := by
          cases d with
          | zero =>
            have hcast :
                tensorPowCast (k := k) (V := Fin 2 →₀ k) hm
                  (tensorPowMul k (Fin 2 →₀ k) 0 (j' + 1) u (v0Pow k (j' + 1))) =
                u • tensorPowCast (k := k) (V := Fin 2 →₀ k)
                  (by omega : j' + 1 = 0 + (j' + 1) - (M + 1) + M + 1) (v0Pow k (j' + 1)) := by
              rw [← map_smul, ← tensorPowMul_scalar_left_zero u (j' + 1), tensorPowCast_trans]
            rw [hcast, map_smul]
            have hc : (by omega : j' + 1 = 0 + (j' + 1) - (M + 1) + M + 1) =
                congrArg Nat.succ (by omega : j' = 0 + (j' + 1) - (M + 1) + M) := rfl
            rw [hc, diagSkewDeriv_cast ζ μ 0 (by omega : j' = 0 + (j' + 1) - (M + 1) + M),
              diagSkewDeriv_zero_v0Pow, map_smul, smul_comm]
            congr 1
            rw [← map_smul, ← tensorPowMul_scalar_left_zero u j', tensorPowCast_trans]
          | succ d' =>
            have hc : hm = congrArg Nat.succ
                (by omega : d' + 1 + j' = d' + 1 + (j' + 1) - (M + 1) + M) := rfl
            rw [hc, diagSkewDeriv_cast ζ μ 0
                (by omega : d' + 1 + j' = d' + 1 + (j' + 1) - (M + 1) + M)]
            rw [diagSkewDeriv_product_rule ζ μ 0 d' j' u (v0Pow k (j' + 1))]
            have hu0 := hu d' rfl
            rw [tensorPowCast_rfl] at hu0
            rw [hu0, map_zero, LinearMap.zero_apply, map_zero, add_zero,
              diagSkewDeriv_zero_v0Pow, map_smul, map_smul]
        change diagSkewDeriv0Iter k ζ μ M (d + (j' + 1) - (M + 1))
          (diagSkewDeriv k ζ μ 0 (d + (j' + 1) - (M + 1) + M) _) = 0
        rw [hstep, map_smul]
        have hzero := (ih d j' u hu).1 (by omega) (by omega : d + j' = d + j' - M + M)
        have heq_idx : d + (j' + 1) - (M + 1) = d + j' - M := by omega
        have hcast0 :
            diagSkewDeriv0Iter k ζ μ M (d + (j' + 1) - (M + 1))
              (tensorPowCast (k := k) (V := Fin 2 →₀ k)
                (by omega : d + j' = d + (j' + 1) - (M + 1) + M)
                (tensorPowMul k (Fin 2 →₀ k) d j' u (v0Pow k j'))) = 0 := by
          apply tensorPowCast_injective heq_idx
          rw [map_zero, diagSkewDeriv0Iter_cast ζ μ rfl heq_idx, tensorPowCast_trans]
          exact hzero
        rw [hcast0, smul_zero]
    · subst hj
      have hstep :
          diagSkewDeriv k ζ μ 0 (d + M)
            (tensorPowCast (k := k) (V := Fin 2 →₀ k) (rfl : d + (M + 1) = d + (M + 1))
              (tensorPowMul k (Fin 2 →₀ k) d (M + 1) u (v0Pow k (M + 1)))) =
            ((M + 1 : ℕ) : k) • tensorPowMul k (Fin 2 →₀ k) d M u (v0Pow k M) := by
        rw [tensorPowCast_rfl]
        cases d with
        | zero =>
          apply tensorPowCast_injective (zero_add M)
          have hc : (zero_add (M + 1)) = congrArg Nat.succ (zero_add M) := rfl
          rw [← diagSkewDeriv_cast ζ μ 0 (zero_add M), ← hc,
            tensorPowMul_scalar_left_zero u (M + 1), map_smul,
            diagSkewDeriv_zero_v0Pow, map_smul, tensorPowMul_scalar_left_zero u M, smul_comm]
        | succ d' =>
          rw [diagSkewDeriv_product_rule ζ μ 0 d' M u (v0Pow k (M + 1))]
          have hu0 := hu d' rfl
          rw [tensorPowCast_rfl] at hu0
          rw [hu0, map_zero, LinearMap.zero_apply, map_zero, add_zero,
            diagSkewDeriv_zero_v0Pow, map_smul]
      change diagSkewDeriv0Iter k ζ μ M d (diagSkewDeriv k ζ μ 0 (d + M) _) = _
      rw [hstep, map_smul]
      have hih := (ih d M u hu).2 rfl
      rw [tensorPowCast_rfl] at hih
      rw [hih, smul_smul, Nat.factorial_succ, Nat.cast_mul]

lemma diagSkewDeriv0Iter_deriv1_prodY_lt {k : Type u} [Field k] (ζ μ : k) (M : ℕ) :
    ∀ (L : List ℕ) (d : ℕ) (hd : listDeg L = d + M + 1),
      (∀ a ∈ L, a < M) →
      diagSkewDeriv0Iter k ζ μ M d
        (diagSkewDeriv k ζ μ 1 (d + M)
          (tensorPowCast (k := k) (V := Fin 2 →₀ k) hd (prodY k ζ L))) = 0
  | [], d, hd, _ => by simp [listDeg] at hd
  | j :: L, d, hd, hall => by
    have hjM : j < M := hall j (by simp)
    have hLall : ∀ a ∈ L, a < M := fun a ha => hall a (by simp [ha])
    cases L with
    | nil =>
      simp [listDeg] at hd
      omega
    | cons a t =>
      set dL := listDeg t + a
      have hL : listDeg (a :: t) = dL + 1 := by simp [listDeg, dL]; omega
      have hhd_arith : dL + 1 + (j + 1) = d + M + 1 := by
        simp only [listDeg] at hd; omega
      have hpr := diagSkewDeriv_product_rule ζ μ 1 dL j (prodY k ζ (a :: t)) (commY k ζ j)
      change diagSkewDeriv0Iter k ζ μ M d
        (diagSkewDeriv k ζ μ 1 (d + M)
          (tensorPowCast (k := k) (V := Fin 2 →₀ k) hhd_arith
            (tensorPowMul k (Fin 2 →₀ k) (dL + 1) (j + 1) (prodY k ζ (a :: t)) (commY k ζ j)))) = 0
      rw [diagSkewDeriv_cast_eq ζ μ 1 hhd_arith]
      change diagSkewDeriv0Iter k ζ μ M d
        (tensorPowCast (k := k) (V := Fin 2 →₀ k) (Nat.succ.inj hhd_arith)
          (diagSkewDeriv k ζ μ 1 (dL + 1 + j)
            (tensorPowMul k (Fin 2 →₀ k) (dL + 1) (j + 1) (prodY k ζ (a :: t)) (commY k ζ j)))) = 0
      rw [hpr, (diagSkewDeriv_commY ζ μ j).2,
        diagSigmaTensor_commY ζ μ 1 j, ite_eq_right_iff.mpr (fun h => absurd h (by decide)),
        map_add, map_smul, map_smul, map_smul, map_smul, map_smul, tensorPowCast_trans,
        map_add, map_smul, map_smul]
      have hterm1 :
          diagSkewDeriv0Iter k ζ μ M d
            (tensorPowCast (k := k) (V := Fin 2 →₀ k) (by omega : dL + 1 + j = d + M)
              (tensorPowMul k (Fin 2 →₀ k) (dL + 1) j (prodY k ζ (a :: t)) (v0Pow k j))) = 0 := by
        have hu0 : ∀ d' (hd' : dL + 1 = d' + 1),
            diagSkewDeriv k ζ μ 0 d'
              (tensorPowCast (k := k) (V := Fin 2 →₀ k) hd' (prodY k ζ (a :: t))) = 0 := by
          intro d' hd'
          exact diagSkewDeriv_zero_prodY ζ μ (a :: t) d' hd'
        have hzero := (diagSkewDeriv0Iter_mul_v0Pow ζ μ M (dL + 1) j _ hu0).1 hjM (by omega)
        have heq_d : d = dL + 1 + j - M := by omega
        apply tensorPowCast_injective heq_d
        rw [map_zero, diagSkewDeriv0Iter_cast ζ μ rfl heq_d, tensorPowCast_trans]
        exact hzero
      have hterm2 :
          diagSkewDeriv0Iter k ζ μ M d
            (tensorPowCast (k := k) (V := Fin 2 →₀ k) (by omega : dL + (j + 1) = d + M)
              (tensorPowMul k (Fin 2 →₀ k) dL (j + 1)
                (diagSkewDeriv k ζ μ 1 dL (prodY k ζ (a :: t))) (commY k ζ j))) = 0 := by
        by_cases hMle : M ≤ dL
        · set d' := dL - M
          have hd' : dL = d' + M := by omega
          have heq_d : d = d' + (j + 1) := by omega
          apply tensorPowCast_injective heq_d
          rw [map_zero, diagSkewDeriv0Iter_cast ζ μ rfl heq_d, tensorPowCast_trans]
          have h1 : diagSkewDeriv k ζ μ 1 (d' + M)
              (tensorPowCast (k := k) (V := Fin 2 →₀ k) (by omega : listDeg (a :: t) = d' + M + 1)
                (prodY k ζ (a :: t))) =
              tensorPowCast (k := k) (V := Fin 2 →₀ k) hd'
                (diagSkewDeriv k ζ μ 1 dL (prodY k ζ (a :: t))) := by
            exact diagSkewDeriv_cast_eq ζ μ 1 (by omega : dL + 1 = d' + M + 1) (prodY k ζ (a :: t))
          have hcast2 :
              tensorPowCast (k := k) (V := Fin 2 →₀ k)
                (by omega : dL + (j + 1) = d' + (j + 1) + M)
                (tensorPowMul k (Fin 2 →₀ k) dL (j + 1)
                  (diagSkewDeriv k ζ μ 1 dL (prodY k ζ (a :: t))) (commY k ζ j)) =
              tensorPowCast (k := k) (V := Fin 2 →₀ k)
                (by omega : d' + M + (j + 1) = d' + (j + 1) + M)
                (tensorPowMul k (Fin 2 →₀ k) (d' + M) (j + 1)
                  (diagSkewDeriv k ζ μ 1 (d' + M)
                    (tensorPowCast (k := k) (V := Fin 2 →₀ k)
                      (by omega : listDeg (a :: t) = d' + M + 1) (prodY k ζ (a :: t))))
                  (commY k ζ j)) := by
            rw [h1, ← tensorPowCast_mul_left hd', tensorPowCast_trans]
          rw [hcast2, diagSkewDeriv0Iter_mul_commY ζ μ M d' j,
            diagSkewDeriv0Iter_deriv1_prodY_lt ζ μ M (a :: t) d' (by omega) hLall,
            map_zero, LinearMap.zero_apply, smul_zero]
        · exact diagSkewDeriv0Iter_mul_commY_of_lt ζ μ dL M j d _ (by omega) (by omega)
      rw [hterm1, hterm2, smul_zero, smul_zero, add_zero]

lemma diagSkewDeriv0Iter_deriv1_prodY_cons {k : Type u} [Field k] (ζ μ : k) (M : ℕ)
    (L : List ℕ) (hLall : ∀ a ∈ L, a < M) :
    diagSkewDeriv0Iter k ζ μ M (listDeg L)
      (diagSkewDeriv k ζ μ 1 (listDeg L + M) (prodY k ζ (M :: L))) =
      ((M.factorial : k) * (1 - ζ) ^ M) • prodY k ζ L := by
  cases L with
  | nil =>
    have h1 : prodY k ζ [M] =
        tensorPowCast (k := k) (V := Fin 2 →₀ k) (zero_add (M + 1)).symm (commY k ζ M) := by
      apply tensorPowCast_injective (zero_add (M + 1))
      rw [tensorPowCast_trans, tensorPowCast_rfl]
      exact tensorPowMul_one_left_zero (M + 1) (commY k ζ M)
    change diagSkewDeriv0Iter k ζ μ M 0
      (diagSkewDeriv k ζ μ 1 (0 + M) (prodY k ζ [M])) =
      ((M.factorial : k) * (1 - ζ) ^ M) • (1 : k)
    rw [h1]
    have hc : (zero_add (M + 1)).symm = congrArg Nat.succ (zero_add M).symm := rfl
    rw [hc, diagSkewDeriv_cast ζ μ 1 (zero_add M).symm, (diagSkewDeriv_commY ζ μ M).2,
      map_smul, map_smul]
    have hv := (diagSkewDeriv0Iter_mul_v0Pow ζ μ M 0 M (1 : k) (fun _ h => by omega)).2 rfl
    have hvcast : tensorPowCast (k := k) (V := Fin 2 →₀ k) (zero_add M).symm (v0Pow k M) =
        tensorPowMul k (Fin 2 →₀ k) 0 M (1 : k) (v0Pow k M) := by
      apply tensorPowCast_injective (zero_add M)
      rw [tensorPowCast_trans, tensorPowCast_rfl, tensorPowMul_one_left_zero]
    rw [hvcast, show tensorPowMul k (Fin 2 →₀ k) 0 M (1 : k) (v0Pow k M) =
        tensorPowCast (rfl : 0 + M = 0 + M) (tensorPowMul k (Fin 2 →₀ k) 0 M (1 : k) (v0Pow k M))
        from rfl, hv, smul_smul, mul_comm]
  | cons a t =>
    set dL := listDeg t + a
    have hL : listDeg (a :: t) = dL + 1 := rfl
    have hpr := diagSkewDeriv_product_rule ζ μ 1 dL M (prodY k ζ (a :: t)) (commY k ζ M)
    change diagSkewDeriv0Iter k ζ μ M (dL + 1)
      (diagSkewDeriv k ζ μ 1 (dL + 1 + M)
        (tensorPowMul k (Fin 2 →₀ k) (dL + 1) (M + 1) (prodY k ζ (a :: t)) (commY k ζ M))) = _
    rw [hpr, (diagSkewDeriv_commY ζ μ M).2, diagSigmaTensor_commY ζ μ 1 M,
      ite_eq_right_iff.mpr (fun h => absurd h (by decide)),
      map_add, map_smul, map_smul, map_smul, map_smul, map_smul]
    have hterm1 :
        diagSkewDeriv0Iter k ζ μ M (dL + 1)
          (tensorPowMul k (Fin 2 →₀ k) (dL + 1) M (prodY k ζ (a :: t)) (v0Pow k M)) =
          (M.factorial : k) • prodY k ζ (a :: t) := by
      have hu0 : ∀ d' (hd' : dL + 1 = d' + 1),
          diagSkewDeriv k ζ μ 0 d'
            (tensorPowCast (k := k) (V := Fin 2 →₀ k) hd' (prodY k ζ (a :: t))) = 0 := by
        intro d' hd'
        exact diagSkewDeriv_zero_prodY ζ μ (a :: t) d' hd'
      have hv := (diagSkewDeriv0Iter_mul_v0Pow ζ μ M (dL + 1) M (prodY k ζ (a :: t)) hu0).2 rfl
      rwa [tensorPowCast_rfl] at hv
    have hterm2 :
        diagSkewDeriv0Iter k ζ μ M (dL + 1)
          (tensorPowCast (k := k) (V := Fin 2 →₀ k) (Nat.add_right_comm dL M 1)
            (tensorPowMul k (Fin 2 →₀ k) dL (M + 1)
              (diagSkewDeriv k ζ μ 1 dL (prodY k ζ (a :: t))) (commY k ζ M))) = 0 := by
      by_cases hMle : M ≤ dL
      · set d' := dL - M
        have hd' : dL = d' + M := by omega
        have heq_d : dL + 1 = d' + (M + 1) := by omega
        apply tensorPowCast_injective heq_d
        rw [map_zero, diagSkewDeriv0Iter_cast ζ μ rfl heq_d, tensorPowCast_trans]
        have h1 : diagSkewDeriv k ζ μ 1 (d' + M)
            (tensorPowCast (k := k) (V := Fin 2 →₀ k) (by omega : listDeg (a :: t) = d' + M + 1)
              (prodY k ζ (a :: t))) =
            tensorPowCast (k := k) (V := Fin 2 →₀ k) hd'
              (diagSkewDeriv k ζ μ 1 dL (prodY k ζ (a :: t))) := by
          exact diagSkewDeriv_cast_eq ζ μ 1 (by omega : dL + 1 = d' + M + 1) (prodY k ζ (a :: t))
        have hcast2 :
            tensorPowCast (k := k) (V := Fin 2 →₀ k)
              (by omega : dL + (M + 1) = d' + (M + 1) + M)
              (tensorPowMul k (Fin 2 →₀ k) dL (M + 1)
                (diagSkewDeriv k ζ μ 1 dL (prodY k ζ (a :: t))) (commY k ζ M)) =
            tensorPowCast (k := k) (V := Fin 2 →₀ k)
              (by omega : d' + M + (M + 1) = d' + (M + 1) + M)
              (tensorPowMul k (Fin 2 →₀ k) (d' + M) (M + 1)
                (diagSkewDeriv k ζ μ 1 (d' + M)
                  (tensorPowCast (k := k) (V := Fin 2 →₀ k)
                    (by omega : listDeg (a :: t) = d' + M + 1) (prodY k ζ (a :: t))))
                (commY k ζ M)) := by
          rw [h1, ← tensorPowCast_mul_left hd', tensorPowCast_trans]
        rw [hcast2, diagSkewDeriv0Iter_mul_commY ζ μ M d' M,
          diagSkewDeriv0Iter_deriv1_prodY_lt ζ μ M (a :: t) d' (by omega) hLall,
          map_zero, LinearMap.zero_apply, smul_zero]
      · exact diagSkewDeriv0Iter_mul_commY_of_lt ζ μ dL M M (dL + 1) _ (by omega)
          (Nat.add_right_comm dL M 1)
    rw [hterm1, hterm2, smul_zero, add_zero]
    change (1 - ζ) ^ M • (M.factorial : k) • prodY k ζ (a :: t) =
      ((M.factorial : k) * (1 - ζ) ^ M) • prodY k ζ (a :: t)
    rw [smul_smul, mul_comm]

noncomputable def nicholsDegCast {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) {m n : ℕ} (h : m = n) :
    NicholsDeg c m →ₗ[k] NicholsDeg c n := by
  subst h; exact LinearMap.id

lemma nicholsDegCast_proj {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) {m n : ℕ} (h : m = n) (z : TensorPow k V m) :
    nicholsDegCast c h (nicholsProj c m z) =
      nicholsProj c n (tensorPowCast (k := k) (V := V) h z) := by
  subst h; rfl

lemma linearIndependent_prodY_strictlyDecreasing {k : Type u} [Field k] [CharZero k]
    (ζ μ : k) (hζ1 : ζ ≠ 1) :
    ∀ n : ℕ,
      LinearIndependent k
        (fun L : {L : List ℕ // L.Pairwise (· > ·) ∧ listDeg L = n} =>
          nicholsProj (diag2DBraidMap k ζ μ) n
            (tensorPowCast (k := k) (V := Fin 2 →₀ k) L.2.2 (prodY k ζ L.1))) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [linearIndependent_iff']
    intro S c hsum
    by_contra hne
    push Not at hne
    let S' := S.filter (fun L => c L ≠ 0)
    have hS'ne : S'.Nonempty := by
      rcases hne with ⟨L, hLS, hcL⟩
      exact ⟨L, Finset.mem_filter.mpr ⟨hLS, hcL⟩⟩
    have hsum' : ∑ L ∈ S', c L •
        nicholsProj (diag2DBraidMap k ζ μ) n
          (tensorPowCast (k := k) (V := Fin 2 →₀ k) L.2.2 (prodY k ζ L.1)) = 0 := by
      rw [← hsum]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun L hLS hLnot => by
        have : c L = 0 := by
          by_contra h
          exact hLnot (Finset.mem_filter.mpr ⟨hLS, h⟩)
        rw [this, zero_smul]
    cases n with
    | zero =>
      rcases hS'ne with ⟨⟨L, hpw, hdeg⟩, hmem⟩
      have hLnil : L = [] := by
        cases L with
        | nil => rfl
        | cons a t => simp [listDeg] at hdeg
      have hsub : S' = {⟨[], List.Pairwise.nil, rfl⟩} := by
        ext ⟨L', hpw', hdeg'⟩
        simp only [Finset.mem_singleton, Subtype.mk.injEq]
        constructor
        · intro _
          cases L' with
          | nil => rfl
          | cons a t => simp [listDeg] at hdeg'
        · intro h; subst h
          have : (⟨L, hpw, hdeg⟩ : {L : List ℕ // L.Pairwise (· > ·) ∧ listDeg L = 0}) =
              ⟨[], List.Pairwise.nil, rfl⟩ := Subtype.ext hLnil
          rw [← this]; exact hmem
      rw [hsub, Finset.sum_singleton] at hsum'
      have hc0 : c ⟨[], List.Pairwise.nil, rfl⟩ ≠ 0 := by
        have h := (Finset.mem_filter.mp hmem).2
        have heq : (⟨L, hpw, hdeg⟩ : {L : List ℕ // L.Pairwise (· > ·) ∧ listDeg L = 0}) =
            ⟨[], List.Pairwise.nil, rfl⟩ := Subtype.ext hLnil
        rwa [← heq]
      have hp0 : nicholsProj (diag2DBraidMap k ζ μ) 0 (1 : k) ≠ 0 := by
        intro h0
        have : quantumSym (diag2DBraidMap k ζ μ) 0 (1 : k) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mp h0
        simp [quantumSym] at this
      have hsmul : c ⟨[], List.Pairwise.nil, rfl⟩ •
          nicholsProj (diag2DBraidMap k ζ μ) 0 (1 : k) = 0 := by
        change c ⟨[], List.Pairwise.nil, rfl⟩ •
          nicholsProj (diag2DBraidMap k ζ μ) 0
            (tensorPowCast (rfl : 0 = 0) (1 : k)) = 0 at hsum'
        rwa [tensorPowCast_rfl] at hsum'
      exact (smul_ne_zero hc0 hp0) hsmul
    | succ n' =>
      have hnonnil : ∀ L ∈ S', L.1 ≠ [] := by
        intro ⟨L, _, hdeg⟩ _ hnil
        subst hnil; simp [listDeg] at hdeg
      let headOf : {L : List ℕ // L.Pairwise (· > ·) ∧ listDeg L = n' + 1} → ℕ :=
        fun L => L.1.headD 0
      obtain ⟨Lmax, hLmax_mem, hLmax_ge⟩ := Finset.exists_max_image S' headOf hS'ne
      set M := headOf Lmax
      have hM_le : M ≤ n' := by
        cases hL : Lmax.1 with
        | nil => exact (hnonnil Lmax hLmax_mem hL).elim
        | cons a t =>
          have hdeg := Lmax.2.2
          rw [hL, listDeg] at hdeg
          have : M = a := by simp [M, headOf, hL]
          omega
      set d := n' - M
      have hd_eq : n' + 1 = d + M + 1 := by omega
      let castN := nicholsDegCast (diag2DBraidMap k ζ μ) hd_eq
      let Phi : NicholsDeg (diag2DBraidMap k ζ μ) (n' + 1) →ₗ[k]
          NicholsDeg (diag2DBraidMap k ζ μ) d :=
        (diagNicholsDeriv0Iter k ζ μ M d).comp ((diagNicholsDeriv k ζ μ 1 (d + M)).comp castN)
      have hPhi_zero : Phi (∑ L ∈ S', c L •
          nicholsProj (diag2DBraidMap k ζ μ) (n' + 1)
            (tensorPowCast (k := k) (V := Fin 2 →₀ k) L.2.2 (prodY k ζ L.1))) = 0 := by
        rw [hsum', map_zero]
      rw [map_sum] at hPhi_zero
      let T : Finset {L' : List ℕ // L'.Pairwise (· > ·) ∧ listDeg L' = d} :=
        (S'.filter (fun L => headOf L = M)).attach.image fun ⟨L, hL⟩ =>
          ⟨L.1.tail,
            by
              have hpw := L.2.1
              cases h : L.1 with
              | nil => exact (hnonnil L (Finset.mem_filter.mp hL).1 h).elim
              | cons a t => simpa [h] using (List.pairwise_cons.mp (h ▸ hpw)).2,
            by
              have hdeg := L.2.2
              have hhd := (Finset.mem_filter.mp hL).2
              cases h : L.1 with
              | nil => exact (hnonnil L (Finset.mem_filter.mp hL).1 h).elim
              | cons a t =>
                have ha : a = M := by simpa [headOf, h] using hhd
                rw [h, listDeg] at hdeg
                simp; omega⟩
      let c' : {L' : List ℕ // L'.Pairwise (· > ·) ∧ listDeg L' = d} → k := fun L' =>
        if h : (∀ a ∈ L'.1, M > a) then
          c ⟨M :: L'.1, List.pairwise_cons.mpr ⟨h, L'.2.1⟩, by simp [listDeg, L'.2.2]; omega⟩
        else 0
      have hPhi_eval :
          ∑ L ∈ S', Phi (c L • nicholsProj (diag2DBraidMap k ζ μ) (n' + 1)
            (tensorPowCast (k := k) (V := Fin 2 →₀ k) L.2.2 (prodY k ζ L.1))) =
          ((M.factorial : k) * (1 - ζ) ^ M) •
            ∑ L' ∈ T, c' L' • nicholsProj (diag2DBraidMap k ζ μ) d
              (tensorPowCast (k := k) (V := Fin 2 →₀ k) L'.2.2 (prodY k ζ L'.1)) := by
        rw [Finset.smul_sum]
        have hsplit :
            ∑ L ∈ S', Phi (c L • nicholsProj (diag2DBraidMap k ζ μ) (n' + 1)
              (tensorPowCast (k := k) (V := Fin 2 →₀ k) L.2.2 (prodY k ζ L.1))) =
            ∑ L ∈ S'.filter (fun L => headOf L = M),
              Phi (c L • nicholsProj (diag2DBraidMap k ζ μ) (n' + 1)
                (tensorPowCast (k := k) (V := Fin 2 →₀ k) L.2.2 (prodY k ζ L.1))) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun L hLS' hnot => ?_
          have hneM : headOf L ≠ M := fun heq => hnot (Finset.mem_filter.mpr ⟨hLS', heq⟩)
          have hleM : headOf L ≤ M := hLmax_ge L hLS'
          have hltM : headOf L < M := lt_of_le_of_ne hleM hneM
          have hall : ∀ a ∈ L.1, a < M := by
            cases hL : L.1 with
            | nil => exact (hnonnil L hLS' hL).elim
            | cons b t =>
              have hb : b < M := by simpa [headOf, hL] using hltM
              have hpw := List.pairwise_cons.mp (hL ▸ L.2.1)
              intro a ha
              simp only [List.mem_cons] at ha
              rcases ha with rfl | hat
              · exact hb
              · exact lt_trans (hpw.1 a hat) hb
          rw [map_smul]
          dsimp only [Phi, castN, LinearMap.comp_apply]
          rw [nicholsDegCast_proj, diagNicholsDeriv_proj, diagNicholsDeriv0Iter_proj,
            tensorPowCast_trans,
            diagSkewDeriv0Iter_deriv1_prodY_lt ζ μ M L.1 d (L.2.2.trans hd_eq) hall,
            map_zero, smul_zero]
        rw [hsplit]
        rw [← Finset.sum_attach (S'.filter (fun L => headOf L = M))]
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun ⟨L, hL⟩ _ => ?_
          have hLS' := (Finset.mem_filter.mp hL).1
          have hhd := (Finset.mem_filter.mp hL).2
          rcases L with ⟨Llist, hpw, hdeg⟩
          cases Llist with
          | nil => exact (hnonnil _ hLS' rfl).elim
          | cons a t =>
            have ha : a = M := by simpa [headOf] using hhd
            subst ha
            have hpw_cons := List.pairwise_cons.mp hpw
            have htd : listDeg t = d := by simp [listDeg] at hdeg; omega
            have hc'_eq : c' ⟨t, hpw_cons.2, htd⟩ = c ⟨M :: t, hpw, hdeg⟩ := by
              dsimp only [c']
              split_ifs with h
              · rfl
              · exact (h hpw_cons.1).elim
            dsimp only [List.tail]
            rw [hc'_eq, map_smul, smul_comm]
            congr 1
            dsimp only [Phi, castN, LinearMap.comp_apply]
            rw [nicholsDegCast_proj, diagNicholsDeriv_proj, diagNicholsDeriv0Iter_proj,
              tensorPowCast_trans]
            have hcons := diagSkewDeriv0Iter_deriv1_prodY_cons ζ μ M t
              (fun x hx => hpw_cons.1 x hx)
            have hcast_eq :
                diagSkewDeriv0Iter k ζ μ M d
                  (diagSkewDeriv k ζ μ 1 (d + M)
                    (tensorPowCast (k := k) (V := Fin 2 →₀ k) (hdeg.trans hd_eq)
                      (prodY k ζ (M :: t)))) =
                ((M.factorial : k) * (1 - ζ) ^ M) •
                  tensorPowCast (k := k) (V := Fin 2 →₀ k) htd (prodY k ζ t) := by
              rw [← map_smul, ← hcons, diagSkewDeriv0Iter_cast ζ μ rfl htd]
              congr 1
              exact diagSkewDeriv_cast_eq ζ μ 1 (by omega : listDeg t + M + 1 = d + M + 1)
                (prodY k ζ (M :: t))
            rw [hcast_eq, map_smul]
            rfl
        · intro ⟨L₁, hL₁⟩ _ ⟨L₂, hL₂⟩ _ heq
          apply Subtype.ext
          apply Subtype.ext
          have htail : L₁.1.tail = L₂.1.tail := congrArg Subtype.val heq
          cases h1 : L₁.1 with
          | nil => exact (hnonnil L₁ (Finset.mem_filter.mp hL₁).1 h1).elim
          | cons a₁ t₁ =>
            cases h2 : L₂.1 with
            | nil => exact (hnonnil L₂ (Finset.mem_filter.mp hL₂).1 h2).elim
            | cons a₂ t₂ =>
              have ha1 : a₁ = M := by simpa [headOf, h1] using (Finset.mem_filter.mp hL₁).2
              have ha2 : a₂ = M := by simpa [headOf, h2] using (Finset.mem_filter.mp hL₂).2
              simp [h1, h2] at htail
              rw [ha1, ha2, htail]
      rw [hPhi_eval] at hPhi_zero
      have hcoeff_ne : ((M.factorial : k) * (1 - ζ) ^ M) ≠ 0 := by
        apply mul_ne_zero
        · exact_mod_cast (Nat.factorial_pos M).ne'
        · exact pow_ne_zero M (sub_ne_zero.mpr hζ1.symm)
      have hsumT : ∑ L' ∈ T, c' L' • nicholsProj (diag2DBraidMap k ζ μ) d
          (tensorPowCast (k := k) (V := Fin 2 →₀ k) L'.2.2 (prodY k ζ L'.1)) = 0 :=
        (smul_eq_zero.mp hPhi_zero).resolve_left hcoeff_ne
      have hih := (linearIndependent_iff'.mp (ih d (by omega))) T c' hsumT
      have hLmax_flt : Lmax ∈ S'.filter (fun L => headOf L = M) :=
        Finset.mem_filter.mpr ⟨hLmax_mem, rfl⟩
      cases hLmax_eq : Lmax.1 with
      | nil => exact (hnonnil Lmax hLmax_mem hLmax_eq).elim
      | cons a t =>
        have ha : a = M := by simp [M, headOf, hLmax_eq]
        have hpw_m : (M :: t).Pairwise (· > ·) := by rw [← ha, ← hLmax_eq]; exact Lmax.2.1
        have hdeg_m : listDeg (M :: t) = n' + 1 := by rw [← ha, ← hLmax_eq]; exact Lmax.2.2
        have hLmax_sub : Lmax = ⟨M :: t, hpw_m, hdeg_m⟩ := Subtype.ext (by rw [hLmax_eq, ha])
        have hpw_cons := List.pairwise_cons.mp hpw_m
        have htd : listDeg t = d := by simp [listDeg] at hdeg_m; omega
        have htT : (⟨t, hpw_cons.2, htd⟩ : {L' : List ℕ // L'.Pairwise (· > ·) ∧ listDeg L' = d}) ∈ T := by
          refine Finset.mem_image.mpr ⟨⟨Lmax, hLmax_flt⟩, Finset.mem_attach _ _, ?_⟩
          apply Subtype.ext
          simp [hLmax_eq]
        have h0 := hih ⟨t, hpw_cons.2, htd⟩ htT
        have hc'_eq : c' ⟨t, hpw_cons.2, htd⟩ = c ⟨M :: t, hpw_m, hdeg_m⟩ := by
          dsimp only [c']
          split_ifs with h
          · rfl
          · exact (h hpw_cons.1).elim
        rw [hc'_eq, ← hLmax_sub] at h0
        exact (Finset.mem_filter.mp hLmax_mem).2 h0

/-- Proof of Theorem 3.1: elementary lower bound `dim 𝔅^n(W, c_W) ≥ q(n)` and `GKdim = ∞`
for 2D diagonal type `q = [[1, ζ], [1, μ]]` (`ζ ≠ 0, 1`, `μ ≠ 0`). -/
theorem proof_thm_3_1_diag_2d {k : Type u} [Field k] [CharZero k] (ζ μ : k)
    (_hζ0 : ζ ≠ 0) (hζ1 : ζ ≠ 1) (_hμ : μ ≠ 0) :
    (∀ n : ℕ, distinctPartitions n ≤ nicholsDim (diag2DBraidMap k ζ μ) n) ∧
    gkDim (nicholsDim (diag2DBraidMap k ζ μ)) = ⊤ := by
  have hdim : ∀ n : ℕ, distinctPartitions n ≤ nicholsDim (diag2DBraidMap k ζ μ) n := by
    intro n
    classical
    have hli := linearIndependent_prodY_strictlyDecreasing (k := k) ζ μ hζ1 n
    let embed : Nat.Partition.distincts n → {L : List ℕ // L.Pairwise (· > ·) ∧ listDeg L = n} :=
      fun p => ⟨(p.1.parts.sort (· ≥ ·)).map (· - 1),
        by
          have hnodup : p.1.parts.Nodup := by simpa [Nat.Partition.distincts] using p.2
          have hsorted : (p.1.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) :=
            Multiset.pairwise_sort p.1.parts (· ≥ ·)
          have hnd : (p.1.parts.sort (· ≥ ·)).Nodup := by
            rw [← Multiset.coe_nodup, Multiset.sort_eq]; exact hnodup
          have hstrict : (p.1.parts.sort (· ≥ ·)).Pairwise (· > ·) :=
            (hsorted.and hnd).imp fun ⟨hge, hne⟩ => lt_of_le_of_ne hge (Ne.symm hne)
          rw [List.pairwise_map]
          refine hstrict.imp_of_mem fun {a b} ha hb hab => ?_
          have ha_pos : 0 < a := p.1.parts_pos (by simpa using ha)
          have hb_pos : 0 < b := p.1.parts_pos (by simpa using hb)
          omega,
        by
          have hsum_deg : ∀ l : List ℕ, (∀ a ∈ l, 0 < a) →
              listDeg (l.map (· - 1)) = l.sum := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons a t ih =>
              intro hpos
              simp only [List.map_cons, listDeg, List.sum_cons]
              rw [ih (fun x hx => hpos x (by simp [hx]))]
              have ha := hpos a (by simp)
              omega
          rw [hsum_deg _ (fun a ha => p.1.parts_pos (by simpa using ha))]
          have hms := congrArg Multiset.sum (Multiset.sort_eq p.1.parts (· ≥ ·))
          rw [Multiset.sum_coe] at hms
          exact hms.trans p.1.parts_sum⟩
    have hembed_inj : Function.Injective embed := by
      intro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
      apply Subtype.ext
      apply Nat.Partition.ext
      have hlist : (p₁.parts.sort (· ≥ ·)).map (· - 1) = (p₂.parts.sort (· ≥ ·)).map (· - 1) :=
        congrArg Subtype.val heq
      have hrec : ∀ (p : Nat.Partition n),
          ((p.parts.sort (· ≥ ·)).map (· - 1)).map (· + 1) = p.parts.sort (· ≥ ·) := by
        intro p
        rw [List.map_map]
        have hcongr : List.map ((· + 1) ∘ (· - 1)) (p.parts.sort (· ≥ ·)) =
            List.map id (p.parts.sort (· ≥ ·)) := by
          refine List.map_congr_left fun a ha => ?_
          have hpos : 0 < a := p.parts_pos (by simpa using ha)
          simp; omega
        rw [hcongr, List.map_id]
      have hsort_eq : p₁.parts.sort (· ≥ ·) = p₂.parts.sort (· ≥ ·) := by
        rw [← hrec p₁, ← hrec p₂, hlist]
      rw [← Multiset.sort_eq p₁.parts (· ≥ ·), ← Multiset.sort_eq p₂.parts (· ≥ ·), hsort_eq]
    have hli_f := hli.comp embed hembed_inj
    have : Module.Finite k (TensorPow k (Fin 2 →₀ k) n) := tensorPow_finite n
    simpa [distinctPartitions, nicholsDim] using hli_f.fintype_card_le_finrank
  exact ⟨hdim, gkDim_eq_top_of_distinctPartitions_le hdim⟩

end Diag2D

section RootsAndBaseChange

/-! ### Part C: Roots of unity in `AlgebraicClosure k` and base change for racks -/

lemma exists_root_pow_eq_one_ne_one {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ ζ : K, ζ ^ d = 1 ∧ ζ ≠ 1 ∧ ζ ≠ 0 := by
  have hdeg_le : ∀ m : ℕ, (∑ i ∈ Finset.range m, (Polynomial.X : Polynomial K) ^ i).natDegree ≤ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans ih (by omega)
      · simp
  let p : Polynomial K := ∑ i ∈ Finset.range d, Polynomial.X ^ i
  have hdeg : p.natDegree = d - 1 := by
    have hsplit : p = Polynomial.X ^ (d - 1) + ∑ i ∈ Finset.range (d - 1), Polynomial.X ^ i := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [show p = ∑ i ∈ Finset.range ((d - 1) + 1), Polynomial.X ^ i by rw [← this]]
      rw [Finset.sum_range_succ, add_comm]
    rw [hsplit, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · rw [Polynomial.natDegree_X_pow]
      exact lt_of_le_of_lt (hdeg_le (d - 1)) (by omega)
  have hp_deg : p.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree]
    · rw [hdeg]
      exact_mod_cast (by omega : d - 1 ≠ 0)
    · intro hp0
      have h1 : p.eval 1 = (d : K) := by simp [p]
      rw [hp0, Polynomial.eval_zero] at h1
      have hd0 : (d : K) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      exact hd0 h1.symm
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root p hp_deg
  have hζ_eval : ∑ i ∈ Finset.range d, ζ ^ i = 0 := by
    simpa [p, Polynomial.IsRoot, Polynomial.eval_finsetSum] using hζ
  have hpow : ζ ^ d = 1 := by
    have hgeom : (ζ - 1) * ∑ i ∈ Finset.range d, ζ ^ i = ζ ^ d - 1 := by
      simpa using mul_geom_sum ζ d
    rw [hζ_eval, mul_zero] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  have hne1 : ζ ≠ 1 := by
    intro h1
    subst h1
    simp at hζ_eval
    omega
  have hne0 : ζ ≠ 0 := by
    intro h0
    subst h0
    rw [zero_pow (by omega : d ≠ 0)] at hpow
    exact zero_ne_one hpow
  exact ⟨ζ, hpow, hne1, hne0⟩

/-- Canonical `K`-linear equivalence `K ⊗_k (X →₀ k) ≃ₗ[K] (X →₀ K)` intertwining rack braidings. -/
noncomputable def rackBaseChangeEquiv (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : Type u) : (K ⊗[k] (X →₀ k)) ≃ₗ[K] (X →₀ K) := by
  let bil : K →ₗ[K] (X →₀ k) →ₗ[k] (X →₀ K) :=
    { toFun := fun r =>
        { toFun := fun a => r • Finsupp.mapRange (algebraMap k K) (map_zero _) a
          map_add' := fun a₁ a₂ => by simp [Finsupp.mapRange_add, smul_add]
          map_smul' := fun c a => by
            ext x
            simp [Algebra.smul_def, mul_left_comm] }
      map_add' := fun r₁ r₂ => by
        ext a x; simp
      map_smul' := fun c r => by
        ext a x; simp }
  let fwd : K ⊗[k] (X →₀ k) →ₗ[K] (X →₀ K) := TensorProduct.AlgebraTensorModule.lift bil
  let bwd : (X →₀ K) →ₗ[K] K ⊗[k] (X →₀ k) :=
    Finsupp.lsum K fun x => LinearMap.toSpanSingleton K (K ⊗[k] (X →₀ k))
      ((1 : K) ⊗ₜ[k] Finsupp.single x (1 : k))
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply Finsupp.lhom_ext'
    intro x
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply, bwd,
      Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul, fwd,
      TensorProduct.AlgebraTensorModule.lift_apply, TensorProduct.lift.tmul,
      LinearMap.restrictScalars_apply, bil, LinearMap.coe_mk, AddHom.coe_mk,
      Finsupp.mapRange_single, map_one]
  · apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢; rw [hx, hy]
    | tmul r a =>
      induction a using Finsupp.induction_linear with
      | zero => simp
      | add a₁ a₂ h₁ h₂ =>
        simp only [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | single x s =>
        rw [LinearMap.comp_apply, LinearMap.id_apply]
        dsimp only [fwd]
        rw [TensorProduct.AlgebraTensorModule.lift_apply, TensorProduct.lift.tmul,
          LinearMap.restrictScalars_apply]
        simp only [bil, bwd, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.mapRange_single,
          Finsupp.smul_single, smul_eq_mul, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
        calc (r * algebraMap k K s) • ((1 : K) ⊗ₜ[k] Finsupp.single x (1 : k))
            = ((r * algebraMap k K s) • (1 : K)) ⊗ₜ[k] Finsupp.single x (1 : k) :=
              TensorProduct.smul_tmul' _ _ _
          _ = (s • r) ⊗ₜ[k] Finsupp.single x (1 : k) := by
              congr 1; rw [smul_eq_mul, mul_one, Algebra.smul_def, mul_comm]
          _ = r ⊗ₜ[k] (s • Finsupp.single x (1 : k)) := TensorProduct.smul_tmul s r _
          _ = r ⊗ₜ[k] Finsupp.single x s := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]

lemma rackBaseChangeEquiv_tmul_single {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Type u} (r : K) (x : X) :
    rackBaseChangeEquiv k K X (r ⊗ₜ[k] Finsupp.single x (1 : k)) = Finsupp.single x r := by
  simp [rackBaseChangeEquiv, Finsupp.mapRange_single, Finsupp.smul_single]

lemma nicholsDim_rack_baseChange {k K X : Type u} [Field k] [Field K] [Algebra k K]
    [Fintype X] (R : Rack X) (n : ℕ) :
    nicholsDim (rackBraidMap K R) n = nicholsDim (rackBraidMap k R) n := by
  have hbc := (nicholsDeg_baseChange (K := K) (rackBraidMap k R) n).2
  rw [← hbc]
  let e := rackBaseChangeEquiv k K X
  have hbr : IsBraidedMap (baseChangeBraid K (rackBraidMap k R)) (rackBraidMap K R) e.toLinearMap := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢; rw [hx, hy]
    | tmul u v =>
      induction u using TensorProduct.inductionOn with
      | add x y hx hy =>
        simp only [TensorProduct.add_tmul, map_add] at hx hy ⊢; rw [hx, hy]
      | tmul r₁ a =>
        induction v using TensorProduct.inductionOn with
        | add x y hx hy =>
          simp only [TensorProduct.tmul_add, map_add] at hx hy ⊢; rw [hx, hy]
        | tmul r₂ b =>
          induction a using Finsupp.induction_linear with
          | zero => simp
          | add a₁ a₂ h₁ h₂ =>
            simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢
            rw [h₁, h₂]
          | single x s₁ =>
            induction b using Finsupp.induction_linear with
            | zero => simp
            | add b₁ b₂ h₁ h₂ =>
              simp only [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢
              rw [h₁, h₂]
            | single y s₂ =>
              have h1 : r₁ ⊗ₜ[k] Finsupp.single x s₁ =
                  (r₁ * algebraMap k K s₁) • ((1 : K) ⊗ₜ[k] Finsupp.single x (1 : k)) := by
                calc r₁ ⊗ₜ[k] Finsupp.single x s₁
                    = r₁ ⊗ₜ[k] (s₁ • Finsupp.single x (1 : k)) := by
                      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
                  _ = (s₁ • r₁) ⊗ₜ[k] Finsupp.single x (1 : k) := (TensorProduct.smul_tmul s₁ r₁ _).symm
                  _ = ((r₁ * algebraMap k K s₁) • (1 : K)) ⊗ₜ[k] Finsupp.single x (1 : k) := by
                      rw [Algebra.smul_def, smul_eq_mul, mul_one, mul_comm]
                  _ = (r₁ * algebraMap k K s₁) • ((1 : K) ⊗ₜ[k] Finsupp.single x (1 : k)) :=
                      (TensorProduct.smul_tmul' _ _ _).symm
              have h2 : r₂ ⊗ₜ[k] Finsupp.single y s₂ =
                  (r₂ * algebraMap k K s₂) • ((1 : K) ⊗ₜ[k] Finsupp.single y (1 : k)) := by
                calc r₂ ⊗ₜ[k] Finsupp.single y s₂
                    = r₂ ⊗ₜ[k] (s₂ • Finsupp.single y (1 : k)) := by
                      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
                  _ = (s₂ • r₂) ⊗ₜ[k] Finsupp.single y (1 : k) := (TensorProduct.smul_tmul s₂ r₂ _).symm
                  _ = ((r₂ * algebraMap k K s₂) • (1 : K)) ⊗ₜ[k] Finsupp.single y (1 : k) := by
                      rw [Algebra.smul_def, smul_eq_mul, mul_one, mul_comm]
                  _ = (r₂ * algebraMap k K s₂) • ((1 : K) ⊗ₜ[k] Finsupp.single y (1 : k)) :=
                      (TensorProduct.smul_tmul' _ _ _).symm
              rw [h1, h2, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul,
                map_smul, map_smul]
              congr 2
              simp only [LinearMap.comp_apply]
              rw [baseChangeBraid_one_tmul, rackBraidMap_tmul_single, distribBaseChange_apply_tmul,
                TensorProduct.map_tmul, TensorProduct.map_tmul]
              simp only [e, LinearEquiv.coe_toLinearMap, rackBaseChangeEquiv_tmul_single,
                rackBraidMap_tmul_single]
  have hbr_inv : IsBraidedMap (rackBraidMap K R) (baseChangeBraid K (rackBraidMap k R))
      e.symm.toLinearMap := by
    apply LinearMap.ext
    intro z
    have h1 := LinearMap.congr_fun hbr ((TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap) z)
    simp only [LinearMap.comp_apply] at h1
    have hid : (TensorProduct.map e.toLinearMap e.toLinearMap).comp
        (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap) = LinearMap.id := by
      rw [← TensorProduct.map_comp]
      simp [TensorProduct.map_id]
    have h2 : (TensorProduct.map e.toLinearMap e.toLinearMap)
        ((TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap) z) = z :=
      LinearMap.congr_fun hid z
    rw [h2] at h1
    have h3 := congrArg (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap) h1.symm
    have hid' : (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap).comp
        (TensorProduct.map e.toLinearMap e.toLinearMap) = LinearMap.id := by
      rw [← TensorProduct.map_comp]
      simp [TensorProduct.map_id]
    have h4 := LinearMap.congr_fun hid'
      (baseChangeBraid K (rackBraidMap k R)
        ((TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap) z))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h4
    simpa [h4] using h3
  have hle1 := (nicholsDeg_map_of_injective_braided _ _ e.toLinearMap e.injective hbr n).2
    inferInstance
  have hle2 := (nicholsDeg_map_of_injective_braided _ _ e.symm.toLinearMap e.symm.injective
    hbr_inv n).2 (by
      have : Module.Finite K (X →₀ K) := inferInstance
      exact Module.Finite.equiv e.symm)
  exact le_antisymm hle2 hle1

/-- Universe-lifted cyclic permutation rack `C_d` in `Type u`. -/
def cyclicRackULift (d : ℕ) [NeZero d] : Rack (ULift.{u} (ZMod d)) where
  act _ y := ULift.up (y.down + 1)
  left_bijective _ :=
    ⟨fun _ _ h => ULift.ext ((Equiv.addRight (1 : ZMod d)).injective (congrArg ULift.down h)),
     fun b => ⟨ULift.up (b.down - 1), ULift.ext (sub_add_cancel b.down 1)⟩⟩
  self_distrib _ _ _ := rfl

lemma cyclicRackULift_nicholsDim_ge {k : Type u} [Field k] [CharZero k]
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (n : ℕ) :
    distinctPartitions n ≤ nicholsDim (rackBraidMap k (cyclicRackULift.{u} d)) n := by
  let K := AlgebraicClosure k
  rw [← nicholsDim_rack_baseChange (K := K) (cyclicRackULift.{u} d) n]
  obtain ⟨ζ, hζpow, hζ1, hζ0⟩ := exists_root_pow_eq_one_ne_one (K := K) hd
  let v₀ : ULift.{u} (ZMod d) →₀ K := ∑ j : ULift.{u} (ZMod d), Finsupp.single j (1 : K)
  let v₁ : ULift.{u} (ZMod d) →₀ K :=
    ∑ j : ULift.{u} (ZMod d), (ζ ^ j.down.val) • Finsupp.single j (1 : K)
  let ι : (Fin 2 →₀ K) →ₗ[K] (ULift.{u} (ZMod d) →₀ K) :=
    Finsupp.lsum K fun a => LinearMap.toSpanSingleton K _ (if a = 0 then v₀ else v₁)
  have hι0 : ι (Finsupp.single 0 (1 : K)) = v₀ := by simp [ι]
  have hι1 : ι (Finsupp.single 1 (1 : K)) = v₁ := by simp [ι]
  have hι_inj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hw_eq : w = w 0 • Finsupp.single 0 (1 : K) + w 1 • Finsupp.single 1 (1 : K) := by
      ext a; fin_cases a <;> simp
    have hval : w 0 • v₀ + w 1 • v₁ = 0 := by
      rw [← hι0, ← hι1, ← map_smul, ← map_smul, ← map_add, ← hw_eq]
      exact hw
    have hev0 : w 0 + w 1 = 0 := by
      have h := congrArg (fun f : ULift.{u} (ZMod d) →₀ K => f (ULift.up 0)) hval
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply, v₀, v₁,
        Finsupp.finsetSum_apply, smul_eq_mul, Finsupp.single_apply, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero, ZMod.val_zero, pow_zero,
        mul_one] at h
      exact h
    have h1val : (1 : ZMod d).val = 1 := ZMod.val_one_eq_one_mod d ▸ Nat.mod_eq_of_lt (by omega)
    have hev1 : w 0 + w 1 * ζ = 0 := by
      have h := congrArg (fun f : ULift.{u} (ZMod d) →₀ K => f (ULift.up 1)) hval
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply, v₀, v₁,
        Finsupp.finsetSum_apply, smul_eq_mul, Finsupp.single_apply, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero, h1val, pow_one] at h
      exact h
    have hw1 : w 1 = 0 := by
      have hsub : w 1 * (ζ - 1) = 0 := by linear_combination hev1 - hev0
      exact (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hζ1)
    have hw0 : w 0 = 0 := by linear_combination hev0 - hw1
    rw [hw_eq, hw0, hw1, zero_smul, zero_smul, add_zero]
  let shiftEquiv : ULift.{u} (ZMod d) ≃ ULift.{u} (ZMod d) :=
    Equiv.ulift.trans ((Equiv.addRight (1 : ZMod d)).trans Equiv.ulift.symm)
  have hshift_v0 : ∀ x : ULift.{u} (ZMod d), rackPhiLin K (cyclicRackULift.{u} d) x v₀ = v₀ := by
    intro x
    simp only [v₀, map_sum, rackPhiLin_single, cyclicRackULift]
    exact Fintype.sum_equiv shiftEquiv _ _ fun _ => rfl
  have hshift_v1 : ∀ x : ULift.{u} (ZMod d),
      rackPhiLin K (cyclicRackULift.{u} d) x v₁ = ζ⁻¹ • v₁ := by
    intro x
    simp only [v₁, map_sum, map_smul, rackPhiLin_single, cyclicRackULift, Finset.smul_sum]
    refine Fintype.sum_equiv shiftEquiv _ _ fun j => ?_
    rw [smul_smul]
    congr 1
    by_cases hlast : j.down.val + 1 = d
    · have hj1 : j.down + 1 = 0 := by
        have hval : (j.down + 1).val = 0 := by
          rw [ZMod.val_add, ZMod.val_one_eq_one_mod d, Nat.mod_eq_of_lt (by omega : 1 < d), hlast,
            Nat.mod_self]
        exact (ZMod.val_eq_zero _).mp hval
      change ζ ^ j.down.val = ζ⁻¹ * ζ ^ (j.down + 1).val
      rw [hj1, ZMod.val_zero, pow_zero, mul_one]
      have : ζ ^ j.down.val * ζ = ζ ^ d := by rw [← pow_succ, hlast]
      rw [hζpow] at this
      exact eq_inv_of_mul_eq_one_left this
    · have hlt : j.down.val + 1 < d := by have := j.down.val_lt; omega
      have hval : (j.down + 1).val = j.down.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod d, Nat.mod_eq_of_lt (by omega : 1 < d),
          Nat.mod_eq_of_lt hlt]
      change ζ ^ j.down.val = ζ⁻¹ * ζ ^ (j.down + 1).val
      rw [hval, pow_succ, mul_left_comm, inv_mul_cancel₀ hζ0, mul_one]
  have hbr : IsBraidedMap (diag2DBraidMap K ζ⁻¹ ζ⁻¹) (rackBraidMap K (cyclicRackULift.{u} d)) ι := by
    apply TensorProduct.ext'
    intro a b
    have ha : a = a 0 • Finsupp.single 0 (1 : K) + a 1 • Finsupp.single 1 (1 : K) := by
      ext i; fin_cases i <;> simp
    have hb : b = b 0 • Finsupp.single 0 (1 : K) + b 1 • Finsupp.single 1 (1 : K) := by
      ext i; fin_cases i <;> simp
    have hpair : ∀ (p q : Fin 2),
        (TensorProduct.map ι ι) (diag2DBraidMap K ζ⁻¹ ζ⁻¹
          (Finsupp.single p (1 : K) ⊗ₜ[K] Finsupp.single q (1 : K))) =
        rackBraidMap K (cyclicRackULift.{u} d)
          (ι (Finsupp.single p (1 : K)) ⊗ₜ[K] ι (Finsupp.single q (1 : K))) := by
      intro p q
      have hrc : ∀ (u w : ULift.{u} (ZMod d) →₀ K) (c_val : K),
          (∀ x : ULift.{u} (ZMod d), rackPhiLin K (cyclicRackULift.{u} d) x w = c_val • w) →
          rackBraidMap K (cyclicRackULift.{u} d) (u ⊗ₜ[K] w) = c_val • (w ⊗ₜ[K] u) := by
        intro u w c_val hsh
        induction u using Finsupp.induction_linear with
        | zero => simp
        | add u₁ u₂ h₁ h₂ =>
          rw [TensorProduct.add_tmul, map_add, h₁, h₂, TensorProduct.tmul_add, smul_add]
        | single x r =>
          have hxr : Finsupp.single x r = r • Finsupp.single x (1 : K) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [hxr, ← TensorProduct.smul_tmul', map_smul, rackBraidMap_single_tmul, hsh x,
            ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_comm]
      have hι1s : ∀ c_val : K, ι (Finsupp.single 1 c_val) = c_val • v₁ := fun c_val => by
        simp [ι]
      fin_cases p <;> fin_cases q
      · simp only [diag2DBraidMap_single_tmul, diagSigma, TensorProduct.map_tmul]
        simpa [hι0] using (hrc v₀ v₀ 1 (by simpa using hshift_v0)).symm
      · simp only [diag2DBraidMap_single_tmul, diagSigma, TensorProduct.map_tmul]
        simpa [hι0, hι1, hι1s, TensorProduct.smul_tmul'] using (hrc v₀ v₁ ζ⁻¹ hshift_v1).symm
      · simp only [diag2DBraidMap_single_tmul, diagSigma, TensorProduct.map_tmul]
        simpa [hι0, hι1] using (hrc v₁ v₀ 1 (by simpa using hshift_v0)).symm
      · simp only [diag2DBraidMap_single_tmul, diagSigma, TensorProduct.map_tmul]
        simpa [hι1, hι1s, TensorProduct.smul_tmul'] using (hrc v₁ v₁ ζ⁻¹ hshift_v1).symm
    rw [ha, hb]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, map_add, map_smul, LinearMap.comp_apply, TensorProduct.map_tmul]
    simp only [← TensorProduct.map_tmul, hpair]
  have hle := (nicholsDeg_map_of_injective_braided _ _ ι hι_inj hbr n).2 inferInstance
  have hdim_2d := (proof_thm_3_1_diag_2d (k := K) ζ⁻¹ ζ⁻¹ (inv_ne_zero hζ0)
    (fun h => hζ1 (inv_eq_one.mp h)) (inv_ne_zero hζ0)).1 n
  exact hdim_2d.trans hle

end RootsAndBaseChange

section TrivialRack

/-! ### Part D: Trivial rack isomorphism `𝔅(X, 1) ≃ₐ[k] k[X]` (Theorem 1.1 `(3) → (2)`) -/

noncomputable def tensorAlgToMvPoly (k X : Type u) [Field k] :
    TensorAlgebra k (X →₀ k) →ₐ[k] MvPolynomial X k :=
  TensorAlgebra.lift k
    (Finsupp.lsum k fun x => LinearMap.toSpanSingleton k (MvPolynomial X k) (MvPolynomial.X x))

lemma tensorAlgToMvPoly_iota_single {k X : Type u} [Field k] (x : X) :
    tensorAlgToMvPoly k X (TensorAlgebra.ι k (Finsupp.single x (1 : k))) = MvPolynomial.X x := by
  simp [tensorAlgToMvPoly]

lemma tensorPowToAlg_zero {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    (r : k) :
    tensorPowToAlg k V 0 r = algebraMap k (TensorAlgebra k V) r := rfl

lemma tensorPowToAlg_succ_tmul {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    (n : ℕ) (u : TensorPow k V n) (v : V) :
    tensorPowToAlg k V (n + 1) (u ⊗ₜ[k] v) = tensorPowToAlg k V n u * TensorAlgebra.ι k v := by
  conv_lhs => unfold tensorPowToAlg
  rw [TensorProduct.lift.tmul]
  rfl

lemma ev_lastBraid_trivial {k X : Type u} [Field k] {R : Rack X} (htriv : R.IsTrivial)
    (n : ℕ) (z : TensorPow k (X →₀ k) (n + 2)) :
    tensorAlgToMvPoly k X (tensorPowToAlg k (X →₀ k) (n + 2) (lastBraid (rackBraidMap k R) n z)) =
      tensorAlgToMvPoly k X (tensorPowToAlg k (X →₀ k) (n + 2) z) := by
  induction z using tensorPow_inductionOn with
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢; rw [hx, hy]
  | tmul uv b =>
    induction uv using tensorPow_inductionOn with
    | add x y hx hy =>
      simp only [TensorProduct.add_tmul, map_add] at hx hy ⊢; rw [hx, hy]
    | tmul u a =>
      have hswap : rackBraidMap k R (a ⊗ₜ[k] b) = b ⊗ₜ[k] a := by
        induction a using Finsupp.induction_linear with
        | zero => simp
        | add a₁ a₂ h₁ h₂ =>
          rw [TensorProduct.add_tmul, map_add, h₁, h₂, TensorProduct.tmul_add]
        | single x r =>
          have hxr : Finsupp.single x r = r • Finsupp.single x (1 : k) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [hxr, ← TensorProduct.smul_tmul', map_smul, rackBraidMap_single_tmul,
            TensorProduct.tmul_smul]
          congr 1
          have hphi : rackPhiLin k R x b = b := by
            ext y
            simp only [rackPhiLin, Finsupp.lmapDomain_apply]
            have : R.act x = id := funext fun z => htriv x z
            rw [this, Finsupp.mapDomain_id]
          rw [hphi]
      rw [lastBraid_tmul_tmul, hswap, TensorProduct.assoc_symm_tmul,
        tensorPowToAlg_succ_tmul, tensorPowToAlg_succ_tmul,
        tensorPowToAlg_succ_tmul, tensorPowToAlg_succ_tmul,
        map_mul, map_mul, map_mul, map_mul]
      ring

lemma ev_rightMove_trivial {k X : Type u} [Field k] {R : Rack X} (htriv : R.IsTrivial) :
    ∀ (n : ℕ) (z : TensorPow k (X →₀ k) (n + 1)),
      tensorAlgToMvPoly k X (tensorPowToAlg k (X →₀ k) (n + 1)
          (rightMove (rackBraidMap k R) (n + 1) z)) =
        ((n + 1 : ℕ) : k) • tensorAlgToMvPoly k X (tensorPowToAlg k (X →₀ k) (n + 1) z)
  | 0, z => by simp [rightMove]
  | n + 1, z => by
    induction z using tensorPow_inductionOn with
    | add x y hx hy =>
      simp only [map_add, smul_add] at hx hy ⊢; rw [hx, hy]
    | tmul u a =>
      simp only [rightMove, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, map_add]
      rw [LinearMap.rTensor_tmul, ev_lastBraid_trivial htriv, tensorPowToAlg_succ_tmul,
        tensorPowToAlg_succ_tmul, map_mul, map_mul, ev_rightMove_trivial htriv n u,
        Algebra.smul_mul_assoc]
      push_cast
      module

lemma ev_quantumSym_trivial {k X : Type u} [Field k] {R : Rack X} (htriv : R.IsTrivial) :
    ∀ (n : ℕ) (z : TensorPow k (X →₀ k) n),
      tensorAlgToMvPoly k X (tensorPowToAlg k (X →₀ k) n
          (quantumSym (rackBraidMap k R) n z)) =
        (n.factorial : k) • tensorAlgToMvPoly k X (tensorPowToAlg k (X →₀ k) n z)
  | 0, z => by simp [quantumSym]
  | n + 1, z => by
    conv_lhs => unfold quantumSym
    rw [LinearMap.comp_apply]
    have hr : ∀ w : TensorPow k (X →₀ k) (n + 1),
        tensorAlgToMvPoly k X (tensorPowToAlg k (X →₀ k) (n + 1)
          (LinearMap.rTensor (X →₀ k) (quantumSym (rackBraidMap k R) n) w)) =
        (n.factorial : k) • tensorAlgToMvPoly k X (tensorPowToAlg k (X →₀ k) (n + 1) w) := by
      intro w
      induction w using tensorPow_inductionOn with
      | add x y hx hy =>
        simp only [map_add, smul_add] at hx hy ⊢; rw [hx, hy]
      | tmul u a =>
        rw [LinearMap.rTensor_tmul, tensorPowToAlg_succ_tmul, tensorPowToAlg_succ_tmul,
          map_mul, map_mul, ev_quantumSym_trivial htriv n u, Algebra.smul_mul_assoc]
    rw [hr, ev_rightMove_trivial htriv n z, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_comm]

lemma pderiv_ev_iota {k X : Type u} [Field k] (y : X) (a : X →₀ k) :
    MvPolynomial.pderiv y (tensorAlgToMvPoly k X (TensorAlgebra.ι k a)) = MvPolynomial.C (a y) := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ =>
    simp only [map_add, Finsupp.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂]
  | single x s =>
    have hs : Finsupp.single x s = s • Finsupp.single x (1 : k) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul, Derivation.map_smul, tensorAlgToMvPoly_iota_single,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, MvPolynomial.pderiv_X]
    by_cases h : x = y <;> simp [h, Algebra.smul_def]

lemma ev_skewDeriv_trivial {k X : Type u} [Field k] {R : Rack X} (htriv : R.IsTrivial) (y : X) :
    ∀ (n : ℕ) (z : TensorPow k (X →₀ k) (n + 1)),
      tensorAlgToMvPoly k X (tensorPowToAlg k (X →₀ k) n (skewDeriv k R y n z)) =
        MvPolynomial.pderiv y (tensorAlgToMvPoly k X (tensorPowToAlg k (X →₀ k) (n + 1) z))
  | 0, z => by
    induction z using tensorPow_inductionOn with
    | add x₁ x₂ h₁ h₂ =>
      simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | tmul r a =>
      conv_lhs => rw [skewDeriv_zero_tmul, tensorPowToAlg_zero, AlgHom.commutes]
      conv_rhs => rw [tensorPowToAlg_succ_tmul, map_mul, tensorPowToAlg_zero, AlgHom.commutes]
      rw [Derivation.leibniz, pderiv_ev_iota]
      change MvPolynomial.C (r * a y) =
        MvPolynomial.C r * MvPolynomial.C (a y) +
          tensorAlgToMvPoly k X (TensorAlgebra.ι k a) * MvPolynomial.pderiv y (MvPolynomial.C r)
      rw [MvPolynomial.pderiv_C, mul_zero, add_zero, map_mul]
  | n + 1, z => by
    induction z using tensorPow_inductionOn with
    | add x₁ x₂ h₁ h₂ =>
      simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | tmul u a =>
      have hphi : rackPhiLin k R y a = a := by
        ext x
        simp only [rackPhiLin, Finsupp.lmapDomain_apply]
        have : R.act y = id := funext fun z => htriv y z
        rw [this, Finsupp.mapDomain_id]
      rw [skewDeriv_succ_tmul, hphi, map_add, map_add, map_smul, map_smul,
        tensorPowToAlg_succ_tmul, map_mul, ev_skewDeriv_trivial htriv y n u,
        tensorPowToAlg_succ_tmul, map_mul, Derivation.leibniz, pderiv_ev_iota]
      simp only [smul_eq_mul, MvPolynomial.smul_eq_C_mul]
      ring

lemma ev_isHomogeneous {k X : Type u} [Field k] :
    ∀ (n : ℕ) (z : TensorPow k (X →₀ k) n),
      (tensorAlgToMvPoly k X (tensorPowToAlg k (X →₀ k) n z)).IsHomogeneous n
  | 0, r => by
    rw [tensorPowToAlg_zero, AlgHom.commutes]
    exact MvPolynomial.isHomogeneous_C X r
  | n + 1, z => by
    induction z using tensorPow_inductionOn with
    | add x y hx hy =>
      rw [map_add, map_add]
      exact hx.add hy
    | tmul u a =>
      rw [tensorPowToAlg_succ_tmul, map_mul]
      have ha : (tensorAlgToMvPoly k X (TensorAlgebra.ι k a)).IsHomogeneous 1 := by
        induction a using Finsupp.induction_linear with
        | zero => simp [MvPolynomial.isHomogeneous_zero]
        | add a₁ a₂ h₁ h₂ =>
          rw [map_add, map_add]; exact h₁.add h₂
        | single x s =>
          have hs : Finsupp.single x s = s • Finsupp.single x (1 : k) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [hs, map_smul, map_smul, tensorAlgToMvPoly_iota_single, MvPolynomial.smul_eq_C_mul]
          simpa using (MvPolynomial.isHomogeneous_C X s).mul (MvPolynomial.isHomogeneous_X k x)
      exact (ev_isHomogeneous n u).mul ha

lemma trivial_rack_structure {k X : Type u} [Field k] [CharZero k] [Fintype X] [Nonempty X]
    {R : Rack X} (htriv : R.IsTrivial) :
    Nonempty (NicholsAlg (rackBraidMap k R) ≃ₐ[k] MvPolynomial X k) ∧
    (∀ n : ℕ,
      Nonempty
        (NicholsDeg (rackBraidMap k R) n ≃ₗ[k] MvPolynomial.homogeneousSubmodule X k n) ∧
      nicholsDim (rackBraidMap k R) n =
        (n + Fintype.card X - 1).choose (Fintype.card X - 1)) ∧
    gkDim (nicholsDim (rackBraidMap k R)) = (Fintype.card X : EReal) := by
  have hrel_ev : ∀ a b, nicholsRel (rackBraidMap k R) a b →
      tensorAlgToMvPoly k X a = tensorAlgToMvPoly k X b := by
    rintro a b ⟨n, z, hqz, rfl, rfl⟩
    rw [map_zero]
    have h1 := ev_quantumSym_trivial htriv n z
    rw [hqz, map_zero, map_zero] at h1
    have hfac : (n.factorial : k) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    exact (smul_eq_zero.mp h1.symm).resolve_left hfac
  let evBar : NicholsAlg (rackBraidMap k R) →ₐ[k] MvPolynomial X k :=
    RingQuot.liftAlgHom k ⟨tensorAlgToMvPoly k X, hrel_ev⟩
  have hcomm_gen : ∀ x y : X,
      RingQuot.mkAlgHom k (nicholsRel (rackBraidMap k R))
          (TensorAlgebra.ι k (Finsupp.single x (1 : k))) *
        RingQuot.mkAlgHom k (nicholsRel (rackBraidMap k R))
          (TensorAlgebra.ι k (Finsupp.single y (1 : k))) =
      RingQuot.mkAlgHom k (nicholsRel (rackBraidMap k R))
          (TensorAlgebra.ι k (Finsupp.single y (1 : k))) *
        RingQuot.mkAlgHom k (nicholsRel (rackBraidMap k R))
          (TensorAlgebra.ι k (Finsupp.single x (1 : k))) := by
    intro x y
    let z : TensorPow k (X →₀ k) 2 :=
      ((1 : k) ⊗ₜ[k] Finsupp.single x (1 : k)) ⊗ₜ[k] Finsupp.single y (1 : k) -
      ((1 : k) ⊗ₜ[k] Finsupp.single y (1 : k)) ⊗ₜ[k] Finsupp.single x (1 : k)
    have hqz : quantumSym (rackBraidMap k R) 2 z = 0 := by
      have hiff := (proof_lem_2_3_skew_deriv (k := k) R).2.2.2.1 1 z
      rw [hiff]
      intro w
      have h0 : skewDeriv k R w 1 z = 0 := by
        simp only [z, map_sub]
        rw [skewDeriv_succ_tmul, skewDeriv_succ_tmul, skewDeriv_zero_tmul, skewDeriv_zero_tmul]
        simp only [rackPhiLin_single, one_mul]
        rw [htriv w y, htriv w x]
        have hsm : ∀ (r : k) (a : X →₀ k), (r : TensorPow k (X →₀ k) 0) ⊗ₜ[k] a =
            r • ((1 : k) ⊗ₜ[k] a) := fun r a => by
          calc (r : TensorPow k (X →₀ k) 0) ⊗ₜ[k] a
              = (r • (1 : k)) ⊗ₜ[k] a := by simp
            _ = r • ((1 : k) ⊗ₜ[k] a) := (TensorProduct.smul_tmul' r (1 : k) a).symm
        rw [hsm ((Finsupp.single x (1 : k)) w), hsm ((Finsupp.single y (1 : k)) w)]
        abel
      rw [h0, map_zero]
    have hrel : nicholsRel (rackBraidMap k R) (tensorPowToAlg k (X →₀ k) 2 z) 0 :=
      ⟨2, z, hqz, rfl, rfl⟩
    have hmk : RingQuot.mkAlgHom k (nicholsRel (rackBraidMap k R))
        (tensorPowToAlg k (X →₀ k) 2 z) = 0 := by
      simpa using RingQuot.mkAlgHom_rel k hrel
    have htz : tensorPowToAlg k (X →₀ k) 2 z =
        TensorAlgebra.ι k (Finsupp.single x (1 : k)) * TensorAlgebra.ι k (Finsupp.single y (1 : k)) -
        TensorAlgebra.ι k (Finsupp.single y (1 : k)) * TensorAlgebra.ι k (Finsupp.single x (1 : k)) := by
      simp only [z, map_sub]
      rw [tensorPowToAlg_succ_tmul, tensorPowToAlg_succ_tmul, tensorPowToAlg_zero,
        tensorPowToAlg_succ_tmul, tensorPowToAlg_succ_tmul, tensorPowToAlg_zero]
      simp
    rw [htz, map_sub, map_mul, map_mul] at hmk
    exact sub_eq_zero.mp hmk
  have hcomm_all : ∀ a b : NicholsAlg (rackBraidMap k R), a * b = b * a := by
    have hcomm_iota : ∀ (u v : X →₀ k),
        Commute
          (RingQuot.mkAlgHom k (nicholsRel (rackBraidMap k R)) (TensorAlgebra.ι k u))
          (RingQuot.mkAlgHom k (nicholsRel (rackBraidMap k R)) (TensorAlgebra.ι k v)) := by
      intro u v
      induction u using Finsupp.induction_linear with
      | zero => simp [Commute.zero_left]
      | add u₁ u₂ h₁ h₂ =>
        rw [map_add, map_add]; exact h₁.add_left h₂
      | single x r =>
        have hxr : Finsupp.single x r = r • Finsupp.single x (1 : k) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hxr, map_smul, map_smul]
        apply Commute.smul_left
        induction v using Finsupp.induction_linear with
        | zero => simp [Commute.zero_right]
        | add v₁ v₂ h₁ h₂ =>
          rw [map_add, map_add]; exact h₁.add_right h₂
        | single y s =>
          have hys : Finsupp.single y s = s • Finsupp.single y (1 : k) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [hys, map_smul, map_smul]
          apply Commute.smul_right
          exact hcomm_gen x y
    have hcomm_ta : ∀ (a b : TensorAlgebra k (X →₀ k)),
        Commute
          (RingQuot.mkAlgHom k (nicholsRel (rackBraidMap k R)) a)
          (RingQuot.mkAlgHom k (nicholsRel (rackBraidMap k R)) b) := by
      intro a b
      induction a using TensorAlgebra.induction with
      | algebraMap r =>
        rw [AlgHom.commutes]
        exact Algebra.commutes r _
      | ι u =>
        induction b using TensorAlgebra.induction with
        | algebraMap s =>
          rw [AlgHom.commutes]
          exact (Algebra.commutes s _).symm
        | ι v => exact hcomm_iota u v
        | mul b₁ b₂ h₁ h₂ => rw [map_mul]; exact h₁.mul_right h₂
        | add b₁ b₂ h₁ h₂ => rw [map_add]; exact h₁.add_right h₂
      | mul a₁ a₂ h₁ h₂ => rw [map_mul]; exact h₁.mul_left h₂
      | add a₁ a₂ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂
    intro a b
    obtain ⟨a', rfl⟩ := RingQuot.mkAlgHom_surjective k (nicholsRel (rackBraidMap k R)) a
    obtain ⟨b', rfl⟩ := RingQuot.mkAlgHom_surjective k (nicholsRel (rackBraidMap k R)) b
    exact hcomm_ta a' b'
  let instCR : CommRing (NicholsAlg (rackBraidMap k R)) :=
    { (inferInstance : Ring (NicholsAlg (rackBraidMap k R))) with mul_comm := hcomm_all }
  let inv : MvPolynomial X k →ₐ[k] NicholsAlg (rackBraidMap k R) :=
    @MvPolynomial.aeval k (NicholsAlg (rackBraidMap k R)) X _ instCR.toCommSemiring _ fun x =>
      RingQuot.mkAlgHom k (nicholsRel (rackBraidMap k R))
        (TensorAlgebra.ι k (Finsupp.single x (1 : k)))
  have hleft : inv.comp evBar = AlgHom.id k (NicholsAlg (rackBraidMap k R)) := by
    apply RingQuot.ringQuot_ext'
    apply TensorAlgebra.hom_ext
    apply Finsupp.lhom_ext'
    intro x
    apply LinearMap.ext_ring
    simp [inv, evBar, tensorAlgToMvPoly]
  have hright : evBar.comp inv = AlgHom.id k (MvPolynomial X k) := by
    apply MvPolynomial.algHom_ext
    intro x
    simp [inv, evBar, tensorAlgToMvPoly]
  let algEq : NicholsAlg (rackBraidMap k R) ≃ₐ[k] MvPolynomial X k :=
    AlgEquiv.ofAlgHom evBar inv hright hleft
  have hdeg_all : ∀ n : ℕ,
      Nonempty
        (NicholsDeg (rackBraidMap k R) n ≃ₗ[k] MvPolynomial.homogeneousSubmodule X k n) ∧
      nicholsDim (rackBraidMap k R) n =
        (n + Fintype.card X - 1).choose (Fintype.card X - 1) := by
    intro n
    let evDeg : TensorPow k (X →₀ k) n →ₗ[k] MvPolynomial.homogeneousSubmodule X k n :=
      LinearMap.codRestrict (MvPolynomial.homogeneousSubmodule X k n)
        ((tensorAlgToMvPoly k X).toLinearMap.comp (tensorPowToAlg k (X →₀ k) n))
        (fun z => (MvPolynomial.mem_homogeneousSubmodule n _).mpr (ev_isHomogeneous n z))
    have hker_eq : LinearMap.ker (quantumSym (rackBraidMap k R) n) = LinearMap.ker evDeg := by
      clear * - htriv
      induction n with
      | zero =>
        ext r
        simp only [LinearMap.mem_ker, quantumSym, LinearMap.id_apply, evDeg,
          LinearMap.codRestrict_apply, Subtype.ext_iff, ZeroMemClass.coe_zero,
          LinearMap.comp_apply, AlgHom.toLinearMap_apply]
        rw [tensorPowToAlg_zero, AlgHom.commutes]
        change r = 0 ↔ MvPolynomial.C r = 0
        exact MvPolynomial.C_eq_zero.symm
      | succ n ih =>
        ext z
        simp only [LinearMap.mem_ker]
        constructor
        · intro hqz
          apply Subtype.ext
          simp only [evDeg, LinearMap.codRestrict_apply, ZeroMemClass.coe_zero,
            LinearMap.comp_apply, AlgHom.toLinearMap_apply]
          have h1 := ev_quantumSym_trivial htriv (n + 1) z
          rw [hqz, map_zero, map_zero] at h1
          have hfac : ((n + 1).factorial : k) ≠ 0 := by
            exact_mod_cast (Nat.factorial_pos (n + 1)).ne'
          exact (smul_eq_zero.mp h1.symm).resolve_left hfac
        · intro hevz
          have hp0 : tensorAlgToMvPoly k X (tensorPowToAlg k (X →₀ k) (n + 1) z) = 0 :=
            congrArg Subtype.val hevz
          rw [(proof_lem_2_3_skew_deriv (k := k) R).2.2.2.1 n z]
          intro y
          have hdy : tensorAlgToMvPoly k X (tensorPowToAlg k (X →₀ k) n (skewDeriv k R y n z)) = 0 := by
            rw [ev_skewDeriv_trivial htriv y n z, hp0, map_zero]
          have hmem : skewDeriv k R y n z ∈ LinearMap.ker
              (LinearMap.codRestrict (MvPolynomial.homogeneousSubmodule X k n)
                ((tensorAlgToMvPoly k X).toLinearMap.comp (tensorPowToAlg k (X →₀ k) n))
                (fun w => (MvPolynomial.mem_homogeneousSubmodule n _).mpr (ev_isHomogeneous n w))) := by
            apply Subtype.ext; exact hdy
          rw [← ih] at hmem
          exact hmem
    have hsurj : Function.Surjective evDeg := by
      classical
      have hmon : ∀ (d : X →₀ ℕ) (hd : Finsupp.weight (1 : X → ℕ) d = n),
          ∃ z : TensorPow k (X →₀ k) n,
            tensorAlgToMvPoly k X (tensorPowToAlg k (X →₀ k) n z) = MvPolynomial.monomial d 1 := by
        clear * -
        induction n with
        | zero =>
          intro d hd
          have hd0 : d = 0 := by
            ext x
            have hle : d x ≤ Finsupp.weight (1 : X → ℕ) d := by
              rw [Finsupp.weight_apply, Finsupp.sum]
              by_cases hx : x ∈ d.support
              · have := Finset.single_le_sum (f := fun i => d i * (1 : X → ℕ) i)
                  (fun _ _ => Nat.zero_le _) hx
                simpa using this
              · simp [Finsupp.notMem_support_iff.mp hx]
            simp only [Finsupp.coe_zero, Pi.zero_apply]
            omega
          subst hd0
          refine ⟨(1 : k), ?_⟩
          rw [tensorPowToAlg_zero, map_one, map_one, MvPolynomial.monomial_zero', map_one]
        | succ n ih =>
          intro d hd
          have hne : d ≠ 0 := by
            intro h0; subst h0; simp at hd
          obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hne
          have hdx : 0 < d x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
          let d' : X →₀ ℕ := d - Finsupp.single x 1
          have hd_eq : d' + Finsupp.single x 1 = d := by
            ext y
            by_cases hy : y = x
            · subst hy; simp [d']; omega
            · simp only [d', Finsupp.add_apply, Finsupp.tsub_apply]
              rw [Finsupp.single_eq_of_ne hy]
              simp
          have hdeg' : Finsupp.weight (1 : X → ℕ) d' = n := by
            have hsum := congrArg (Finsupp.weight (1 : X → ℕ)) hd_eq
            rw [map_add, Finsupp.weight_single] at hsum
            simp at hsum
            omega
          obtain ⟨u, hu⟩ := ih d' hdeg'
          refine ⟨u ⊗ₜ[k] Finsupp.single x (1 : k), ?_⟩
          rw [tensorPowToAlg_succ_tmul, map_mul, hu, tensorAlgToMvPoly_iota_single,
            MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hd_eq]
      intro ⟨p, hp⟩
      have hhom : p.IsHomogeneous n := (MvPolynomial.mem_homogeneousSubmodule n p).mp hp
      have hp_sum : p = ∑ d ∈ p.support, p.coeff d • MvPolynomial.monomial d (1 : k) := by
        conv_lhs => rw [p.as_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have hterm : ∀ d ∈ p.support, ∃ z : TensorPow k (X →₀ k) n,
          tensorAlgToMvPoly k X (tensorPowToAlg k (X →₀ k) n z) = MvPolynomial.monomial d 1 := by
        intro d hd
        exact hmon d (hhom (MvPolynomial.mem_support_iff.mp hd))
      choose f hf using hterm
      refine ⟨∑ d ∈ p.support.attach, p.coeff d.1 • f d.1 d.2, ?_⟩
      apply Subtype.ext
      simp only [evDeg, map_sum, map_smul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      conv_rhs => rw [hp_sum, ← Finset.sum_attach p.support]
      refine Finset.sum_congr rfl fun d _ => ?_
      change p.coeff d.1 • tensorAlgToMvPoly k X (tensorPowToAlg k (X →₀ k) n (f d.1 d.2)) = _
      rw [hf d.1 d.2]
    let degEq : NicholsDeg (rackBraidMap k R) n ≃ₗ[k] MvPolynomial.homogeneousSubmodule X k n :=
      (Submodule.quotEquivOfEq _ _ hker_eq).trans (evDeg.quotKerEquivOfSurjective hsurj)
    refine ⟨⟨degEq⟩, ?_⟩
    unfold nicholsDim
    rw [degEq.finrank_eq]
    classical
    let S_n := {d : X →₀ ℕ // Finsupp.weight (1 : X → ℕ) d = n}
    have hwt_card : ∀ d : X →₀ ℕ, Multiset.card d.toMultiset = Finsupp.weight (1 : X → ℕ) d := by
      intro d
      rw [Finsupp.card_toMultiset, Finsupp.weight_apply, Finsupp.sum]
      simp [Finsupp.sum]
    have hS_equiv : S_n ≃ Sym X n :=
      { toFun := fun d => ⟨d.1.toMultiset, by rw [hwt_card]; exact d.2⟩
        invFun := fun s => ⟨s.1.toFinsupp, by
          rw [← hwt_card, Multiset.toFinsupp_toMultiset]; exact s.2⟩
        left_inv := fun d => Subtype.ext (Finsupp.toMultiset_toFinsupp d.1)
        right_inv := fun s => Subtype.ext (Multiset.toFinsupp_toMultiset s.1) }
    have : Fintype S_n := Fintype.ofEquiv (Sym X n) hS_equiv.symm
    let bFun : S_n → MvPolynomial.homogeneousSubmodule X k n := fun d =>
      ⟨MvPolynomial.monomial d.1 (1 : k),
        (MvPolynomial.mem_homogeneousSubmodule n _).mpr
          (MvPolynomial.isHomogeneous_monomial 1 (by
            change ∑ i ∈ d.1.support, d.1 i = n
            simpa [Finsupp.weight_apply, Finsupp.sum] using d.2))⟩
    have hb_li : LinearIndependent k bFun := by
      have hfull := (MvPolynomial.basisMonomials X k).linearIndependent
      have hcomp := hfull.comp (Subtype.val : S_n → (X →₀ ℕ)) Subtype.val_injective
      have hmap : (MvPolynomial.homogeneousSubmodule X k n).subtype ∘ bFun =
          (MvPolynomial.basisMonomials X k) ∘ Subtype.val := by
        funext d; rfl
      exact LinearIndependent.of_comp (MvPolynomial.homogeneousSubmodule X k n).subtype
        (by rwa [hmap])
    have hb_span : ⊤ ≤ Submodule.span k (Set.range bFun) := by
      intro ⟨p, hp⟩ _
      have hhom : p.IsHomogeneous n := (MvPolynomial.mem_homogeneousSubmodule n p).mp hp
      have hp_eq : (⟨p, hp⟩ : MvPolynomial.homogeneousSubmodule X k n) =
          ∑ d ∈ p.support.attach,
            p.coeff d.1 • bFun ⟨d.1, hhom (MvPolynomial.mem_support_iff.mp d.2)⟩ := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, bFun]
        conv_lhs => rw [p.as_sum, ← Finset.sum_attach p.support]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hp_eq]
      exact Submodule.sum_mem _ fun d _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    let b : Module.Basis S_n k (MvPolynomial.homogeneousSubmodule X k n) :=
      Module.Basis.mk hb_li hb_span
    rw [Module.finrank_eq_card_basis b, Fintype.card_congr hS_equiv, Sym.card_sym_eq_choose]
    have hcard_pos : 1 ≤ Fintype.card X := Fintype.card_pos
    have h1 : Fintype.card X + n - 1 = n + Fintype.card X - 1 := by omega
    rw [h1, ← Nat.choose_symm (by omega : n ≤ n + Fintype.card X - 1)]
    congr 1
    omega
  refine ⟨⟨algEq⟩, hdeg_all, ?_⟩
  have hfun : nicholsDim (rackBraidMap k R) =
      fun n => (n + Fintype.card X - 1).choose (Fintype.card X - 1) :=
    funext fun n => (hdeg_all n).2
  rw [hfun]
  exact gkDim_choose (Fintype.card X) Fintype.card_pos

end TrivialRack

section MainProofs

/-- Proof of Corollary 3.2: every finite non-quandle rack satisfies `dim 𝔅^n(X, 1) ≥ q(n)`
and `GKdim 𝔅(X, 1) = ∞`. -/
theorem proof_cor_3_2_nonquandle {k X : Type u} [Field k] [CharZero k] [Fintype X]
    (R : Rack X) (h : ∃ x : X, R.act x x ≠ x) :
    (∀ n : ℕ, distinctPartitions n ≤ nicholsDim (rackBraidMap k R) n) ∧
    gkDim (nicholsDim (rackBraidMap k R)) = ⊤ := by
  obtain ⟨x, hx⟩ := h
  have hiter_act : ∀ (j : ℕ) (y : X), R.act ((R.act x)^[j] x) y = R.act x y := by
    intro j
    induction j with
    | zero => intro y; rfl
    | succ j ih =>
      intro y
      rw [Function.iterate_succ_apply']
      obtain ⟨z, hz⟩ := (R.left_bijective x).2 y
      rw [← hz, ← R.self_distrib, ih]
  have hex_pos : ∃ m : ℕ, 0 < m ∧ (R.act x)^[m] x = x := by
    have hfin : ∃ i j : ℕ, i < j ∧ (R.act x)^[i] x = (R.act x)^[j] x := by
      obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (R.act x)^[n] x)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨i, j, hlt, hij⟩
      · exact ⟨j, i, hgt, hij.symm⟩
    obtain ⟨i, j, hlt, hij⟩ := hfin
    refine ⟨j - i, by omega, ?_⟩
    have hinj : Function.Injective ((R.act x)^[i]) := (R.left_bijective x).1.iterate i
    apply hinj
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
    exact hij.symm
  classical
  let d := Nat.find hex_pos
  have hd_spec : 0 < d ∧ (R.act x)^[d] x = x := Nat.find_spec hex_pos
  have hd_min : ∀ m, 0 < m → m < d → (R.act x)^[m] x ≠ x := fun m hm hlt =>
    fun heq => Nat.find_min hex_pos hlt ⟨hm, heq⟩
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    have := hd_spec.2
    rw [hd1] at this
    exact hx this
  have : NeZero d := ⟨by omega⟩
  have hmod : ∀ m : ℕ, (R.act x)^[m] x = (R.act x)^[m % d] x := by
    intro m
    have hdiv : ∀ q r : ℕ, (R.act x)^[d * q + r] x = (R.act x)^[r] x := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show d * (q + 1) + r = d + (d * q + r) by ring, Function.iterate_add_apply, ih,
          ← Function.iterate_add_apply, Nat.add_comm d r, Function.iterate_add_apply, hd_spec.2]
    conv_lhs => rw [← Nat.div_add_mod m d]
    exact hdiv (m / d) (m % d)
  let hom : (cyclicRackULift.{u} d).Hom R :=
    { toFun := fun j => (R.act x)^[j.down.val] x
      map_act := fun i j => by
        simp only [cyclicRackULift]
        rw [hiter_act, ← Function.iterate_succ_apply' (R.act x) j.down.val x]
        have hval : (j.down + 1).val = (j.down.val + 1) % d := by
          rw [ZMod.val_add, ZMod.val_one_eq_one_mod d, Nat.mod_eq_of_lt (by omega : 1 < d)]
        rw [hval, ← hmod] }
  have hhom_inj : Function.Injective hom.toFun := by
    have hlt_imp : ∀ i j : ULift.{u} (ZMod d), i.down.val < j.down.val →
        hom.toFun i ≠ hom.toFun j := by
      intro i j hlt hij
      have hdiff_pos : 0 < j.down.val - i.down.val := by omega
      have hdiff_lt : j.down.val - i.down.val < d := by have := j.down.val_lt; omega
      have hfix : (R.act x)^[j.down.val - i.down.val] x = x := by
        apply (R.left_bijective x).1.iterate i.down.val
        rw [← Function.iterate_add_apply, show i.down.val + (j.down.val - i.down.val) = j.down.val by omega]
        exact hij.symm
      exact hd_min (j.down.val - i.down.val) hdiff_pos hdiff_lt hfix
    intro i j hij
    by_contra hne
    have hval_ne : i.down.val ≠ j.down.val := fun h => hne (ULift.ext ((ZMod.val_injective d) h))
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact hlt_imp i j hlt hij
    · exact hlt_imp j i hgt hij.symm
  have hdim : ∀ n : ℕ, distinctPartitions n ≤ nicholsDim (rackBraidMap k R) n := by
    intro n
    have h1 := cyclicRackULift_nicholsDim_ge (k := k) d hd2 n
    have hbr := isBraidedMap_rack_hom (k := k) hom
    have hι : Function.Injective (Finsupp.lmapDomain k k hom.toFun) :=
      Finsupp.mapDomain_injective hhom_inj
    have h2 := (nicholsDeg_map_of_injective_braided _ _ _ hι hbr n).2 inferInstance
    exact h1.trans h2
  exact ⟨hdim, gkDim_eq_top_of_distinctPartitions_le hdim⟩

/-- Proof of Corollary 1.2: negative resolution of Andruskiewitsch's Question 25 with
both quantitative lower bounds. -/
theorem proof_cor_1_2_question_25 {k X : Type u} [Field k] [CharZero k] [Fintype X]
    (R : Rack X) (hind : R.IsIndecomposable) (hcard : 1 < Fintype.card X) :
    gkDim (nicholsDim (rackBraidMap k R)) = ⊤ ∧
    (¬ R.IsQuandle → ∀ n : ℕ, distinctPartitions n ≤ nicholsDim (rackBraidMap k R) n) ∧
    (R.IsQuandle →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in Filter.atTop,
          (1 / (2 * Real.log 2) - ε) * (Real.log (n : ℝ)) ^ 2 ≤
            Real.log (nicholsDim (rackBraidMap k R) n : ℝ)) := by
  by_cases hq : R.IsQuandle
  · obtain ⟨hequiv, a, b, hcb, hbc⟩ := proof_lem_4_1_non_2_engel R hq hind hcard
    have heng : R.act (R.act a b) (R.act a (R.act a b)) ≠ R.act a (R.act a b) :=
      mt (hequiv a b).mpr hbc
    have hthm := proof_thm_4_2_quandle_recursion (k := k) R hq a b hcb heng
    exact ⟨hthm.2.2.2.2, fun hnq => (hnq hq).elim, fun _ ε hε => (hthm.2.2.2.1 ε hε).mono fun _ h => le_trans h.1 h.2⟩
  · have hnq : ∃ x : X, R.act x x ≠ x := by
      by_contra hall
      push Not at hall
      exact hq hall
    have hcor := proof_cor_3_2_nonquandle (k := k) R hnq
    exact ⟨hcor.2, fun _ => hcor.1, fun hq' => (hq hq').elim⟩

/-- Helper for minimal decomposable subrack (Theorem 1.1 Subcase (ii)). -/
lemma decomposable_minimal_gkDim_eq_top {k X : Type u} [Field k] [CharZero k] [Fintype X]
    (R : Rack X) (hX1 : Set X) (hX2 : Set X)
    (hdisj : Disjoint hX1 hX2) (hcov : hX1 ∪ hX2 = Set.univ)
    (hinv1 : ∀ g ∈ R.Inn, ∀ x ∈ hX1, g x ∈ hX1)
    (hinv2 : ∀ g ∈ R.Inn, ∀ x ∈ hX2, g x ∈ hX2)
    (htriv1 : ∀ x ∈ hX1, ∀ y ∈ hX1, R.act x y = y)
    (htriv2 : ∀ x ∈ hX2, ∀ y ∈ hX2, R.act x y = y)
    (a : X) (ha : a ∈ hX1) (b : X) (hb : b ∈ hX2) (hab : R.act a b ≠ b) :
    gkDim (nicholsDim (rackBraidMap k R)) = ⊤ := by
  classical
  let K := AlgebraicClosure k
  let X₁' : Finset X := Finset.univ.filter fun y => ∃ g ∈ R.Inn, g a = y
  have ha_mem : a ∈ X₁' := by
    simp only [X₁', Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨1, Subgroup.one_mem _, rfl⟩
  have hX₁'_sub : ∀ x ∈ X₁', x ∈ hX1 := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := (Finset.mem_filter.mp hx).2
    exact hinv1 g hg a ha
  have hX₁'_inv : ∀ g ∈ R.Inn, ∀ x ∈ X₁', g x ∈ X₁' := by
    intro g hg x hx
    obtain ⟨h, hh, rfl⟩ := (Finset.mem_filter.mp hx).2
    simp only [X₁', Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨g * h, Subgroup.mul_mem _ hg hh, rfl⟩
  have hact_const : ∀ x ∈ X₁', ∀ z ∈ hX2, R.act x z = R.act a z := by
    have hstep_phi : ∀ (w x : X), x ∈ hX1 → ∀ z ∈ hX2, R.act (R.phi w x) z = R.act x z := by
      intro w x hx z hz
      have hmem : w ∈ hX1 ∨ w ∈ hX2 := by
        have : w ∈ hX1 ∪ hX2 := by rw [hcov]; trivial
        exact this
      rcases hmem with hw1 | hw2
      · have : R.phi w x = x := htriv1 w hw1 x hx
        rw [this]
      · have hxz : R.act x z ∈ hX2 := hinv2 (R.phi x) (Subgroup.subset_closure ⟨x, rfl⟩) z hz
        have h1 : R.act w (R.act x z) = R.act x z := htriv2 w hw2 (R.act x z) hxz
        have h2 : R.act w z = z := htriv2 w hw2 z hz
        have hsd := R.self_distrib w x z
        rw [h1, h2] at hsd
        exact hsd.symm
    have hgen : ∀ g ∈ R.Inn, ∀ x ∈ hX1, ∀ z ∈ hX2, R.act (g x) z = R.act x z := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem u hu =>
        rcases hu with ⟨w, rfl⟩
        exact hstep_phi w
      | one => intro x _ z _; rfl
      | mul g₁ g₂ hg₁ hg₂ ih₁ ih₂ =>
        intro x hx z hz
        rw [Equiv.Perm.mul_apply, ih₁ (g₂ x) (hinv1 g₂ hg₂ x hx) z hz, ih₂ x hx z hz]
      | inv g hg ih =>
        intro x hx z hz
        have hinv_mem : g⁻¹ x ∈ hX1 := hinv1 g⁻¹ (Subgroup.inv_mem _ hg) x hx
        have := ih (g⁻¹ x) hinv_mem z hz
        simpa using this.symm
    intro x hx z hz
    obtain ⟨g, hg, rfl⟩ := (Finset.mem_filter.mp hx).2
    exact hgen g hg a ha z hz
  have hex_pos : ∃ m : ℕ, 0 < m ∧ (R.act a)^[m] b = b := by
    have hfin : ∃ i j : ℕ, i < j ∧ (R.act a)^[i] b = (R.act a)^[j] b := by
      obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (R.act a)^[n] b)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨i, j, hlt, hij⟩
      · exact ⟨j, i, hgt, hij.symm⟩
    obtain ⟨i, j, hlt, hij⟩ := hfin
    refine ⟨j - i, by omega, ?_⟩
    apply (R.left_bijective a).1.iterate i
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
    exact hij.symm
  let d := Nat.find hex_pos
  have hd_spec : 0 < d ∧ (R.act a)^[d] b = b := Nat.find_spec hex_pos
  have hd_min : ∀ m, 0 < m → m < d → (R.act a)^[m] b ≠ b := fun m hm hlt =>
    fun heq => Nat.find_min hex_pos hlt ⟨hm, heq⟩
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    have := hd_spec.2; rw [hd1] at this; exact hab this
  have : NeZero d := ⟨by omega⟩
  have horb_mem : ∀ j : ℕ, (R.act a)^[j] b ∈ hX2 := by
    intro j
    induction j with
    | zero => exact hb
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hinv2 (R.phi a) (Subgroup.subset_closure ⟨a, rfl⟩) _ ih
  have horb_inj : ∀ i j : Fin d, (R.act a)^[i.1] b = (R.act a)^[j.1] b → i = j := by
    have hlt_imp : ∀ i j : Fin d, i.1 < j.1 → (R.act a)^[i.1] b ≠ (R.act a)^[j.1] b := by
      intro i j hlt hij
      have hfix : (R.act a)^[j.1 - i.1] b = b := by
        apply (R.left_bijective a).1.iterate i.1
        rw [← Function.iterate_add_apply, show i.1 + (j.1 - i.1) = j.1 by omega]
        exact hij.symm
      exact hd_min (j.1 - i.1) (by omega) (by omega) hfix
    intro i j hij
    by_contra hne
    have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hlt_imp i j hlt hij
    · exact hlt_imp j i hgt hij.symm
  obtain ⟨ζ, hζpow, hζ1, hζ0⟩ := exists_root_pow_eq_one_ne_one (K := K) hd2
  let v₀ : X →₀ K := ∑ x ∈ X₁', Finsupp.single x (1 : K)
  let v₁ : X →₀ K := ∑ j : Fin d, (ζ ^ j.1) • Finsupp.single ((R.act a)^[j.1] b) (1 : K)
  let ι : (Fin 2 →₀ K) →ₗ[K] (X →₀ K) :=
    Finsupp.lsum K fun i => LinearMap.toSpanSingleton K (X →₀ K) (if i = 0 then v₀ else v₁)
  have hι0 : ι (Finsupp.single 0 (1 : K)) = v₀ := by simp [ι]
  have hι1 : ι (Finsupp.single 1 (1 : K)) = v₁ := by simp [ι]
  have hι_inj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hw_eq : w = w 0 • Finsupp.single 0 (1 : K) + w 1 • Finsupp.single 1 (1 : K) := by
      ext i; fin_cases i <;> simp
    have hval : w 0 • v₀ + w 1 • v₁ = 0 := by
      rw [← hι0, ← hι1, ← map_smul, ← map_smul, ← map_add, ← hw_eq]; exact hw
    have ha_not2 : ∀ j : Fin d, (R.act a)^[j.1] b ≠ a := fun j heq =>
      Set.disjoint_left.mp hdisj ha (heq ▸ horb_mem j.1)
    have hb_not1 : ∀ x ∈ X₁', x ≠ b := fun x hx heq =>
      Set.disjoint_left.mp hdisj (hX₁'_sub x hx) (heq ▸ hb)
    have hw0 : w 0 = 0 := by
      have h := congrArg (fun f : X →₀ K => f a) hval
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply, v₀, v₁,
        Finsupp.finsetSum_apply, smul_eq_mul, Finsupp.single_apply] at h
      have hsum0 : ∑ x ∈ X₁', (if x = a then (1 : K) else 0) = 1 := by
        rw [Finset.sum_ite_eq', ite_eq_left_iff]; intro hna; exact (hna ha_mem).elim
      have hsum1 : ∑ j : Fin d, ζ ^ j.1 * (if (R.act a)^[j.1] b = a then (1 : K) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [ha_not2 j]
      rw [hsum0, hsum1, mul_one, mul_zero, add_zero] at h
      exact h
    have hw1 : w 1 = 0 := by
      have h := congrArg (fun f : X →₀ K => f b) hval
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply, v₀, v₁,
        Finsupp.finsetSum_apply, smul_eq_mul, Finsupp.single_apply] at h
      have hsum0 : ∑ x ∈ X₁', (if x = b then (1 : K) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [hb_not1 x hx]
      have hsum1 : ∑ j : Fin d, ζ ^ j.1 * (if (R.act a)^[j.1] b = b then (1 : K) else 0) = 1 := by
        have honly : ∀ j : Fin d, (R.act a)^[j.1] b = b ↔ j = ⟨0, by omega⟩ := fun j =>
          ⟨fun h => horb_inj j ⟨0, by omega⟩ (by simpa using h), fun h => by subst h; rfl⟩
        simp only [honly, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, pow_zero]
      rw [hsum0, hsum1, mul_zero, zero_add, mul_one] at h
      exact h
    rw [hw_eq, hw0, hw1, zero_smul, zero_smul, add_zero]
  have hbr : IsBraidedMap (diag2DBraidMap K ζ⁻¹ 1) (rackBraidMap K R) ι := by
    have hphi_v0 : ∀ y : X, rackPhiLin K R y v₀ = v₀ := by
      intro y
      simp only [v₀, map_sum, rackPhiLin_single]
      let g : Equiv.Perm X := R.phi y
      have hg : g ∈ R.Inn := Subgroup.subset_closure ⟨y, rfl⟩
      refine Finset.sum_bij (fun x _ => g x) (fun x hx => hX₁'_inv g hg x hx)
        (fun x₁ _ x₂ _ h => g.injective h) ?_ (fun _ _ => rfl)
      intro x hx
      exact ⟨g⁻¹ x, hX₁'_inv g⁻¹ (Subgroup.inv_mem _ hg) x hx, g.apply_symm_apply x⟩
    have hphi_v1_of_X1' : ∀ x ∈ X₁', rackPhiLin K R x v₁ = ζ⁻¹ • v₁ := by
      intro x hx
      simp only [v₁, map_sum, map_smul, rackPhiLin_single, Finset.smul_sum]
      have hact_j : ∀ j : Fin d, R.act x ((R.act a)^[j.1] b) = (R.act a)^[j.1 + 1] b := fun j => by
        rw [hact_const x hx _ (horb_mem j.1), Function.iterate_succ_apply']
      simp only [hact_j]
      let succFin : Fin d ≃ Fin d :=
        { toFun := fun j => if h : j.1 + 1 < d then ⟨j.1 + 1, h⟩ else ⟨0, by omega⟩
          invFun := fun j => if h : j.1 = 0 then ⟨d - 1, by omega⟩ else ⟨j.1 - 1, by omega⟩
          left_inv := fun j => by
            by_cases h : j.1 + 1 < d
            · simp [h]
            · have hj : j.1 = d - 1 := by omega
              simp [h]; ext; simp [hj]
          right_inv := fun j => by
            by_cases h : j.1 = 0
            · have hnot : ¬ (d - 1 + 1 < d) := by omega
              simp [h, hnot]; ext; simp [h]
            · have hlt : j.1 - 1 + 1 < d := by omega
              simp [h, hlt]; ext; simp; omega }
      refine Fintype.sum_equiv succFin _ _ fun j => ?_
      rw [smul_smul]
      by_cases h : j.1 + 1 < d
      · simp only [succFin, Equiv.coe_fn_mk, h, ↓reduceDIte]
        congr 1
        rw [pow_succ, mul_left_comm, inv_mul_cancel₀ hζ0, mul_one]
      · have hj : j.1 + 1 = d := by omega
        have hnotd : ¬ (d < d) := lt_irrefl d
        change (ζ ^ j.1) • Finsupp.single ((R.act a)^[j.1 + 1] b) (1 : K) =
          (ζ⁻¹ * ζ ^ (if h' : j.1 + 1 < d then (⟨j.1 + 1, h'⟩ : Fin d) else ⟨0, by omega⟩).1) •
            Finsupp.single ((R.act a)^[(if h' : j.1 + 1 < d then (⟨j.1 + 1, h'⟩ : Fin d) else ⟨0, by omega⟩).1] b) (1 : K)
        simp only [hj, hnotd, ↓reduceDIte, hd_spec.2, Function.iterate_zero_apply, pow_zero, mul_one]
        congr 1
        have : ζ ^ j.1 * ζ = ζ ^ d := by rw [← pow_succ, hj]
        rw [hζpow] at this
        exact eq_inv_of_mul_eq_one_left this
    have hphi_v1_of_X2 : ∀ y ∈ hX2, rackPhiLin K R y v₁ = v₁ := by
      intro y hy
      simp only [v₁, map_sum, map_smul, rackPhiLin_single]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [htriv2 y hy _ (horb_mem j.1)]
    have hpair : ∀ p q : Fin 2,
        (TensorProduct.map ι ι) (diag2DBraidMap K ζ⁻¹ 1
          (Finsupp.single p (1 : K) ⊗ₜ[K] Finsupp.single q (1 : K))) =
        rackBraidMap K R
          (ι (Finsupp.single p (1 : K)) ⊗ₜ[K] ι (Finsupp.single q (1 : K))) := by
      intro p q
      have hF2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases hF2 p with rfl | rfl <;> rcases hF2 q with rfl | rfl
      · rw [diag2DBraidMap_single_tmul, diagSigma, Finsupp.lsum_single,
          LinearMap.toSpanSingleton_apply]
        simp only [↓reduceIte, one_smul, TensorProduct.map_tmul, hι0]
        symm
        conv_lhs =>
          rw [show v₀ ⊗ₜ[K] v₀ = (∑ x ∈ X₁', Finsupp.single x (1 : K)) ⊗ₜ[K] v₀ from rfl,
            TensorProduct.sum_tmul]
        rw [map_sum]
        simp only [rackBraidMap_single_tmul, hphi_v0, ← TensorProduct.tmul_sum]
        rfl
      · rw [diag2DBraidMap_single_tmul, diagSigma, Finsupp.lsum_single,
          LinearMap.toSpanSingleton_apply]
        simp only [Fin.reduceEq, ↓reduceIte, one_smul, TensorProduct.map_tmul, hι0, hι1,
          map_smul, ← TensorProduct.smul_tmul']
        symm
        conv_lhs =>
          rw [show v₀ ⊗ₜ[K] v₁ = (∑ x ∈ X₁', Finsupp.single x (1 : K)) ⊗ₜ[K] v₁ from rfl,
            TensorProduct.sum_tmul]
        rw [map_sum]
        rw [Finset.sum_congr rfl fun x hx => by
          rw [rackBraidMap_single_tmul, hphi_v1_of_X1' x hx, ← TensorProduct.smul_tmul']]
        rw [← Finset.smul_sum, ← TensorProduct.tmul_sum]
      · rw [diag2DBraidMap_single_tmul, diagSigma, Finsupp.lsum_single,
          LinearMap.toSpanSingleton_apply]
        simp only [↓reduceIte, one_smul, TensorProduct.map_tmul, hι0, hι1]
        symm
        conv_lhs =>
          rw [show v₁ ⊗ₜ[K] v₀ =
            (∑ j : Fin d, (ζ ^ j.1) • Finsupp.single ((R.act a)^[j.1] b) (1 : K)) ⊗ₜ[K] v₀ from rfl,
            TensorProduct.sum_tmul]
        rw [map_sum]
        rw [Finset.sum_congr rfl fun j _ => by
          rw [← TensorProduct.smul_tmul', map_smul, rackBraidMap_single_tmul, hphi_v0,
            ← TensorProduct.tmul_smul]]
        rw [← TensorProduct.tmul_sum]
      · rw [diag2DBraidMap_single_tmul, diagSigma, Finsupp.lsum_single,
          LinearMap.toSpanSingleton_apply]
        simp only [Fin.reduceEq, ↓reduceIte, one_smul, TensorProduct.map_tmul, hι1]
        symm
        conv_lhs =>
          rw [show v₁ ⊗ₜ[K] v₁ =
            (∑ j : Fin d, (ζ ^ j.1) • Finsupp.single ((R.act a)^[j.1] b) (1 : K)) ⊗ₜ[K] v₁ from rfl,
            TensorProduct.sum_tmul]
        rw [map_sum]
        rw [Finset.sum_congr rfl fun j _ => by
          rw [← TensorProduct.smul_tmul', map_smul, rackBraidMap_single_tmul,
            hphi_v1_of_X2 _ (horb_mem j.1), ← TensorProduct.tmul_smul]]
        rw [← TensorProduct.tmul_sum]
    apply TensorProduct.ext'
    intro u w
    have hu : u = u 0 • Finsupp.single 0 (1 : K) + u 1 • Finsupp.single 1 (1 : K) := by
      ext i; fin_cases i <;> simp
    have hw : w = w 0 • Finsupp.single 0 (1 : K) + w 1 • Finsupp.single 1 (1 : K) := by
      ext i; fin_cases i <;> simp
    rw [hu, hw]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, map_add, map_smul, LinearMap.comp_apply, TensorProduct.map_tmul]
    simp only [← TensorProduct.map_tmul, hpair]
  have hdim : ∀ n : ℕ, distinctPartitions n ≤ nicholsDim (rackBraidMap k R) n := by
    intro n
    rw [← nicholsDim_rack_baseChange (K := K) R n]
    have h1 := (proof_thm_3_1_diag_2d (k := K) ζ⁻¹ 1 (inv_ne_zero hζ0)
      (fun h => hζ1 (inv_eq_one.mp h)) one_ne_zero).1 n
    have h2 := (nicholsDeg_map_of_injective_braided _ _ ι hι_inj hbr n).2 inferInstance
    exact h1.trans h2
  exact gkDim_eq_top_of_distinctPartitions_le hdim

/-- Proof of Theorem 1.1: complete 3-way dichotomy for finite racks with constant cocycle `1`. -/
theorem proof_thm_1_1_dichotomy {k X : Type u} [Field k] [CharZero k] [Fintype X] [Nonempty X]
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
      R.IsTrivial) := by
  have h32 : R.IsTrivial →
      Nonempty (NicholsAlg (rackBraidMap k R) ≃ₐ[k] MvPolynomial X k) ∧
      (∀ n : ℕ,
        Nonempty
          (NicholsDeg (rackBraidMap k R) n ≃ₗ[k] MvPolynomial.homogeneousSubmodule X k n) ∧
        nicholsDim (rackBraidMap k R) n =
          (n + Fintype.card X - 1).choose (Fintype.card X - 1)) ∧
      gkDim (nicholsDim (rackBraidMap k R)) = (Fintype.card X : EReal) :=
    trivial_rack_structure
  have h21 :
      (Nonempty (NicholsAlg (rackBraidMap k R) ≃ₐ[k] MvPolynomial X k) ∧
        (∀ n : ℕ,
          Nonempty
            (NicholsDeg (rackBraidMap k R) n ≃ₗ[k] MvPolynomial.homogeneousSubmodule X k n) ∧
          nicholsDim (rackBraidMap k R) n =
            (n + Fintype.card X - 1).choose (Fintype.card X - 1)) ∧
        gkDim (nicholsDim (rackBraidMap k R)) = (Fintype.card X : EReal)) →
      gkDim (nicholsDim (rackBraidMap k R)) < ⊤ := by
    rintro ⟨_, _, hgk⟩
    rw [hgk]
    exact EReal.coe_lt_top (Fintype.card X : ℝ)
  have h13 : gkDim (nicholsDim (rackBraidMap k R)) < ⊤ → R.IsTrivial := by
    intro hlt
    by_contra hnt
    classical
    let nonTrivSubs : Finset (Finset X) :=
      Finset.univ.filter fun S =>
        ∃ hS : R.IsSubrack (S : Set X), ¬ (R.restrict (S : Set X) hS).IsTrivial
    have huniv_sub : R.IsSubrack ((Finset.univ : Finset X) : Set X) := by
      refine ⟨⟨Classical.arbitrary X, by simp⟩, fun x _ => ?_⟩
      ext y; simp only [Finset.coe_univ, Set.mem_image, Set.mem_univ, true_and, iff_true]
      exact (R.left_bijective x).2 y
    have huniv_nt : ¬ (R.restrict ((Finset.univ : Finset X) : Set X) huniv_sub).IsTrivial := by
      intro htr
      apply hnt
      intro x y
      exact congrArg Subtype.val (htr ⟨x, by simp⟩ ⟨y, by simp⟩)
    have hne : nonTrivSubs.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, huniv_sub, huniv_nt⟩⟩
    obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image nonTrivSubs Finset.card hne
    obtain ⟨hS, hS_nt⟩ := (Finset.mem_filter.mp hS_mem).2
    let R₀ : Rack (S : Set X) := R.restrict (S : Set X) hS
    have hgk_le : gkDim (nicholsDim (rackBraidMap k R₀)) ≤
        gkDim (nicholsDim (rackBraidMap k R)) := by
      apply gkDim_mono
      · intro n
        exact ((proof_lem_2_2_functoriality).2.2 R (S : Set X) hS n).2
      · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        have h0 : 0 < nicholsDim (rackBraidMap k R₀) 0 := by
          have : Module.finrank k (NicholsDeg (rackBraidMap k R₀) 0) = 1 := by
            have hker : LinearMap.ker (quantumSym (rackBraidMap k R₀) 0) = ⊥ := by
              ext r; simp [quantumSym]
            exact ((Submodule.quotEquivOfEqBot _ hker).finrank_eq).trans (Module.finrank_self k)
          rw [nicholsDim, this]; omega
        have hle : (nicholsDim (rackBraidMap k R₀) 0 : ℝ) ≤
            ∑ n ∈ Finset.range (N + 1), (nicholsDim (rackBraidMap k R₀) n : ℝ) :=
          Finset.single_le_sum (f := fun n => (nicholsDim (rackBraidMap k R₀) n : ℝ))
            (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : 0 < N + 1))
        linarith [show (0 : ℝ) < (nicholsDim (rackBraidMap k R₀) 0 : ℝ) by exact_mod_cast h0]
    have hgk_R0 : gkDim (nicholsDim (rackBraidMap k R₀)) = ⊤ := by
      by_cases hind : R₀.IsIndecomposable
      · have hcard1 : 1 < Fintype.card (S : Set X) := by
          by_contra hle1
          apply hS_nt
          intro x y
          have hsub : Subsingleton (S : Set X) :=
            Fintype.card_le_one_iff_subsingleton.mp (by omega)
          exact Subsingleton.elim _ _
        exact (proof_cor_1_2_question_25 (k := k) R₀ hind hcard1).1
      · obtain ⟨x₀, hx₀⟩ := hS.1
        let s₀ : (S : Set X) := ⟨x₀, hx₀⟩
        let X₁ : Set (S : Set X) := {y | ∃ g ∈ R₀.Inn, g s₀ = y}
        let X₂ : Set (S : Set X) := X₁ᶜ
        have h1ne : X₁.Nonempty := ⟨s₀, 1, Subgroup.one_mem _, rfl⟩
        have h2ne : X₂.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          apply hind
          refine ⟨⟨s₀⟩, fun x y => ?_⟩
          have hx1 : x ∈ X₁ := by
            by_contra h; exact Set.eq_empty_iff_forall_notMem.mp hemp x h
          have hy1 : y ∈ X₁ := by
            by_contra h; exact Set.eq_empty_iff_forall_notMem.mp hemp y h
          obtain ⟨gx, hgx, rfl⟩ := hx1
          obtain ⟨gy, hgy, rfl⟩ := hy1
          exact ⟨gy * gx⁻¹, Subgroup.mul_mem _ hgy (Subgroup.inv_mem _ hgx), by simp⟩
        have hinv1 : ∀ g ∈ R₀.Inn, ∀ x ∈ X₁, g x ∈ X₁ := by
          intro g hg x hx
          obtain ⟨h, hh, rfl⟩ := hx
          exact ⟨g * h, Subgroup.mul_mem _ hg hh, rfl⟩
        have hinv2 : ∀ g ∈ R₀.Inn, ∀ x ∈ X₂, g x ∈ X₂ := by
          intro g hg x hx hmem
          have h1 := hinv1 g⁻¹ (Subgroup.inv_mem _ hg) (g x) hmem
          have hinv_id : g⁻¹ (g x) = x := g.symm_apply_apply x
          rw [hinv_id] at h1
          exact hx h1
        have htriv_of_proper : ∀ (U : Set (S : Set X)), U.Nonempty → (∃ w, w ∉ U) →
            (∀ g ∈ R₀.Inn, ∀ x ∈ U, g x ∈ U) → ∀ x ∈ U, ∀ y ∈ U, R₀.act x y = y := by
          intro U hUne ⟨w, hw⟩ hUinv
          let Ufin : Finset X := S.filter fun a => ∃ ha : a ∈ (S : Set X), (⟨a, ha⟩ : (S : Set X)) ∈ U
          have hUsub : R.IsSubrack (Ufin : Set X) := by
            refine ⟨?_, fun a ha => ?_⟩
            · obtain ⟨⟨u, huS⟩, huU⟩ := hUne
              have huS' : u ∈ S := huS
              exact ⟨u, by simp [Ufin, huS', huU]⟩
            · have haS : a ∈ (S : Set X) := (Finset.mem_filter.mp ha).1
              obtain ⟨_, haU⟩ := (Finset.mem_filter.mp ha).2
              ext b
              simp only [Set.mem_image, Finset.mem_coe, Ufin, Finset.mem_filter]
              constructor
              · rintro ⟨c, ⟨hcS, _, hcU⟩, rfl⟩
                have hmem : R₀.phi ⟨a, haS⟩ ⟨c, hcS⟩ ∈ U :=
                  hUinv _ (Subgroup.subset_closure ⟨⟨a, haS⟩, rfl⟩) _ hcU
                refine ⟨(R₀.phi ⟨a, haS⟩ ⟨c, hcS⟩).2, (R₀.phi ⟨a, haS⟩ ⟨c, hcS⟩).2, hmem⟩
              · rintro ⟨hbS, _, hbU⟩
                let c := (R₀.phi ⟨a, haS⟩)⁻¹ ⟨b, hbS⟩
                have hcU : c ∈ U :=
                  hUinv _ (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨⟨a, haS⟩, rfl⟩)) _ hbU
                refine ⟨c.1, ⟨c.2, c.2, hcU⟩, ?_⟩
                exact congrArg Subtype.val ((R₀.phi ⟨a, haS⟩).apply_symm_apply ⟨b, hbS⟩)
          have hcard_lt : Ufin.card < S.card := by
            refine Finset.card_lt_card ⟨Finset.filter_subset _ S, ?_⟩
            intro hsub
            have hwmem : w.1 ∈ Ufin := hsub w.2
            obtain ⟨_, hwU⟩ := (Finset.mem_filter.mp hwmem).2
            exact hw hwU
          have hUtriv : (R.restrict (Ufin : Set X) hUsub).IsTrivial := by
            by_contra hUnt
            have hmem : Ufin ∈ nonTrivSubs :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUsub, hUnt⟩
            exact not_lt_of_ge (hS_min Ufin hmem) hcard_lt
          intro x hx y hy
          have hx' : x.1 ∈ (Ufin : Set X) := by simp [Ufin, hx]
          have hy' : y.1 ∈ (Ufin : Set X) := by simp [Ufin, hy]
          apply Subtype.ext
          have h := hUtriv ⟨x.1, hx'⟩ ⟨y.1, hy'⟩
          exact congrArg (fun z : (Ufin : Set X) => z.1) h
        have htriv1 := htriv_of_proper X₁ h1ne ⟨h2ne.some, h2ne.some_mem⟩ hinv1
        have htriv2 := htriv_of_proper X₂ h2ne ⟨h1ne.some, fun h => h h1ne.some_mem⟩ hinv2
        have hex_pair : ∃ a b : (S : Set X), R₀.act a b ≠ b := by
          by_contra hall; push Not at hall; exact hS_nt hall
        obtain ⟨a, b, hab⟩ := hex_pair
        by_cases ha1 : a ∈ X₁
        · have hb2 : b ∈ X₂ := fun hb1 => hab (htriv1 a ha1 b hb1)
          exact decomposable_minimal_gkDim_eq_top R₀ X₁ X₂ disjoint_compl_right
            (Set.union_compl_self X₁) hinv1 hinv2 htriv1 htriv2 a ha1 b hb2 hab
        · have ha2 : a ∈ X₂ := ha1
          have hb1 : b ∈ X₁ := by
            by_contra hb2; exact hab (htriv2 a ha2 b hb2)
          exact decomposable_minimal_gkDim_eq_top R₀ X₂ X₁ disjoint_compl_left
            (Set.compl_union_self X₁) hinv2 hinv1 htriv2 htriv1 a ha2 b hb1 hab
    rw [hgk_R0] at hgk_le
    exact (not_lt_of_ge hgk_le) hlt
  exact ⟨⟨fun h => h32 (h13 h), h21⟩, ⟨fun h => h13 (h21 h), h32⟩⟩

/-- Proof of Corollary 6.2: extension to arbitrary (possibly infinite) racks containing a
finite non-trivial subrack `X_0 ⊆ X`. -/
theorem proof_cor_6_2_infinite_racks {k X : Type u} [Field k] [CharZero k]
    (R : Rack X) (S : Set X) (hS : R.IsSubrack S) (hfin : S.Finite)
    (hnt : ¬ (R.restrict S hS).IsTrivial) :
    (∀ n : ℕ,
      ∃ f : NicholsDeg (rackBraidMap k (R.restrict S hS)) n →ₗ[k]
        NicholsDeg (rackBraidMap k R) n, Function.Injective f) ∧
    gkDim (nicholsDim (rackBraidMap k (R.restrict S hS))) = ⊤ := by
  refine ⟨fun n => ((proof_lem_2_2_functoriality).2.2 R S hS n).1, ?_⟩
  have : Fintype S := hfin.fintype
  have : Nonempty S := ⟨⟨hS.1.some, hS.1.some_mem⟩⟩
  have hdich := proof_thm_1_1_dichotomy (k := k) (R.restrict S hS)
  have hnot_lt : ¬ gkDim (nicholsDim (rackBraidMap k (R.restrict S hS))) < ⊤ :=
    fun hlt => hnt (hdich.2.mp (hdich.1.mp hlt))
  exact eq_top_iff.mpr (le_of_not_gt hnot_lt)

end MainProofs

end Nichols072
