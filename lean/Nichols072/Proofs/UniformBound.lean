/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Nichols072.Proofs.Diag2DAndDichotomy
import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

namespace Nichols072

universe u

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
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2
      _ = 1 := Real.log_exp 1
  have h1 : (D : ℝ) * Real.log 2 ≤
      Real.log (n : ℝ) - Real.sqrt (Real.log (n : ℝ)) * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right hD_le hlog2_pos.le
    rw [sub_mul, div_mul_cancel₀ _ hlog2_pos.ne'] at h
    exact h
  have hexp_le : ((D : ℝ) + 3) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [add_mul]
    linarith
  have hpow_le : (2 : ℝ) ^ (D + 3) ≤ (n : ℝ) := by
    have hlog_pow : Real.log ((2 : ℝ) ^ (D + 3)) = ((D : ℝ) + 3) * Real.log 2 := by
      rw [Real.log_pow]
      push_cast
      rfl
    calc (2 : ℝ) ^ (D + 3)
        = Real.exp (Real.log ((2 : ℝ) ^ (D + 3))) := (Real.exp_log (by positivity)).symm
      _ = Real.exp (((D : ℝ) + 3) * Real.log 2) := by rw [hlog_pow]
      _ ≤ Real.exp (Real.log (n : ℝ)) := Real.exp_le_exp.mpr hexp_le
      _ = (n : ℝ) := Real.exp_log hn_pos
  have hq_nat : quandleShift D ≤ 4 * 2 ^ D := by
    unfold quandleShift
    exact Nat.mul_le_mul_left 4 (Nat.sub_le (2 ^ D) 1)
  have hq_real : (quandleShift D : ℝ) ≤ 4 * (2 : ℝ) ^ D := by
    have h : (quandleShift D : ℝ) ≤ ((4 * 2 ^ D : ℕ) : ℝ) := Nat.cast_le.mpr hq_nat
    push_cast at h
    exact h
  have hpow_eq : (2 : ℝ) ^ (D + 3) = 8 * (2 : ℝ) ^ D := by
    rw [pow_add]
    ring
  linarith

private lemma log_bound_from_poly_uniform :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (d : ℕ → ℕ),
      (∀ D n : ℕ,
        (max ((n : ℝ) - (quandleShift D : ℝ)) 0) ^ D /
            ((D.factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2)) ≤ (d n : ℝ)) →
      ∀ n : ℕ, N ≤ n →
        (1 / (2 * Real.log 2) - ε) * (Real.log (n : ℝ)) ^ 2 ≤ Real.log (d n : ℝ) := by
  intro ε hε
  let L : ℝ := Real.log 2
  have hL_pos : 0 < L := Real.log_pos (by norm_num)
  have hL_le_one : L ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc L = Real.log 2 := rfl
      _ ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2
      _ = 1 := Real.log_exp 1
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  let C : ℝ := 2 * L + 2 + 2 / (L * Real.sqrt L)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  let X0 : ℝ := max (max 16 ((3 / L) ^ 2)) ((C / ε) ^ 2 + 1)
  let N0 : ℕ := Nat.ceil (Real.exp X0) + 2
  refine ⟨N0, fun d hpoly n hn => ?_⟩
  have hn_ge_real : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hexp_le_ceil : Real.exp X0 ≤ (Nat.ceil (Real.exp X0) : ℝ) := Nat.le_ceil (Real.exp X0)
  have hN0_cast : (N0 : ℝ) = (Nat.ceil (Real.exp X0) : ℝ) + 2 := by
    dsimp only [N0]
    push_cast
    rfl
  have hexp_le_n : Real.exp X0 ≤ (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos X0) hexp_le_n
  let X : ℝ := Real.log (n : ℝ)
  have hX0_le_X : X0 ≤ X := by
    calc X0 = Real.log (Real.exp X0) := (Real.log_exp X0).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos X0) hexp_le_n
  have h16_le_X : 16 ≤ X := by
    dsimp only [X0] at hX0_le_X
    exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX0_le_X
  have h3L_sq_le_X : (3 / L) ^ 2 ≤ X := by
    dsimp only [X0] at hX0_le_X
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX0_le_X
  have hCeps_sq_le_X : (C / ε) ^ 2 ≤ X := by
    dsimp only [X0] at hX0_le_X
    have h : (C / ε) ^ 2 + 1 ≤ X := le_trans (le_max_right _ _) hX0_le_X
    linarith
  have hX_pos : 0 < X := by linarith
  have hsqrtX_ge_4 : 4 ≤ Real.sqrt X := by
    calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm
      _ ≤ Real.sqrt X := Real.sqrt_le_sqrt (by linarith)
  have h3_le : 3 ≤ Real.sqrt X * L := by
    have h1 : 3 / L ≤ Real.sqrt X := by
      calc 3 / L = Real.sqrt ((3 / L) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt X := Real.sqrt_le_sqrt h3L_sq_le_X
    have h2 : (3 / L) * L ≤ Real.sqrt X * L := mul_le_mul_of_nonneg_right h1 hL_pos.le
    rwa [div_mul_cancel₀ _ hL_pos.ne'] at h2
  have hC_le : C ≤ ε * Real.sqrt X := by
    have h1 : C / ε ≤ Real.sqrt X := by
      calc C / ε = Real.sqrt ((C / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt X := Real.sqrt_le_sqrt hCeps_sq_le_X
    have h2 : ε * (C / ε) ≤ ε * Real.sqrt X := mul_le_mul_of_nonneg_left h1 hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at h2
  have hsqrtX_le_quarter : Real.sqrt X ≤ X / 4 := by
    have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX_pos.le
    have h4 : 4 * Real.sqrt X ≤ Real.sqrt X * Real.sqrt X :=
      mul_le_mul_of_nonneg_right hsqrtX_ge_4 (Real.sqrt_nonneg X)
    linarith
  have hX_le_div : X ≤ X / L := by
    have h1 : X * L ≤ X * 1 := mul_le_mul_of_nonneg_left hL_le_one hX_pos.le
    exact (le_div_iff₀ hL_pos).mpr (by linarith)
  have htarget_ge : 12 ≤ X / L - Real.sqrt X := by linarith
  let D : ℕ := Nat.floor (X / L - Real.sqrt X)
  have hD_le : (D : ℝ) ≤ X / L - Real.sqrt X := Nat.floor_le (by linarith)
  have hD_gt : X / L - Real.sqrt X < (D : ℝ) + 1 := Nat.lt_floor_add_one (X / L - Real.sqrt X)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hD_le_div : (D : ℝ) ≤ X / L := by linarith [Real.sqrt_nonneg X]
  have hq_le : (quandleShift D : ℝ) ≤ (n : ℝ) / 2 :=
    quandleShift_le_half_n hn_pos hD_le h3_le
  have hhalf_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hnum_base_le : (n : ℝ) / 2 ≤ max ((n : ℝ) - (quandleShift D : ℝ)) 0 :=
    le_trans (by linarith) (le_max_left _ _)
  have hnum_le : ((n : ℝ) / 2) ^ D ≤ (max ((n : ℝ) - (quandleShift D : ℝ)) 0) ^ D :=
    pow_le_pow_left₀ hhalf_pos.le hnum_base_le D
  have hfact_le : (D.factorial : ℝ) ≤ (D : ℝ) ^ D := by
    exact_mod_cast factorial_le_pow_self D
  have hfact_pos : (0 : ℝ) < (D.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos D)
  have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ (D * (D + 1) / 2) := by positivity
  have hpowD_pos : (0 : ℝ) < (D : ℝ) ^ D := pow_pos hD_pos D
  have hdenom1_pos : (0 : ℝ) < (D.factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2) :=
    mul_pos hfact_pos hpow2_pos
  have hdenom2_pos : (0 : ℝ) < (D : ℝ) ^ D * (2 : ℝ) ^ (D * (D + 1) / 2) :=
    mul_pos hpowD_pos hpow2_pos
  have hdenom_le :
      (D.factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2) ≤
        (D : ℝ) ^ D * (2 : ℝ) ^ (D * (D + 1) / 2) :=
    mul_le_mul_of_nonneg_right hfact_le hpow2_pos.le
  let lhs : ℝ := ((n : ℝ) / 2) ^ D / ((D : ℝ) ^ D * (2 : ℝ) ^ (D * (D + 1) / 2))
  have hlhs_pos : 0 < lhs := div_pos (pow_pos hhalf_pos D) hdenom2_pos
  have h_frac :
      lhs ≤ (max ((n : ℝ) - (quandleShift D : ℝ)) 0) ^ D /
        ((D.factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2)) := by
    dsimp only [lhs]
    rw [div_le_div_iff₀ hdenom2_pos hdenom1_pos]
    exact mul_le_mul hnum_le hdenom_le hdenom1_pos.le (pow_nonneg (le_max_right _ _) D)
  have hlhs_le_dn : lhs ≤ (d n : ℝ) := le_trans h_frac (hpoly D n)
  have hlog_le : Real.log lhs ≤ Real.log (d n : ℝ) := Real.log_le_log hlhs_pos hlhs_le_dn
  have hlog_lhs_eq :
      Real.log lhs =
        (D : ℝ) * (X - L) - (D : ℝ) * Real.log (D : ℝ) -
          ((D * (D + 1) / 2 : ℕ) : ℝ) * L := by
    dsimp only [lhs, X, L]
    rw [Real.log_div (pow_pos hhalf_pos D).ne' hdenom2_pos.ne',
      Real.log_pow, Real.log_div hn_pos.ne' (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_mul hpowD_pos.ne' hpow2_pos.ne',
      Real.log_pow, Real.log_pow]
    ring
  have htri : ((D * (D + 1) / 2 : ℕ) : ℝ) ≤ (D : ℝ) * ((D : ℝ) + 1) / 2 := by
    have h : ((2 * (D * (D + 1) / 2) : ℕ) : ℝ) ≤ ((D * (D + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.mul_div_le (D * (D + 1)) 2)
    push_cast at h
    linarith
  have htri_mul : ((D * (D + 1) / 2 : ℕ) : ℝ) * L ≤ ((D : ℝ) * ((D : ℝ) + 1) / 2) * L :=
    mul_le_mul_of_nonneg_right htri hL_pos.le
  have hlog_lhs_ge :
      (D : ℝ) * X - (L / 2) * (D : ℝ) ^ 2 - (3 / 2) * L * (D : ℝ) -
        (D : ℝ) * Real.log (D : ℝ) ≤ Real.log lhs := by
    have hring :
        (D : ℝ) * (X - L) - (D : ℝ) * Real.log (D : ℝ) -
          ((D : ℝ) * ((D : ℝ) + 1) / 2) * L =
        (D : ℝ) * X - (L / 2) * (D : ℝ) ^ 2 - (3 / 2) * L * (D : ℝ) -
          (D : ℝ) * Real.log (D : ℝ) := by ring
    linarith [hlog_lhs_eq, htri_mul, hring]
  have hquad :
      (D : ℝ) * X - (L / 2) * (D : ℝ) ^ 2 =
        (1 / (2 * L)) * X ^ 2 - (L / 2) * (X / L - (D : ℝ)) ^ 2 := by
    have hmul :
        2 * L * ((D : ℝ) * X - (L / 2) * (D : ℝ) ^ 2) =
          2 * L * ((1 / (2 * L)) * X ^ 2 - (L / 2) * (X / L - (D : ℝ)) ^ 2) := by
      calc 2 * L * ((D : ℝ) * X - (L / 2) * (D : ℝ) ^ 2)
          = X ^ 2 - (X - L * (D : ℝ)) ^ 2 := by ring
        _ = (2 * L) * ((1 / (2 * L)) * X ^ 2) - (L * (X / L) - L * (D : ℝ)) ^ 2 := by
            rw [← mul_assoc, mul_div_cancel₀ (1 : ℝ) (by positivity : (2 * L : ℝ) ≠ 0), one_mul,
              mul_div_cancel₀ X hL_pos.ne']
        _ = 2 * L * ((1 / (2 * L)) * X ^ 2 - (L / 2) * (X / L - (D : ℝ)) ^ 2) := by ring
    exact mul_left_cancel₀ (by positivity : (2 * L : ℝ) ≠ 0) hmul
  have hterm1 : (L / 2) * (X / L - (D : ℝ)) ^ 2 ≤ (2 * L) * X * Real.sqrt X := by
    have hdiff_nonneg : 0 ≤ X / L - (D : ℝ) := by linarith [hD_le, Real.sqrt_nonneg X]
    have hdiff_le : X / L - (D : ℝ) ≤ 2 * Real.sqrt X := by linarith [hD_gt, hsqrtX_ge_4]
    have hsq_le : (X / L - (D : ℝ)) ^ 2 ≤ 4 * X := by
      calc (X / L - (D : ℝ)) ^ 2
          ≤ (2 * Real.sqrt X) ^ 2 := pow_le_pow_left₀ hdiff_nonneg hdiff_le 2
        _ = 4 * Real.sqrt X ^ 2 := by ring
        _ = 4 * X := by rw [Real.sq_sqrt hX_pos.le]
    have h1 : (L / 2) * (X / L - (D : ℝ)) ^ 2 ≤ 2 * L * X := by
      calc (L / 2) * (X / L - (D : ℝ)) ^ 2
          ≤ (L / 2) * (4 * X) := mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = 2 * L * X := by ring
    have h2 : 2 * L * X ≤ (2 * L) * X * Real.sqrt X := by
      calc 2 * L * X
          = (2 * L * X) * 1 := (mul_one _).symm
        _ ≤ (2 * L * X) * Real.sqrt X :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (2 * L) * X * Real.sqrt X := by ring
    exact le_trans h1 h2
  have hterm2 : (3 / 2) * L * (D : ℝ) ≤ 2 * X * Real.sqrt X := by
    have hLD : L * (D : ℝ) ≤ X := by
      have h1 : L * (D : ℝ) ≤ L * (X / L) := mul_le_mul_of_nonneg_left hD_le_div hL_pos.le
      rwa [mul_div_cancel₀ X hL_pos.ne'] at h1
    have h1 : (3 / 2) * L * (D : ℝ) ≤ 2 * X := by
      have hassoc : (3 / 2) * L * (D : ℝ) = (3 / 2) * (L * (D : ℝ)) := by ring
      linarith
    have h2 : 2 * X ≤ 2 * X * Real.sqrt X := by
      calc 2 * X
          = (2 * X) * 1 := (mul_one _).symm
        _ ≤ (2 * X) * Real.sqrt X :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * X * Real.sqrt X := by ring
    exact le_trans h1 h2
  have hlogD_le : Real.log (D : ℝ) ≤ 2 * Real.sqrt (D : ℝ) := by
    have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt hD_pos.le
    have hs_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
    have h1 : Real.log (D : ℝ) = 2 * Real.log (Real.sqrt (D : ℝ)) := by
      calc Real.log (D : ℝ)
          = Real.log (Real.sqrt (D : ℝ) ^ 2) := congrArg Real.log hsq.symm
        _ = 2 * Real.log (Real.sqrt (D : ℝ)) := by
            rw [Real.log_pow]
            push_cast
            rfl
    have h2 : Real.log (Real.sqrt (D : ℝ)) + 1 ≤ Real.sqrt (D : ℝ) := by
      calc Real.log (Real.sqrt (D : ℝ)) + 1
          ≤ Real.exp (Real.log (Real.sqrt (D : ℝ))) := Real.add_one_le_exp _
        _ = Real.sqrt (D : ℝ) := Real.exp_log hs_pos
    linarith
  have hterm3 : (D : ℝ) * Real.log (D : ℝ) ≤ (2 / (L * Real.sqrt L)) * X * Real.sqrt X := by
    have h1 : (D : ℝ) * Real.log (D : ℝ) ≤ (D : ℝ) * (2 * Real.sqrt (D : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogD_le hD_pos.le
    have h2 : Real.sqrt (D : ℝ) ≤ Real.sqrt X / Real.sqrt L := by
      calc Real.sqrt (D : ℝ)
          ≤ Real.sqrt (X / L) := Real.sqrt_le_sqrt hD_le_div
        _ = Real.sqrt X / Real.sqrt L := Real.sqrt_div hX_pos.le L
    have h3 : (D : ℝ) * (2 * Real.sqrt (D : ℝ)) ≤
        (X / L) * (2 * (Real.sqrt X / Real.sqrt L)) :=
      mul_le_mul hD_le_div (mul_le_mul_of_nonneg_left h2 (by norm_num))
        (by positivity) (by positivity)
    have h4 : (X / L) * (2 * (Real.sqrt X / Real.sqrt L)) =
        (2 / (L * Real.sqrt L)) * X * Real.sqrt X := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    linarith
  have hC_expand :
      C * X * Real.sqrt X =
        (2 * L) * X * Real.sqrt X + 2 * X * Real.sqrt X +
          (2 / (L * Real.sqrt L)) * X * Real.sqrt X := by
    dsimp only [C]
    ring
  have herr_le : C * X * Real.sqrt X ≤ ε * X ^ 2 := by
    calc C * X * Real.sqrt X
        = C * (X * Real.sqrt X) := by ring
      _ ≤ (ε * Real.sqrt X) * (X * Real.sqrt X) :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ = ε * X * Real.sqrt X ^ 2 := by ring
      _ = ε * X * X := by rw [Real.sq_sqrt hX_pos.le]
      _ = ε * X ^ 2 := by ring
  have hfinal : (1 / (2 * L) - ε) * X ^ 2 ≤ Real.log lhs := by
    rw [sub_mul]
    linarith [hlog_lhs_ge, hquad, hterm1, hterm2, hterm3, hC_expand, herr_le]
  exact le_trans hfinal hlog_le

/-- **Corollary 1.2, part 2, uniform form.** For every `ε > 0` there is one `N` such that
`log dim 𝔅^n(X, 1) ≥ (1/(2 log 2) - ε) (log n)^2` for all `n ≥ N`, all finite indecomposable
quandles `X` with `|X| > 1` and all fields `k` of characteristic `0`. So the `o(1)` of the paper
depends neither on `|X|` nor on the orders of the maps `φ_x`. -/
theorem proof_cor_1_2_uniform :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ {k X : Type u} [Field k] [CharZero k] [Fintype X] (R : Rack X),
      R.IsQuandle → R.IsIndecomposable → 1 < Fintype.card X → ∀ n : ℕ, N ≤ n →
        (1 / (2 * Real.log 2) - ε) * (Real.log (n : ℝ)) ^ 2 ≤
          Real.log (nicholsDim (rackBraidMap k R) n : ℝ) := by
  intro ε hε
  obtain ⟨N, hN⟩ := log_bound_from_poly_uniform ε hε
  refine ⟨N, ?_⟩
  intro k X _ _ _ R hq hind hcard n hn
  obtain ⟨hequiv, a, b, hcb, hbc⟩ := proof_lem_4_1_non_2_engel R hq hind hcard
  have heng : R.act (R.act a b) (R.act a (R.act a b)) ≠ R.act a (R.act a b) :=
    fun h => hbc ((hequiv a b).mpr h)
  have hpoly := (proof_thm_4_2_quandle_recursion (k := k) R hq a b hcb heng).2.2.1
  have hpoly_dim : ∀ D m : ℕ,
      (max ((m : ℝ) - (quandleShift D : ℝ)) 0) ^ D /
          ((D.factorial : ℝ) * (2 : ℝ) ^ (D * (D + 1) / 2)) ≤
        (nicholsDim (rackBraidMap k R) m : ℝ) := fun D m =>
    le_trans (hpoly D m)
      (Nat.cast_le.mpr (wordSubspaceDim_le_nicholsDim (k := k) R (R.act a b) m))
  exact hN (nicholsDim (rackBraidMap k R)) hpoly_dim n hn

end Nichols072
