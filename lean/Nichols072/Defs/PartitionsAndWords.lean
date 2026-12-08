/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Nichols072.Defs.BraidedNichols

@[expose] public section

open scoped TensorProduct

namespace Nichols072

universe u

/-- Number `q(n)` of partitions of `n` into distinct positive integers. -/
def distinctPartitions (n : ℕ) : ℕ :=
  (Nat.Partition.distincts n).card

/-- Recursive shift `A_D = 4(2^D - 1) = 2^{D+2} - 4` in Theorem 4.2 (`A_0 = 0`, `A_{D+1} = 2 A_D + 4`). -/
def quandleShift (D : ℕ) : ℕ :=
  4 * (2 ^ D - 1)

/-- Strip all occurrences of `c` from a word while twisting each non-`c` letter by
`φ_c^acc`, where `acc` counts the occurrences of `c` to its left (Lemma 2.3(3)). -/
def quandleStripAux {X : Type*} (R : Rack X) [DecidableEq X] (c : X) : ℕ → List X → List X
  | _, [] => []
  | acc, x :: xs =>
    if x = c then quandleStripAux R c (acc + 1) xs
    else ((R.act c)^[acc] x) :: quandleStripAux R c acc xs

/-- Result of stripping all copies of `c` from `w` with left-to-right `φ_c`-twisting. -/
def quandleStrip {X : Type*} (R : Rack X) [DecidableEq X] (c : X) (w : List X) : List X :=
  quandleStripAux R c 0 w

/-- The subspace `V_n = span_k {π(w) : w ∈ (Y \ {c})^n} ⊆ 𝔅^n(Y, 1)` in Theorem 4.2. -/
noncomputable def wordSubspace (k : Type u) [Field k] {X : Type u} (R : Rack X) (c : X) (n : ℕ) :
    Submodule k (NicholsDeg (rackBraidMap k R) n) :=
  Submodule.span k
    {v | ∃ w : Fin n → X, (∀ i, w i ≠ c) ∧ v = nicholsProj (rackBraidMap k R) n (wordTensor k w)}

/-- Dimension `g(n) = dim_k V_n` in Theorem 4.2. -/
noncomputable def wordSubspaceDim (k : Type u) [Field k] {X : Type u} (R : Rack X) (c : X) (n : ℕ) :
    ℕ :=
  Module.finrank k (wordSubspace k R c n)

/-- Basis 4-tensor `a ⊗ b ⊗ c ⊗ d ∈ T^4(k 𝔻_3)` for Proposition 6.3. -/
noncomputable def deg4Word (k : Type) [Field k] (a b c d : ZMod 3) :
    TensorPow k (ZMod 3 →₀ k) 4 :=
  (((((1 : k) ⊗ₜ[k] Finsupp.single a (1 : k)) ⊗ₜ[k] Finsupp.single b (1 : k)) ⊗ₜ[k]
    Finsupp.single c (1 : k)) ⊗ₜ[k] Finsupp.single d (1 : k))

/-- `𝔖_3`-anti-invariant vector `E_pat = ∑_{σ ∈ 𝔖_3} sgn(σ) pat(σ 0, σ 1, σ 2)` in `T^4(k 𝔻_3)`. -/
noncomputable def deg4AntiSym (k : Type) [Field k]
    (pat : ZMod 3 → ZMod 3 → ZMod 3 → TensorPow k (ZMod 3 →₀ k) 4) :
    TensorPow k (ZMod 3 →₀ k) 4 :=
  ∑ σ : Equiv.Perm (ZMod 3), ((Equiv.Perm.sign σ : ℤ) : k) • pat (σ 0) (σ 1) (σ 2)

/-- First explicit degree-4 relation `R_1 = E_{abba} - E_{abac} - E_{abcb}` on `𝔻_3`. -/
noncomputable def d3Rel1 (k : Type) [Field k] : TensorPow k (ZMod 3 →₀ k) 4 :=
  deg4AntiSym k (fun a b _ => deg4Word k a b b a) -
  deg4AntiSym k (fun a b c => deg4Word k a b a c) -
  deg4AntiSym k (fun a b c => deg4Word k a b c b)

/-- Second explicit degree-4 relation `R_2 = -E_{aabb} - 2 E_{abba} + 4 E_{abcb}` on `𝔻_3`. -/
noncomputable def d3Rel2 (k : Type) [Field k] : TensorPow k (ZMod 3 →₀ k) 4 :=
  -deg4AntiSym k (fun a b _ => deg4Word k a a b b) -
  (2 : k) • deg4AntiSym k (fun a b _ => deg4Word k a b b a) +
  (4 : k) • deg4AntiSym k (fun a b c => deg4Word k a b c b)

end Nichols072
