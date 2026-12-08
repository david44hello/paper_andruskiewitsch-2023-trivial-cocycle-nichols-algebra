/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

namespace Nichols072

/-- A rack is a set `X` equipped with a left self-distributive binary operation `act`
whose left multiplications `y ↦ act x y` are all bijective (Definition 2.1). -/
structure Rack (X : Type*) where
  act : X → X → X
  left_bijective : ∀ x : X, Function.Bijective (act x)
  self_distrib : ∀ x y z : X, act x (act y z) = act (act x y) (act x z)

namespace Rack

variable {X Y : Type*}

/-- Left multiplication by `x` as a permutation `φ_x ∈ Sym(X)`. -/
noncomputable def phi (R : Rack X) (x : X) : Equiv.Perm X :=
  Equiv.ofBijective (R.act x) (R.left_bijective x)

/-- The inner group `Inn(X) = ⟨φ_x : x ∈ X⟩ ≤ Sym(X)`. -/
noncomputable def Inn (R : Rack X) : Subgroup (Equiv.Perm X) :=
  Subgroup.closure (Set.range R.phi)

/-- A rack is trivial (abelian) if `x ▷ y = y` for all `x, y ∈ X`. -/
def IsTrivial (R : Rack X) : Prop :=
  ∀ x y : X, R.act x y = y

/-- A rack is a quandle if `x ▷ x = x` for all `x ∈ X`. -/
def IsQuandle (R : Rack X) : Prop :=
  ∀ x : X, R.act x x = x

/-- A rack is faithful if `x ↦ φ_x` is injective. -/
def IsFaithful (R : Rack X) : Prop :=
  Function.Injective R.phi

/-- A rack is indecomposable if it is nonempty and `Inn(X)` acts transitively on `X`. -/
def IsIndecomposable (R : Rack X) : Prop :=
  Nonempty X ∧ ∀ x y : X, ∃ g ∈ R.Inn, g x = y

/-- A subrack is a nonempty subset `S ⊆ X` satisfying `x ▷ S = S` for all `x ∈ S`. -/
def IsSubrack (R : Rack X) (S : Set X) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, R.act x '' S = S

/-- A rack morphism `f : X → Y` satisfies `f (x ▷ y) = f x ▷ f y`. -/
structure Hom (R : Rack X) (S : Rack Y) where
  toFun : X → Y
  map_act : ∀ x y : X, toFun (R.act x y) = S.act (toFun x) (toFun y)

/-- Restriction of a rack structure `R` to a subrack `S ⊆ X`. -/
def restrict (R : Rack X) (S : Set X) (hS : R.IsSubrack S) : Rack S where
  act x y := ⟨R.act x.1 y.1, (Set.ext_iff.mp (hS.2 x.1 x.2) (R.act x.1 y.1)).mp ⟨y.1, y.2, rfl⟩⟩
  left_bijective x :=
    ⟨fun _ _ h => Subtype.ext ((R.left_bijective x.1).1 (congrArg Subtype.val h)),
     fun z =>
       let hz : z.1 ∈ R.act x.1 '' S := (Set.ext_iff.mp (hS.2 x.1 x.2) z.1).mpr z.2
       let ⟨y, hy, hyz⟩ := hz
       ⟨⟨y, hy⟩, Subtype.ext hyz⟩⟩
  self_distrib x y z := Subtype.ext (R.self_distrib x.1 y.1 z.1)

end Rack

/-- The trivial rack on `X`: `x ▷ y = y`. -/
def trivialRack (X : Type*) : Rack X where
  act _ y := y
  left_bijective _ := Function.bijective_id
  self_distrib _ _ _ := rfl

/-- The cyclic permutation rack `C_d = (ℤ/dℤ, j ▷ k = k + 1)`. -/
def cyclicRack (d : ℕ) [NeZero d] : Rack (ZMod d) where
  act _ y := y + 1
  left_bijective _ := (Equiv.addRight (1 : ZMod d)).bijective
  self_distrib _ _ _ := rfl

/-- The 3-element dihedral quandle `𝔻_3 = (ℤ/3ℤ, i ▷ j = 2i - j)`. -/
def dihedralQuandle3 : Rack (ZMod 3) where
  act i j := 2 * i - j
  left_bijective i :=
    ⟨fun a b h => of_decide_eq_true (p := ∀ i a b : ZMod 3, 2 * i - a = 2 * i - b → a = b) rfl i a b h,
     fun b => ⟨2 * i - b, of_decide_eq_true (p := ∀ i b : ZMod 3, 2 * i - (2 * i - b) = b) rfl i b⟩⟩
  self_distrib x y z :=
    of_decide_eq_true (p := ∀ x y z : ZMod 3, 2 * x - (2 * y - z) = 2 * (2 * x - y) - (2 * x - z)) rfl x y z

end Nichols072
