/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.RingQuot
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.TensorAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Order.LiminfLimsup
public import Nichols072.Defs.Rack

@[expose] public section

open scoped TensorProduct

namespace Nichols072

universe u

/-- Bundled `n`-th tensor power `T^n(V)` together with its `AddCommGroup` and `Module k` instances. -/
@[reducible] noncomputable def tensorPowPkg (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V] :
    ℕ → Σ' (T : Type u) (h : AddCommGroup T), @Module k T _ h.toAddCommMonoid
  | 0 => ⟨k, inferInstance, inferInstance⟩
  | n + 1 =>
      let prev := tensorPowPkg k V n
      letI := prev.2.1
      letI := prev.2.2
      ⟨prev.1 ⊗[k] V, inferInstance, inferInstance⟩

/-- Left-associated `n`-th tensor power `T^n(V)` over a field `k`:
`T^0(V) = k` and `T^{n+1}(V) = T^n(V) ⊗_k V`. -/
abbrev TensorPow (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V] (n : ℕ) :
    Type u :=
  (tensorPowPkg k V n).1

@[reducible] noncomputable instance tensorPowAddCommGroup (k : Type u) [Field k] (V : Type u)
    [AddCommGroup V] [Module k V] (n : ℕ) : AddCommGroup (TensorPow k V n) :=
  (tensorPowPkg k V n).2.1

@[reducible] noncomputable instance tensorPowModule (k : Type u) [Field k] (V : Type u)
    [AddCommGroup V] [Module k V] (n : ℕ) : Module k (TensorPow k V n) :=
  (tensorPowPkg k V n).2.2

/-- Cast along an equality of tensor-power degrees. -/
noncomputable def tensorPowCast {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    {m n : ℕ} (h : m = n) : TensorPow k V m →ₗ[k] TensorPow k V n :=
  h ▸ LinearMap.id

/-- A braided vector space `(V, c)` over a field `k`: a linear automorphism
`c : V ⊗ V ≃ₗ[k] V ⊗ V` satisfying the braid equation on `(V ⊗ V) ⊗ V`. -/
structure BraidedSpace (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V] where
  braid : (V ⊗[k] V) ≃ₗ[k] (V ⊗[k] V)
  braid_eq :
    let c1 : (V ⊗[k] V) ⊗[k] V →ₗ[k] (V ⊗[k] V) ⊗[k] V :=
      LinearMap.rTensor V braid.toLinearMap
    let c2 : (V ⊗[k] V) ⊗[k] V →ₗ[k] (V ⊗[k] V) ⊗[k] V :=
      (TensorProduct.assoc k V V V).symm.toLinearMap.comp
        ((LinearMap.lTensor V braid.toLinearMap).comp
          (TensorProduct.assoc k V V V).toLinearMap)
    c1.comp (c2.comp c1) = c2.comp (c1.comp c2)

/-- A linear map `f : W →ₗ[k] V` is braided if `(f ⊗ f) ∘ c_W = c_V ∘ (f ⊗ f)`. -/
def IsBraidedMap {k : Type u} [Field k]
    {W : Type u} [AddCommGroup W] [Module k W]
    {V : Type u} [AddCommGroup V] [Module k V]
    (cW : W ⊗[k] W →ₗ[k] W ⊗[k] W) (cV : V ⊗[k] V →ₗ[k] V ⊗[k] V)
    (f : W →ₗ[k] V) : Prop :=
  (TensorProduct.map f f).comp cW = cV.comp (TensorProduct.map f f)

/-- Action of `c` on the last two tensor factors of `T^{n+2}(V) = (T^n(V) ⊗ V) ⊗ V`. -/
noncomputable def lastBraid {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (n : ℕ) :
    TensorPow k V (n + 2) →ₗ[k] TensorPow k V (n + 2) :=
  (TensorProduct.assoc k (TensorPow k V n) V V).symm.toLinearMap.comp
    ((LinearMap.lTensor (TensorPow k V n) c).comp
      (TensorProduct.assoc k (TensorPow k V n) V V).toLinearMap)

/-- The right-move sum `R_n = ∑_{r=1}^n c_{n-1} ⋯ c_r` on `T^n(V)`, defined recursively by
`R_0 = id`, `R_1 = id`, `R_{n+2} = id + c_{n+1} ∘ (R_{n+1} ⊗ id)`. -/
noncomputable def rightMove {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) : (n : ℕ) → TensorPow k V n →ₗ[k] TensorPow k V n
  | 0 => LinearMap.id
  | 1 => LinearMap.id
  | n + 2 => LinearMap.id + (lastBraid c n).comp (LinearMap.rTensor V (rightMove c (n + 1)))

/-- The quantum symmetrizer `S_n = ∑_{w ∈ 𝔖_n} T_w` on `T^n(V)`, factored inductively via
`S_0 = id` and `S_{n+1} = (S_n ⊗ id) ∘ R_{n+1}`. -/
noncomputable def quantumSym {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) : (n : ℕ) → TensorPow k V n →ₗ[k] TensorPow k V n
  | 0 => LinearMap.id
  | n + 1 => (LinearMap.rTensor V (quantumSym c n)).comp (rightMove c (n + 1))

/-- Degree-`n` component `𝔅^n(V, c) := T^n(V) / ker(S_n)` of the Nichols algebra. -/
abbrev NicholsDeg {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (n : ℕ) :=
  TensorPow k V n ⧸ LinearMap.ker (quantumSym c n)

/-- Canonical quotient projection `π : T^n(V) ↠ 𝔅^n(V, c)`. -/
noncomputable def nicholsProj {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (n : ℕ) :
    TensorPow k V n →ₗ[k] NicholsDeg c n :=
  Submodule.mkQ (LinearMap.ker (quantumSym c n))

/-- Dimension `dim_k 𝔅^n(V, c)` as a natural number (`Module.finrank`). -/
noncomputable def nicholsDim {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (n : ℕ) : ℕ :=
  Module.finrank k (NicholsDeg c n)

/-- Canonical linear embedding `T^n(V) → T(V)` into Mathlib's `TensorAlgebra k V`. -/
noncomputable def tensorPowToAlg (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V] :
    (n : ℕ) → TensorPow k V n →ₗ[k] TensorAlgebra k V
  | 0 => Algebra.linearMap k (TensorAlgebra k V)
  | n + 1 => TensorProduct.lift
      (((LinearMap.mul k (TensorAlgebra k V)).comp (tensorPowToAlg k V n)).flip.comp
        (TensorAlgebra.ι k)).flip

/-- Generating relation for the Nichols quotient algebra `𝔅(V, c) = T(V) / ⟨⋃_n ker(S_n)⟩`. -/
def nicholsRel {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) (a b : TensorAlgebra k V) : Prop :=
  ∃ n : ℕ, ∃ z : TensorPow k V n,
    quantumSym c n z = 0 ∧ a = tensorPowToAlg k V n z ∧ b = 0

/-- The Nichols algebra `𝔅(V, c)` as a `k`-algebra quotient of `TensorAlgebra k V`. -/
abbrev NicholsAlg {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) :=
  RingQuot (nicholsRel c)

/-- Gelfand–Kirillov dimension of a finitely generated `ℕ`-graded algebra with degree
dimensions `d : ℕ → ℕ`: `limsup_{N → ∞} log(∑_{n=0}^N d(n)) / log N ∈ [0, ∞]`. -/
noncomputable def gkDim (d : ℕ → ℕ) : EReal :=
  Filter.limsup
    (fun N : ℕ =>
      ((Real.log (∑ n ∈ Finset.range (N + 1), (d n : ℝ)) / Real.log (N : ℝ)) : EReal))
    Filter.atTop

/-- Constant-cocycle `1` rack braiding `c_V(x ⊗ y) = (x ▷ y) ⊗ x` on `k X = X →₀ k`. -/
noncomputable def rackBraidMap (k : Type u) [Field k] {X : Type u} (R : Rack X) :
    (X →₀ k) ⊗[k] (X →₀ k) →ₗ[k] (X →₀ k) ⊗[k] (X →₀ k) :=
  TensorProduct.lift
    (Finsupp.lsum k fun x =>
      LinearMap.toSpanSingleton k ((X →₀ k) →ₗ[k] (X →₀ k) ⊗[k] (X →₀ k))
        (Finsupp.lsum k fun y =>
          LinearMap.toSpanSingleton k ((X →₀ k) ⊗[k] (X →₀ k))
            (Finsupp.single (R.act x y) (1 : k) ⊗ₜ[k] Finsupp.single x (1 : k))))

/-- Two-dimensional diagonal braiding with matrix `[[1, ζ], [1, μ]]` on `Fin 2 →₀ k`. -/
noncomputable def diag2DBraidMap (k : Type u) [Field k] (ζ μ : k) :
    (Fin 2 →₀ k) ⊗[k] (Fin 2 →₀ k) →ₗ[k] (Fin 2 →₀ k) ⊗[k] (Fin 2 →₀ k) :=
  TensorProduct.lift
    (Finsupp.lsum k fun a =>
      LinearMap.toSpanSingleton k ((Fin 2 →₀ k) →ₗ[k] (Fin 2 →₀ k) ⊗[k] (Fin 2 →₀ k))
        (Finsupp.lsum k fun b =>
          LinearMap.toSpanSingleton k ((Fin 2 →₀ k) ⊗[k] (Fin 2 →₀ k))
            ((if b = 0 then (1 : k) else if a = 0 then ζ else μ) •
              (Finsupp.single b (1 : k) ⊗ₜ[k] Finsupp.single a (1 : k)))))

/-- Linear map `φ_y : k X → k X` extending `x ↦ y ▷ x`. -/
noncomputable def rackPhiLin (k : Type u) [Field k] {X : Type u} (R : Rack X) (y : X) :
    (X →₀ k) →ₗ[k] (X →₀ k) :=
  Finsupp.lmapDomain k k (R.act y)

/-- Graded algebra automorphism `φ_y : T^n(k X) → T^n(k X)` acting diagonally on words. -/
noncomputable def rackPhiTensor (k : Type u) [Field k] {X : Type u} (R : Rack X) (y : X) :
    (n : ℕ) → TensorPow k (X →₀ k) n →ₗ[k] TensorPow k (X →₀ k) n
  | 0 => LinearMap.id
  | n + 1 => TensorProduct.map (rackPhiTensor k R y n) (rackPhiLin k R y)

/-- Exact right skew derivation `∂_y : T^{n+1}(k X) → T^n(k X)` (Lemma 2.3):
`∂_y(x) = δ_{y,x}` and `∂_y(u ⊗ x) = δ_{y,x} u + ∂_y(u) ⊗ φ_y(x)`. -/
noncomputable def skewDeriv (k : Type u) [Field k] {X : Type u} (R : Rack X) (y : X) :
    (n : ℕ) → TensorPow k (X →₀ k) (n + 1) →ₗ[k] TensorPow k (X →₀ k) n
  | 0 => TensorProduct.lift (((LinearMap.mul k k).flip.comp (Finsupp.lapply y)).flip)
  | n + 1 =>
      let f₁ : TensorPow k (X →₀ k) (n + 2) →ₗ[k] TensorPow k (X →₀ k) (n + 1) :=
        TensorProduct.lift
          (((LinearMap.lsmul k (TensorPow k (X →₀ k) (n + 1))).comp (Finsupp.lapply y)).flip)
      let f₂ : TensorPow k (X →₀ k) (n + 2) →ₗ[k] TensorPow k (X →₀ k) (n + 1) :=
        TensorProduct.map (skewDeriv k R y n) (rackPhiLin k R y)
      f₁ + f₂

/-- Iterated right skew derivation `∂_y^m : T^{n+m}(k X) → T^n(k X)`. -/
noncomputable def skewDerivIter (k : Type u) [Field k] {X : Type u} (R : Rack X) (y : X) :
    (m n : ℕ) → TensorPow k (X →₀ k) (n + m) →ₗ[k] TensorPow k (X →₀ k) n
  | 0, _ => LinearMap.id
  | m + 1, n => (skewDerivIter k R y m n).comp (skewDeriv k R y (n + m))

/-- Concatenation multiplication `T^m(V) →ₗ[k] T^n(V) →ₗ[k] T^{m+n}(V)` on tensor powers. -/
noncomputable def tensorPowMul (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V] :
    (m n : ℕ) → TensorPow k V m →ₗ[k] TensorPow k V n →ₗ[k] TensorPow k V (m + n)
  | m, 0 => (LinearMap.lsmul k (TensorPow k V m)).flip
  | m, n + 1 =>
      (TensorProduct.lift.equiv (RingHom.id k) (TensorPow k V n) V
        (TensorPow k V (m + n + 1))).toLinearMap.comp
        ((LinearMap.llcomp k (TensorPow k V n) (TensorPow k V (m + n))
          (V →ₗ[k] TensorPow k V (m + n + 1))
          (TensorProduct.mk k (TensorPow k V (m + n)) V)).comp
          (tensorPowMul k V m n))

/-- Basis word tensor `x_1 ⊗ ⋯ ⊗ x_n ∈ T^n(k X)` for `w : Fin n → X`. -/
noncomputable def wordTensor (k : Type u) [Field k] {X : Type u} :
    {n : ℕ} → (Fin n → X) → TensorPow k (X →₀ k) n
  | 0, _ => (1 : k)
  | n + 1, w => wordTensor k (Fin.init w) ⊗ₜ[k] Finsupp.single (w (Fin.last n)) (1 : k)

/-- Basis word tensor for a list `w : List X` in `T^{w.length}(k X)`. -/
noncomputable def listTensor (k : Type u) [Field k] {X : Type u} (w : List X) :
    TensorPow k (X →₀ k) w.length :=
  wordTensor k (fun i : Fin w.length => w.get i)

/-- Scalar extension of a braiding `c` on `V` to `K ⊗_k V` along a field extension `K/k`. -/
noncomputable def baseChangeBraid {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
    {V : Type u} [AddCommGroup V] [Module k V]
    (c : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    (K ⊗[k] V) ⊗[K] (K ⊗[k] V) →ₗ[K] (K ⊗[k] V) ⊗[K] (K ⊗[k] V) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange k K V V).toLinearMap.comp
    ((LinearMap.baseChange K c).comp
      (TensorProduct.AlgebraTensorModule.distribBaseChange k K V V).symm.toLinearMap)

end Nichols072
