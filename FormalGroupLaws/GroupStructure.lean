/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import FormalGroupLaws.AddInverse
public import Mathlib.RingTheory.MvPowerSeries.Evaluation
public import Mathlib.RingTheory.PowerSeries.Evaluation

@[expose] public section

/-!
# The group associated to a formal group law

A formal group law is a group operation without an underlying group. However, if `S` is an
`R`-algebra which is a complete Hausdorff linearly topologized topological ring, and `I` is a
closed ideal of `S` all of whose elements are topologically nilpotent, then the power series
defining a formal group law `F` over `R` converge at families of elements of `I` and endow the
set `I` with an actual group structure `x +[F] y = F(x, y)`.

## Main definitions

· `Ideal.IsEval I` : the ideal `I` is closed and all its elements are topologically nilpotent,
  so that power series with zero constant coefficient can be evaluated at elements of `I` with
  values in `I` (see `MvPowerSeries.eval₂_mem`).
· `FormalGroup.IdealPoint F I` : the set `I` endowed with the group operations
  `x + y = F(x, y)` and `-x = ι_F(x)`; an `AddGroup`, and an `AddCommGroup` when `F` is
  commutative.

The typical example is the maximal ideal `I = 𝓂[L]` of the ring of integers `S = 𝒪[L]` of a
nonarchimedean local field `L`. In particular, for a Lubin–Tate formal group `F` over `𝒪[K]`
and `L/K` an extension, this construction yields the group `F(𝓂[L])` underlying Lubin–Tate
theory (functorially in `L`).

The coefficient ring `R` is equipped with the discrete uniformity: the value of the evaluation
does not depend on the topology of `R`, and this is the setting in which evaluation is
compatible with substitution of power series (`MvPowerSeries.eval₂_subst`), which is how the
group axioms for `IdealPoint` are inherited from the corresponding power series identities
(`FormalGroup.assoc`, `FormalGroup.Xzero_eq_X`, `FormalGroup.subst_addInv_eq_zero`, ...).
-/

noncomputable section

open MvPowerSeries Filter

attribute [local instance] DiscreteTopology.instContinuousSMul

set_option linter.unusedSectionVars false

variable {R : Type*} [CommRing R] [UniformSpace R] [DiscreteUniformity R]
  {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
  [IsLinearTopology S S] [T2Space S] [CompleteSpace S] [Algebra R S]
  {σ : Type*}

name_power_vars Y₀, Y₁, Y₂ over R

/-- An ideal `I` of a topological ring `S` is an *evaluation ideal* if it is closed and each of
its elements is topologically nilpotent. Power series with zero constant coefficient can then be
evaluated at families of elements of `I`, with value again in `I` (`MvPowerSeries.eval₂_mem`).
The main example is the maximal ideal of the ring of integers of a nonarchimedean local field. -/
class Ideal.IsEval {S : Type*} [CommRing S] [TopologicalSpace S] (I : Ideal S) : Prop where
  isClosed : IsClosed (I : Set S)
  isTopologicallyNilpotent : ∀ ⦃x⦄, x ∈ I → IsTopologicallyNilpotent x

/-- On a finite index type, any family of topologically nilpotent elements satisfies the
convergence condition for evaluation of multivariate power series. -/
theorem MvPowerSeries.hasEval_of_forall_isTopologicallyNilpotent [Finite σ] {a : σ → S}
    (ha : ∀ s, IsTopologicallyNilpotent (a s)) : HasEval a where
  hpow := ha
  tendsto_zero := by rw [cofinite_eq_bot]; exact tendsto_bot

/-- A family of elements of an evaluation ideal indexed by a finite type can be evaluated. -/
theorem Ideal.IsEval.hasEval [Finite σ] {I : Ideal S} [I.IsEval] {a : σ → S}
    (ha : ∀ s, a s ∈ I) : MvPowerSeries.HasEval a :=
  hasEval_of_forall_isTopologicallyNilpotent fun s ↦ isTopologicallyNilpotent (ha s)

theorem MvPowerSeries.eval₂_zero (a : σ → S) :
    MvPowerSeries.eval₂ (algebraMap R S) a (0 : MvPowerSeries σ R) = 0 := by
  rw [← MvPolynomial.coe_zero, eval₂_coe, MvPolynomial.eval₂_zero]

/-- Evaluating a power series with zero constant coefficient at a family of elements of a closed
ideal `I` gives an element of `I`: every partial sum of the defining series lies in `I`, and `I`
is closed. -/
theorem MvPowerSeries.eval₂_mem {I : Ideal S} (hI : IsClosed (I : Set S)) {a : σ → S}
    (ha : HasEval a) (haI : ∀ s, a s ∈ I) {f : MvPowerSeries σ R}
    (hf : f.constantCoeff = 0) : f.eval₂ (algebraMap R S) a ∈ I := by
  classical
  refine hI.mem_of_tendsto (hasSum_eval₂ (continuous_algebraMap R S) ha f)
    (Eventually.of_forall fun t ↦ Ideal.sum_mem _ fun d _ ↦ ?_)
  by_cases hd : d = 0
  · have : f.coeff d = 0 := by rwa [hd]
    simp [this]
  · obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hd
    rw [Finsupp.prod, ← Finset.prod_erase_mul _ _ hs, ← mul_assoc]
    exact I.mul_mem_left _ <| I.pow_mem_of_mem (haI s) _ <|
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)

namespace FormalGroup

set_option linter.unusedVariables false in
/-- `F.IdealPoint I` is the set `I` endowed with the group operations `x + y = F(x, y)` and
`-x = ι_F(x)`, for `I` an evaluation ideal (`Ideal.IsEval`) of a complete Hausdorff linearly
topologized topological `R`-algebra `S`. This is the group classically denoted `F(I)`, e.g.
`F(𝓂[L])` in Lubin–Tate theory. -/
@[nolint unusedArguments]
def IdealPoint (F : FormalGroup R) (I : Ideal S) [I.IsEval] : Type _ := I

namespace IdealPoint

variable {F : FormalGroup R} {I : Ideal S} [I.IsEval]

instance : Zero (F.IdealPoint I) where
  zero := (⟨0, I.zero_mem⟩ : I)

@[simp]
lemma zero_val : (0 : F.IdealPoint I).val = 0 := rfl

lemma mem_pair (x y : F.IdealPoint I) : ∀ s, (![x.val, y.val] : Fin 2 → S) s ∈ I := fun s ↦ by
  fin_cases s
  · exact x.prop
  · exact y.prop

instance : Add (F.IdealPoint I) where
  add x y := ⟨F.toPowerSeries.eval₂ (algebraMap R S) ![x.val, y.val],
    MvPowerSeries.eval₂_mem Ideal.IsEval.isClosed (Ideal.IsEval.hasEval (mem_pair x y))
      (mem_pair x y) F.zero_constantCoeff⟩

@[simp]
lemma add_val {x y : F.IdealPoint I} :
    (x + y).val = F.toPowerSeries.eval₂ (algebraMap R S) ![x.val, y.val] := rfl

instance : Neg (F.IdealPoint I) where
  neg x := ⟨PowerSeries.eval₂ (algebraMap R S) x.val (addInv_X F),
    MvPowerSeries.eval₂_mem Ideal.IsEval.isClosed (Ideal.IsEval.hasEval fun _ ↦ x.prop)
      (fun _ ↦ x.prop) F.constantCoeff_addInv_X⟩

@[simp]
lemma neg_val {x : F.IdealPoint I} :
    (-x).val = PowerSeries.eval₂ (algebraMap R S) x.val (addInv_X F) := rfl

protected theorem zero_add (x : F.IdealPoint I) : 0 + x = x := by
  apply Subtype.ext
  have hb : HasEval (fun _ : Unit ↦ x.val) := Ideal.IsEval.hasEval fun _ ↦ x.prop
  calc (0 + x).val
      = F.toPowerSeries.eval₂ (algebraMap R S) (fun s ↦ MvPowerSeries.eval₂ (algebraMap R S)
        (fun _ : Unit ↦ x.val) (![0, PowerSeries.X] s)) := by
        rw [add_val]
        congr 1
        funext s
        fin_cases s
        · simp [MvPowerSeries.eval₂_zero]
        · simp [PowerSeries.X_apply, MvPowerSeries.eval₂_X]
    _ = MvPowerSeries.eval₂ (algebraMap R S) (fun _ : Unit ↦ x.val)
        (F.toPowerSeries.subst ![0, PowerSeries.X]) :=
        (eval₂_subst HasSubst.zero_X hb F.toPowerSeries).symm
    _ = x.val := by
        rw [show F.toPowerSeries.subst ![0, PowerSeries.X] = PowerSeries.X from F.zeroX_eq_X,
          PowerSeries.X_apply, MvPowerSeries.eval₂_X]

protected theorem add_zero (x : F.IdealPoint I) : x + 0 = x := by
  apply Subtype.ext
  have hb : HasEval (fun _ : Unit ↦ x.val) := Ideal.IsEval.hasEval fun _ ↦ x.prop
  calc (x + 0).val
      = F.toPowerSeries.eval₂ (algebraMap R S) (fun s ↦ MvPowerSeries.eval₂ (algebraMap R S)
        (fun _ : Unit ↦ x.val) (![PowerSeries.X, 0] s)) := by
        rw [add_val]
        congr 1
        funext s
        fin_cases s
        · simp [PowerSeries.X_apply, MvPowerSeries.eval₂_X]
        · simp [MvPowerSeries.eval₂_zero]
    _ = MvPowerSeries.eval₂ (algebraMap R S) (fun _ : Unit ↦ x.val)
        (F.toPowerSeries.subst ![PowerSeries.X, 0]) :=
        (eval₂_subst HasSubst.X_zero hb F.toPowerSeries).symm
    _ = x.val := by
        rw [show F.toPowerSeries.subst ![PowerSeries.X, 0] = PowerSeries.X from F.Xzero_eq_X,
          PowerSeries.X_apply, MvPowerSeries.eval₂_X]

protected theorem add_assoc (x y z : F.IdealPoint I) : x + y + z = x + (y + z) := by
  apply Subtype.ext
  have hbI : ∀ s, (![x.val, y.val, z.val] : Fin 3 → S) s ∈ I := fun s ↦ by
    fin_cases s
    · exact x.prop
    · exact y.prop
    · exact z.prop
  have hb : HasEval ![x.val, y.val, z.val] := Ideal.IsEval.hasEval hbI
  calc (x + y + z).val
      = F.toPowerSeries.eval₂ (algebraMap R S) (fun s ↦ MvPowerSeries.eval₂ (algebraMap R S)
        ![x.val, y.val, z.val] (![F.toPowerSeries.subst ![Y₀, Y₁], Y₂] s)) := by
        rw [add_val]
        congr 1
        funext s
        fin_cases s
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, add_val,
            eval₂_subst has_subst_XY hb F.toPowerSeries]
          congr 1
          funext s
          fin_cases s <;> simp [MvPowerSeries.eval₂_X]
        · simp [MvPowerSeries.eval₂_X]
    _ = MvPowerSeries.eval₂ (algebraMap R S) ![x.val, y.val, z.val]
        (F.toPowerSeries.subst ![F.toPowerSeries.subst ![Y₀, Y₁], Y₂]) :=
        (eval₂_subst (has_subst_aux₁ F.zero_constantCoeff) hb F.toPowerSeries).symm
    _ = MvPowerSeries.eval₂ (algebraMap R S) ![x.val, y.val, z.val]
        (F.toPowerSeries.subst ![Y₀, F.toPowerSeries.subst ![Y₁, Y₂]]) := by
        rw [F.assoc]
    _ = F.toPowerSeries.eval₂ (algebraMap R S) (fun s ↦ MvPowerSeries.eval₂ (algebraMap R S)
        ![x.val, y.val, z.val] (![Y₀, F.toPowerSeries.subst ![Y₁, Y₂]] s)) :=
        eval₂_subst (has_subst_aux₂ F.zero_constantCoeff) hb F.toPowerSeries
    _ = (x + (y + z)).val := by
        rw [add_val]
        congr 1
        funext s
        fin_cases s
        · simp [MvPowerSeries.eval₂_X]
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            add_val, eval₂_subst has_subst_YZ hb F.toPowerSeries]
          congr 1
          funext s
          fin_cases s <;> simp [MvPowerSeries.eval₂_X]

protected theorem add_neg_cancel (x : F.IdealPoint I) : x + (-x) = 0 := by
  apply Subtype.ext
  have hb : HasEval (fun _ : Unit ↦ x.val) := Ideal.IsEval.hasEval fun _ ↦ x.prop
  calc (x + (-x)).val
      = F.toPowerSeries.eval₂ (algebraMap R S) (fun s ↦ MvPowerSeries.eval₂ (algebraMap R S)
        (fun _ : Unit ↦ x.val) (![PowerSeries.X, addInv_X F] s)) := by
        rw [add_val]
        congr 1
        funext s
        fin_cases s
        · simp [PowerSeries.X_apply, MvPowerSeries.eval₂_X]
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            neg_val]
          rfl
    _ = MvPowerSeries.eval₂ (algebraMap R S) (fun _ : Unit ↦ x.val)
        (F.toPowerSeries.subst ![PowerSeries.X, addInv_X F]) :=
        (eval₂_subst (MvPowerSeries.HasSubst.addInv_aux F) hb F.toPowerSeries).symm
    _ = (0 : F.IdealPoint I).val := by
        rw [F.subst_addInv_eq_zero, MvPowerSeries.eval₂_zero, zero_val]

instance : AddMonoid (F.IdealPoint I) where
  zero_add := IdealPoint.zero_add
  add_zero := IdealPoint.add_zero
  add_assoc := IdealPoint.add_assoc
  nsmul := nsmulRec

instance : AddGroup (F.IdealPoint I) where
  zsmul := zsmulRec
  neg_add_cancel x := by
    rw [← _root_.add_zero (-x + x), ← IdealPoint.add_neg_cancel (-x), ← _root_.add_assoc,
      _root_.add_assoc (-x), IdealPoint.add_neg_cancel, _root_.add_zero]

protected theorem add_comm [F.IsComm] (x y : F.IdealPoint I) : x + y = y + x := by
  apply Subtype.ext
  have hb : HasEval ![y.val, x.val] := Ideal.IsEval.hasEval (mem_pair y x)
  calc (x + y).val
      = F.toPowerSeries.eval₂ (algebraMap R S) (fun s ↦ MvPowerSeries.eval₂ (algebraMap R S)
        ![y.val, x.val] ((![MvPowerSeries.X 1, MvPowerSeries.X 0] : Fin 2 →
          MvPowerSeries (Fin 2) R) s)) := by
        rw [add_val]
        congr 1
        funext s
        fin_cases s <;> simp [MvPowerSeries.eval₂_X]
    _ = MvPowerSeries.eval₂ (algebraMap R S) ![y.val, x.val]
        (F.toPowerSeries.subst ![MvPowerSeries.X 1, MvPowerSeries.X 0]) :=
        (eval₂_subst HasSubst.X_two hb F.toPowerSeries).symm
    _ = (y + x).val := by
        rw [← IsComm.comm, add_val]

instance [F.IsComm] : AddCommGroup (F.IdealPoint I) where
  add_comm := IdealPoint.add_comm

end IdealPoint

end FormalGroup
