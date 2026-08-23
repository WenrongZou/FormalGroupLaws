/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import FormalGroupLaws.Basic

/-! # Formal group laws over commutative ring

We define the additive inverse under the formal group $F$ sense, namely the power series $i(X)$
such that $F(X, i(X)) = F(i(X),X) = 0$.

## Main definitions/lemmas

* The power series `addInv_X`, which is the additive inverse of `X` under formal group $F$ sense,
namely, $F(X, i (X)) = 0$.

## References
* [Hazewinkel, Michiel. «Formal Groups and Applications»]

-/

@[expose] public section

noncomputable section

namespace FormalGroup

variable {R σ : Type*} [CommRing R] (f g : PowerSeries R) (F : FormalGroup R) (n : ℕ)

open PowerSeries Finset Fin Finsupp

/-- Inductive definition of the power series $i(X)$ such that $F(X,i(X)) = 0$. -/
abbrev addInv_aux (F : FormalGroup R) : ℕ → R
  | 0 => 0
  | 1 => -1
  | n + 1 => - (coeff (n + 1) (F.toPowerSeries.subst
    ![X, (∑ i : Fin (n + 1), C (addInv_aux F i.1) * X ^ i.1)]))

@[simp]
lemma addInv_aux_zero : addInv_aux F 0 = 0 := rfl

@[simp]
lemma addInv_aux_one : addInv_aux F 1 = -1 := rfl

/-- Given a formal group law `F` over coefficient ring `R`, there exist unique power series `i(X)`,
such that `F(X, i(X)) = 0`. -/
def addInv_X : PowerSeries R := .mk (addInv_aux F ·)

@[simp]
lemma constantCoeff_addInv_X : constantCoeff (addInv_X F) = 0 := rfl

@[simp]
lemma coeff_one_addInv_X : coeff 1 (addInv_X F) = -1 := by
  simp only [addInv_X, coeff_mk]; rfl

lemma _root_.MvPowerSeries.HasSubst.addInv_aux : MvPowerSeries.HasSubst ![X, (addInv_X F)] :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun x => by fin_cases x <;> simp

lemma addInv_trunc_aux :
    trunc (n + 1) (addInv_X F) =
      ∑ i : Fin (n + 1), Polynomial.C (addInv_aux F i.1) * Polynomial.X ^ i.1 := by
  induction n with
  | zero => simp [addInv_X]
  | succ k ih =>
    simp only [trunc_apply, Nat.Ico_zero_eq_range, Fin.sum_univ_eq_sum_range
      (fun i => (Polynomial.C (R := R)) (addInv_aux F i) * Polynomial.X ^ i)] at ⊢ ih
    rw [Finset.sum_range_add, ih]
    conv_rhs => rw [Finset.sum_range_add]
    simp [Polynomial.C_mul_X_pow_eq_monomial, addInv_X]

lemma coeff_subst_addInv_trunc (hn : n ≠ 0) :
    coeff n (F.toPowerSeries.subst ![X, (addInv_X F)]) =
      coeff n (F.toPowerSeries.subst ![X, (trunc (n + 1) (addInv_X F))]) := by
  have : trunc (n + 1) X = Polynomial.X (R := R):= trunc_X_of <| by omega
  rw [trunc_subst_trunc_add_one (MvPowerSeries.HasSubst.addInv_aux F)]
  congr! 3 with i
  fin_cases i <;>  simp [this]

lemma _root_.MvPowerSeries.HasSubst.addInv_fin :
    MvPowerSeries.HasSubst ![X, (∑ (i ∈ range (n + 1)), Polynomial.C (F.addInv_aux i) *
      Polynomial.X (R := R) ^ i).toPowerSeries] :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (by simp)

lemma coeff_subst_sum_C_addInv_mul_X_pow_sub_X (n : ℕ) :
  (coeff n) (F.toPowerSeries.subst ![X, (∑ (i : Fin (n + 1)), Polynomial.C (F.addInv_aux i.1) *
    Polynomial.X (R := R) ^ i.1).toPowerSeries]) = 0 := by
  rw [sum_univ_eq_sum_range fun i => (Polynomial.C (F.addInv_aux i) * Polynomial.X (R := R) ^ i)]
  induction n with
  | zero =>
    simp only [_root_.zero_add, range_one, sum_singleton, addInv_aux_zero, map_zero,
      pow_zero, mul_one, Polynomial.coe_zero, coeff_zero_eq_constantCoeff, constantCoeff]
    rw [MvPowerSeries.constantCoeff_subst_eq_zero _ _ F.zero_constantCoeff]
    exact MvPowerSeries.HasSubst.X_zero
    simp
  | succ k ih =>
    by_cases hk : k = 0
    · rw [hk, show range 2 = {0, 1} by rfl, coeff, MvPowerSeries.coeff_subst
        (MvPowerSeries.hasSubst_of_constantCoeff_zero <| by simp)]
      · rw [finsum_eq_finsetSum_of_support_subset (s := {single 0 1, single 1 1}),
          sum_pair (ne_iff.mpr ⟨0, by simp⟩)]
        · simp [F.lin_coeff_X, F.lin_coeff_Y]
        have (x : Fin 2 →₀ ℕ) (h : ¬(MvPowerSeries.coeff x) F.toPowerSeries
          * (coeff 1) (X ^ x 0 * (-X) ^ x 1) = 0) : x = single 0 1 ∨ x = single 1 1 := by
          rw [neg_pow, coeff_X_pow_mul', coeff_mul_X_pow'] at h
          simp only [isValue, mul_ite, mul_zero, ite_eq_right_iff, Classical.not_imp] at h
          have : x 0 + x 1 ≤ 1 := by omega
          have x_one_le : x 1 ≤ 1 := Nat.le_of_add_left_le this
          by_cases hx₀ : x 0 = 0
          · by_cases hx₁ : x 1 = 0
            · have x_eq_zero : x = 0 := by ext n; fin_cases n <;> simpa
              simp [x_eq_zero] at h
            right; ext n; fin_cases n <;> grind
          · -- the cases x 0 ≠ 0
            have hx₀' : x 0 = 1 := by omega
            by_cases hx₁ : x 1 = 0
            · left; ext n; fin_cases n <;> simpa
            omega
        simpa
    simp_rw [coeff, MvPowerSeries.coeff_subst (MvPowerSeries.HasSubst.addInv_fin F (k + 1)),
      coeff_coeToMvPowerSeries]
    generalize hB : (∑ i ∈ range (k + 1), Polynomial.C (F.addInv_aux i) * Polynomial.X ^ i) = B
    have coeff_B : B.coeff 0 = 0 := by simp [← hB]
    calc
      _ = ∑ᶠ (d : Fin 2 →₀ ℕ), (MvPowerSeries.coeff d) F * (coeff (k + 1))
          (X ^ d 0 * (↑B + C (F.addInv_aux (k + 1)) * X ^ (k + 1)) ^ d 1) := by
        simp [sum_range_add, hB]
      _ = _ := by
        have eq_aux {d : Fin 2 →₀ ℕ} : (coeff (k + 1)) (X ^ d 0 *
          (B.toPowerSeries + C (addInv_aux F (k + 1)) * X ^ (k + 1)) ^ d 1) =
            (coeff (k + 1)) (X ^ d 0 * B.toPowerSeries ^ d 1)
              + if d = single 1 1 then (addInv_aux F (k + 1)) else 0 := by
          rw [coeff_X_pow_mul', coeff_X_pow_mul']
          by_cases hd : d = single 1 1
          · simp [hd]
          rw [if_neg hd, _root_.add_zero]
          by_cases hd_le : d 0 ≤ k + 1
          · simp_rw [if_pos hd_le, add_pow, map_sum]
            rw [Finset.sum_eq_single (d 1) _ (by simp)]
            · simp
            · intro i hi_mem hi
              rw [mul_pow, mul_assoc, mul_assoc, mul_comm ((X ^ (k + 1)) ^ (d 1 - i)),
                ← mul_assoc, ← mul_assoc, ← pow_mul, coeff_mul_X_pow']
              by_cases! hd₀ : d 0 = 0 ∧ d 1 - i = 1
              · have i_ne_zero : i ≠ 0 := by grind
                simp [hd₀, coeff_B, zero_pow i_ne_zero]
              have : k + 1 ≤ (k + 1) * (d 1 - i) := by
                simp only [isValue, mem_range, Order.lt_add_one_iff, _root_.zero_le,
                  le_mul_iff_one_le_right] at ⊢ hi_mem
                omega
              rw [if_neg _]
              by_cases hd₀' : d 0 = 0
              · have aux : (k + 1) * 2 ≤ (k + 1) * (d 1 - i) :=
                  Nat.mul_le_mul_left _ (by grind only [= mem_range])
                omega
              omega
          simp_rw [if_neg hd_le]
        have Beq : B.toPowerSeries = ∑ i ∈ range (k + 1), C (F.addInv_aux i) * X ^ i := by
          ext n; simp [← hB]
        simp_rw [eq_aux, mul_add]
        rw [finsum_add_distrib]
        · nth_rw 2 [finsum_eq_single _ (single 1 1) fun d hd => by rw [if_neg hd, mul_zero]]
          · rw [if_pos rfl, F.lin_coeff_Y, one_mul, addInv_aux]
            · simp [sum_univ_eq_sum_range (fun i => (C (addInv_aux F i) * X ^ i)), ← Beq,
                coeff, MvPowerSeries.coeff_subst (hB ▸ MvPowerSeries.HasSubst.addInv_fin F k)]
            · exact hk
        · obtain h := MvPowerSeries.coeff_subst_finite
            (MvPowerSeries.HasSubst.addInv_fin F k) F.toPowerSeries
          simp only [Nat.succ_eq_add_one, Nat.reduceAdd, hB, Finsupp.prod_pow, prod_univ_two,
            isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            smul_eq_mul] at h
          exact h _
        refine Set.Finite.subset (Set.finite_singleton (single 1 1))
          (Function.support_subset_iff'.mpr fun d hd => ?_)
        simp only [isValue, Set.mem_singleton_iff] at hd
        simp [hd]

/- Given a formal group law `F` over coefficient ring `R`, there exist a power series
`addInv_X F`, such that `F(X, (addInv_X F)) = 0`. -/
theorem subst_addInv_eq_zero : F.toPowerSeries.subst ![X, (addInv_X F)] = 0 := by
  ext n
  by_cases hn : n = 0
  · simp [hn, constantCoeff, MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.HasSubst.addInv_aux F) (by simp) F.zero_constantCoeff]
  rw [coeff_subst_addInv_trunc _ _ hn, addInv_trunc_aux, coeff_subst_sum_C_addInv_mul_X_pow_sub_X,
    map_zero]

variable (φ : MvPowerSeries σ R)

/-- For any multivariate power series `φ` with zero constant coefficient, `addInv F φ` is the
additive inverse of `φ` under formal group `F` sense. -/
def addInv : MvPowerSeries σ R := subst φ (addInv_X F)

@[simp]
theorem addInv_apply : addInv F φ = subst φ (addInv_X F) := rfl

/-- Substituting a power series `Q` into `F(p, q)` equals `F(p(Q), q(Q))`. -/
lemma subst_subst_pair {p q : PowerSeries R} (hp : p.constantCoeff = 0) (hq : q.constantCoeff = 0)
    {τ : Type*} {Q : MvPowerSeries τ R} (hQ : PowerSeries.HasSubst Q) :
    PowerSeries.subst Q (F.toPowerSeries.subst ![p, q])
      = F.toPowerSeries.subst ![PowerSeries.subst Q p, PowerSeries.subst Q q] := by
  rw [PowerSeries.subst_def,
    MvPowerSeries.subst_comp_subst_apply
      (MvPowerSeries.hasSubst_of_constantCoeff_zero (by simp [hp, hq])) hQ.const]
  refine MvPowerSeries.subst_congr ?_
  funext s
  fin_cases s <;> rfl

/-- The substitution `F(p(X₀), p(X₁))` written with an explicit pair. -/
lemma subst_toMv (p : PowerSeries R) :
    F.toPowerSeries.subst (fun i : Fin 2 => p.toMvPowerSeries i)
      = F.toPowerSeries.subst ![p.toMvPowerSeries 0, p.toMvPowerSeries 1] :=
  MvPowerSeries.subst_congr (by funext s; fin_cases s <;> rfl)

/-- The medial (interchange) law for a commutative formal group law:
`F(F(a, b), F(c, d)) = F(F(a, c), F(b, d))`. -/
lemma medial [F.IsComm] {a b c d : MvPowerSeries σ R}
    (ha : PowerSeries.HasSubst a) (hb : PowerSeries.HasSubst b)
    (hc : PowerSeries.HasSubst c) (hd : PowerSeries.HasSubst d) :
    F.toPowerSeries.subst ![F.toPowerSeries.subst ![a, b], F.toPowerSeries.subst ![c, d]]
      = F.toPowerSeries.subst ![F.toPowerSeries.subst ![a, c], F.toPowerSeries.subst ![b, d]] := by
  have hsubst : ∀ {x y : MvPowerSeries σ R}, PowerSeries.HasSubst x → PowerSeries.HasSubst y →
      PowerSeries.HasSubst (F.toPowerSeries.subst ![x, y]) := by
    intro x y hx hy
    refine MvPowerSeries.IsNilpotent_subst' ?_ (F.zero_constantCoeff ▸ IsNilpotent.zero)
    refine MvPowerSeries.hasSubst_of_constantCoeff_nilpotent ?_
    intro s
    fin_cases s
    · exact hx
    · exact hy
  calc
    F.toPowerSeries.subst ![F.toPowerSeries.subst ![a, b], F.toPowerSeries.subst ![c, d]]
        = F.toPowerSeries.subst ![a, F.toPowerSeries.subst ![b, F.toPowerSeries.subst ![c, d]]] :=
          F.assoc' ha hb (hsubst hc hd)
    _ = F.toPowerSeries.subst ![a, F.toPowerSeries.subst ![F.toPowerSeries.subst ![b, c], d]] := by
          rw [← F.assoc' hb hc hd]
    _ = F.toPowerSeries.subst ![a, F.toPowerSeries.subst ![F.toPowerSeries.subst ![c, b], d]] := by
          rw [F.comm' hb hc]
    _ = F.toPowerSeries.subst ![a, F.toPowerSeries.subst ![c, F.toPowerSeries.subst ![b, d]]] := by
          rw [F.assoc' hc hb hd]
    _ = F.toPowerSeries.subst ![F.toPowerSeries.subst ![a, c], F.toPowerSeries.subst ![b, d]] :=
          (F.assoc' ha hc (hsubst hb hd)).symm

def add_hom [F.IsComm] (f g : FormalGroupHom F F) : FormalGroupHom F F where
  toPowerSeries := F.toPowerSeries.subst ![f.toPowerSeries, g.toPowerSeries]
  zero_constantCoeff := by
    refine MvPowerSeries.constantCoeff_subst_eq_zero ?_ ?_ F.zero_constantCoeff
    · refine MvPowerSeries.hasSubst_of_constantCoeff_zero ?_
      simp [f.zero_constantCoeff, g.zero_constantCoeff]
    · simp [f.zero_constantCoeff, g.zero_constantCoeff]
  hom := by
    have fhom : PowerSeries.subst F.toPowerSeries f.toPowerSeries
        = F.toPowerSeries.subst (fun i : Fin 2 => f.toPowerSeries.toMvPowerSeries i) := f.hom
    have ghom : PowerSeries.subst F.toPowerSeries g.toPowerSeries
        = F.toPowerSeries.subst (fun i : Fin 2 => g.toPowerSeries.toMvPowerSeries i) := g.hom
    have hh : ∀ i : Fin 2,
        (PowerSeries.toMvPowerSeries i) (F.toPowerSeries.subst ![f.toPowerSeries, g.toPowerSeries])
          = F.toPowerSeries.subst
              ![f.toPowerSeries.toMvPowerSeries i, g.toPowerSeries.toMvPowerSeries i] := by
      intro i
      rw [PowerSeries.toMvPowerSeries_apply,
        F.subst_subst_pair f.zero_constantCoeff g.zero_constantCoeff (PowerSeries.HasSubst.X i)]
      simp only [← PowerSeries.toMvPowerSeries_apply]
    show PowerSeries.subst F.toPowerSeries
          (F.toPowerSeries.subst ![f.toPowerSeries, g.toPowerSeries])
        = F.toPowerSeries.subst
            (fun i : Fin 2 =>
              (PowerSeries.toMvPowerSeries i)
                (F.toPowerSeries.subst ![f.toPowerSeries, g.toPowerSeries]))
    rw [F.subst_subst_pair f.zero_constantCoeff g.zero_constantCoeff
          (PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff),
      fhom, ghom, F.subst_toMv f.toPowerSeries, F.subst_toMv g.toPowerSeries,
      F.subst_toMv (F.toPowerSeries.subst ![f.toPowerSeries, g.toPowerSeries]), hh 0, hh 1]
    exact F.medial ((PowerSeries.HasSubst.toMvPowerSeries f.zero_constantCoeff).const_coeff 0)
      ((PowerSeries.HasSubst.toMvPowerSeries f.zero_constantCoeff).const_coeff 1)
      ((PowerSeries.HasSubst.toMvPowerSeries g.zero_constantCoeff).const_coeff 0)
      ((PowerSeries.HasSubst.toMvPowerSeries g.zero_constantCoeff).const_coeff 1)

/-! ### The additive inverse on `FormalGroup.Point`

The general `FormalGroup.Point S` (points of `F` valued in a complete linearly topologized
`R`-algebra `S`) is only an `AddCommMonoid` out of the box. Evaluating the formal inverse series
`addInv_X F` at a point supplies the negation `-x = ι_F(x)`, upgrading it to an `AddGroup`, and to
an `AddCommGroup` when `F` is commutative. -/

section Point

variable {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [CompleteSpace S]
  [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S] [Algebra R S]

set_option linter.unusedSectionVars false

/-- A single point of `F.Point S` gives an evaluation datum for one-variable series over `R`. -/
lemma hasEval_point_single (x : F.Point S) :
    MvPowerSeries.HasEval (fun _ : Unit ↦ x.val) where
  hpow _ := x.prop
  tendsto_zero := by simp

open scoped MvPowerSeries.WithPiTopology in
/-- The additive inverse `-x = ι_F(x)` on `F.Point S`, obtained by evaluating the formal group
inverse series `addInv_X F` at `x`. -/
instance : Neg (F.Point S) where
  neg x :=
    letI : UniformSpace R := ⊥
    haveI : ContinuousSMul R S := DiscreteTopology.instContinuousSMul R S
    ⟨MvPowerSeries.aeval (F.hasEval_point_single x) (addInv_X F),
      .map (MvPowerSeries.continuous_aeval (F.hasEval_point_single x))
        (MvPowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (by simp))⟩

open scoped MvPowerSeries.WithPiTopology in
@[simp]
lemma neg_eq_eval₂ [UniformSpace R] [DiscreteUniformity R] {x : F.Point S} :
    (-x).val = MvPowerSeries.eval₂ (algebraMap R S) (fun _ : Unit ↦ x.val) (addInv_X F) := by
  obtain rfl := DiscreteUniformity.eq_bot (X := R)
  letI : UniformSpace R := ⊥
  haveI : ContinuousSMul R S := DiscreteTopology.instContinuousSMul R S
  exact congrFun (MvPowerSeries.coe_aeval (F.hasEval_point_single x)) (addInv_X F)

/-- `x + (-x) = 0` in `F.Point S`: the formal inverse cancels under the group law. -/
protected theorem Point.add_neg_cancel (x : F.Point S) : x + (-x) = 0 := by
  apply Subtype.ext
  letI : UniformSpace R := ⊥
  haveI : ContinuousSMul R S := DiscreteTopology.instContinuousSMul R S
  have hb : MvPowerSeries.HasEval (fun _ : Unit ↦ x.val) := F.hasEval_point_single x
  calc (x + (-x)).val
      = F.toPowerSeries.eval₂ (algebraMap R S) (fun s ↦ MvPowerSeries.eval₂ (algebraMap R S)
          (fun _ : Unit ↦ x.val) (![PowerSeries.X, addInv_X F] s)) := by
        rw [add_eq_eval₂]
        congr 1
        funext s
        fin_cases s
        · simp [PowerSeries.X_apply, MvPowerSeries.eval₂_X]
        · simp [neg_eq_eval₂]
    _ = MvPowerSeries.eval₂ (algebraMap R S) (fun _ : Unit ↦ x.val)
          (F.toPowerSeries.subst ![PowerSeries.X, addInv_X F]) :=
        (MvPowerSeries.eval₂_subst (MvPowerSeries.HasSubst.addInv_aux F) hb F.toPowerSeries).symm
    _ = (0 : F.Point S).val := by
        rw [F.subst_addInv_eq_zero, zero_apply]
        exact (congrFun (MvPowerSeries.coe_aeval hb) 0).symm.trans (map_zero _)

instance : AddGroup (F.Point S) where
  zsmul := zsmulRec
  neg_add_cancel x := by
    rw [← _root_.add_zero (-x + x), ← Point.add_neg_cancel F (-x), ← _root_.add_assoc,
      _root_.add_assoc (-x), Point.add_neg_cancel F, _root_.add_zero]

instance [F.IsComm] : AddCommGroup (F.Point S) where
  __ := (inferInstance : AddGroup (F.Point S))
  add_comm x y := Subtype.ext <| by
    letI : UniformSpace R := ⊥
    simp [add_eq_eval₂, F.add_comm x.prop y.prop]

open scoped MvPowerSeries.WithPiTopology in
/-- A formal group homomorphism `φ : F → G` acts on points by evaluation, `φ.applyPoint x = φ(x)`.
As `φ` has zero constant coefficient, `φ(x)` is again topologically nilpotent, so this lands in
`G.Point S`. This is the topological analogue of the substitution action, and is the mechanism
behind the Lubin–Tate scalar action `[a]_f`. -/
def _root_.FormalGroup.FormalGroupHom.applyPoint {F G : FormalGroup R} (φ : FormalGroupHom F G)
    (x : F.Point S) : G.Point S :=
  letI : UniformSpace R := ⊥
  haveI : ContinuousSMul R S := DiscreteTopology.instContinuousSMul R S
  ⟨MvPowerSeries.aeval (F.hasEval_point_single x) φ.toPowerSeries,
    .map (MvPowerSeries.continuous_aeval (F.hasEval_point_single x))
      (MvPowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero
        φ.zero_constantCoeff)⟩

open scoped MvPowerSeries.WithPiTopology in
/-- The value of `φ.applyPoint x` is the **sum of the series** `φ` evaluated at `x`. This is the
`HasSum` description behind the Lubin–Tate scalar action `[a]_f(x)`: it exhibits the value as a
limit of polynomial expressions in `x`, which is what lets one show it lies in any closed subring
containing `x` (e.g. `K(x)` inside a local field). -/
lemma _root_.FormalGroup.FormalGroupHom.hasSum_applyPoint [UniformSpace R] [DiscreteUniformity R]
    {F G : FormalGroup R} (φ : FormalGroupHom F G) (x : F.Point S) :
    HasSum (fun d : (Unit →₀ ℕ) =>
        MvPowerSeries.coeff d φ.toPowerSeries • (d.prod fun _ e => x.val ^ e))
      (φ.applyPoint x).val := by
  obtain rfl := DiscreteUniformity.eq_bot (X := R)
  letI : UniformSpace R := ⊥
  haveI : ContinuousSMul R S := DiscreteTopology.instContinuousSMul R S
  exact MvPowerSeries.hasSum_aeval (F.hasEval_point_single x) φ.toPowerSeries

open scoped MvPowerSeries.WithPiTopology in
/-- The value of `φ.applyPoint x` is the evaluation `eval₂` of `φ`'s series at `x` (over the
discrete coefficient ring `R`). The topological analogue of `add_eq_eval₂`. -/
lemma _root_.FormalGroup.FormalGroupHom.applyPoint_val_eq_eval₂ [UniformSpace R]
    [DiscreteUniformity R] {F G : FormalGroup R} (φ : FormalGroupHom F G) (x : F.Point S) :
    (φ.applyPoint x).val =
      MvPowerSeries.eval₂ (algebraMap R S) (fun _ : Unit ↦ x.val) φ.toPowerSeries := by
  obtain rfl := DiscreteUniformity.eq_bot (X := R)
  letI : UniformSpace R := ⊥
  haveI : ContinuousSMul R S := DiscreteTopology.instContinuousSMul R S
  exact congrFun (MvPowerSeries.coe_aeval (F.hasEval_point_single x)) φ.toPowerSeries

open scoped MvPowerSeries.WithPiTopology in
/-- A formal group homomorphism `φ : F → G` preserves the formal group addition on points:
`φ(x +_F y) = φ(x) +_G φ(y)`. The topological analogue of the old (substitution) `map_add`, proved
from the homomorphism identity `φ.hom` (eqn (8)). -/
lemma _root_.FormalGroup.FormalGroupHom.applyPoint_add [UniformSpace R] [DiscreteUniformity R]
    {F G : FormalGroup R} (φ : FormalGroupHom F G) (x y : F.Point S) :
    φ.applyPoint (x + y) = φ.applyPoint x + φ.applyPoint y := by
  apply Subtype.ext
  obtain rfl := DiscreteUniformity.eq_bot (X := R)
  letI : UniformSpace R := ⊥
  have he : MvPowerSeries.HasEval ![x.val, y.val] := F.hasEval_point x y
  have hsF : MvPowerSeries.HasSubst (fun _ : Unit ↦ (F.toPowerSeries : MvPowerSeries (Fin 2) R)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ ↦ F.zero_constantCoeff)
  have hsG : MvPowerSeries.HasSubst (fun i : Fin 2 ↦ φ.toPowerSeries.toMvPowerSeries i) :=
    PowerSeries.HasSubst.toMvPowerSeries φ.zero_constantCoeff
  calc (φ.applyPoint (x + y)).val
      = MvPowerSeries.eval₂ (algebraMap R S) (fun _ : Unit ↦ (x + y).val) φ.toPowerSeries :=
        φ.applyPoint_val_eq_eval₂ (x + y)
    _ = MvPowerSeries.eval₂ (algebraMap R S) ![x.val, y.val]
          (φ.toPowerSeries.subst F.toPowerSeries) := by
        rw [PowerSeries.subst_def, MvPowerSeries.eval₂_subst hsF he]
        congr 1
        funext _
        rw [add_eq_eval₂]
    _ = MvPowerSeries.eval₂ (algebraMap R S) ![x.val, y.val]
          (G.toPowerSeries.subst (fun i ↦ φ.toPowerSeries.toMvPowerSeries i)) := by rw [φ.hom]
    _ = (φ.applyPoint x + φ.applyPoint y).val := by
        rw [MvPowerSeries.eval₂_subst hsG he, add_eq_eval₂, φ.applyPoint_val_eq_eval₂,
          φ.applyPoint_val_eq_eval₂]
        congr 1
        funext i
        fin_cases i <;>
          · rw [PowerSeries.toMvPowerSeries_apply, PowerSeries.subst_def,
              MvPowerSeries.eval₂_subst
                (MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ ↦ by simp)) he]
            congr 1
            funext _
            simp [MvPowerSeries.eval₂_X]

open scoped MvPowerSeries.WithPiTopology in
/-- **A continuous `R`-algebra endomorphism `ε` of `S` commutes with `applyPoint`.**
`φ.applyPoint x` is an infinite sum (`aeval`) of the coefficients of `φ` — which lie in `R` and are
therefore fixed by `ε` — evaluated at `x`; continuity of `ε` is what lets it pass through that sum
(`MvPowerSeries.comp_aeval`). Stated with the image point `y` given by the hypothesis
`y.val = ε x.val`, so that no `Point`-valued transport of `ε` is needed. -/
lemma _root_.FormalGroup.FormalGroupHom.applyPoint_map {F G : FormalGroup R}
    (φ : FormalGroupHom F G) (ε : S →ₐ[R] S) (hε : Continuous ε) (x y : F.Point S)
    (hy : y.val = ε x.val) : (φ.applyPoint y).val = ε ((φ.applyPoint x).val) := by
  letI : UniformSpace R := ⊥
  haveI : ContinuousSMul R S := DiscreteTopology.instContinuousSMul R S
  have hx : MvPowerSeries.HasEval (fun _ : Unit ↦ x.val) := F.hasEval_point_single x
  have key : ε (MvPowerSeries.aeval hx φ.toPowerSeries)
      = MvPowerSeries.aeval (hx.map hε) φ.toPowerSeries :=
    DFunLike.congr_fun (MvPowerSeries.comp_aeval hx hε) φ.toPowerSeries
  obtain ⟨yv, hyv⟩ := y
  simp only at hy
  subst hy
  show MvPowerSeries.aeval (F.hasEval_point_single ⟨ε x.val, hyv⟩) φ.toPowerSeries
    = ε (MvPowerSeries.aeval (F.hasEval_point_single x) φ.toPowerSeries)
  rw [key]

/-- A formal group homomorphism sends `0` to `0`; consequence of `applyPoint_add` and the group
structure. -/
lemma _root_.FormalGroup.FormalGroupHom.applyPoint_zero [UniformSpace R] [DiscreteUniformity R]
    {F G : FormalGroup R} (φ : FormalGroupHom F G) : φ.applyPoint (0 : F.Point S) = 0 := by
  have h := φ.applyPoint_add (0 : F.Point S) 0
  rw [_root_.add_zero] at h
  have h2 : φ.applyPoint (0 : F.Point S) + φ.applyPoint (0 : F.Point S)
      = φ.applyPoint (0 : F.Point S) + (0 : G.Point S) := by
    rw [_root_.add_zero]; exact h.symm
  exact add_left_cancel h2

end Point

end FormalGroup
