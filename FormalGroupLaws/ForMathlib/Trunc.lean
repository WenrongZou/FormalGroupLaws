module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Substitution
public import FormalGroupLaws.Basic

@[expose] public section

namespace MvPowerSeries

variable {R S σ τ : Type*} [CommRing R] [CommRing S]

section

variable {n m : ℕ} (p : MvPowerSeries σ R) [Finite σ] {x : σ →₀ ℕ}

open Finset

-- `coeff_truncTotal_eq_ite`, `constantCoeff_truncTotal_eq_ite`, `coeff_truncTotal_pow` and
-- `truncTotal_pow_eq_truncTotal_truncTotal_pow` are now in mathlib
-- (`Mathlib.RingTheory.MvPowerSeries.Trunc`).

theorem truncTotal_zero {f : MvPowerSeries σ R} : f.truncTotal 0 = 0 := by
  ext n
  simp [coeff_truncTotal_eq_ite]

lemma truncTotal_smul {a : R} : (a • p).truncTotal n = a • p.truncTotal n := by
  ext
  simp [coeff_truncTotal_eq_ite]

lemma truncTotal_degree_one : p.truncTotal 1 = MvPolynomial.C p.constantCoeff := by
  classical
  ext n
  simp [coeff_truncTotal_eq_ite]
  by_cases! h : n = 0
  · simp [h]
  have : n.degree ≠ 0 := by
    by_contra! hc
    exact h (n.degree_eq_zero_iff.mp hc)
  rw [if_neg this, if_neg h.symm]

@[simp]
lemma truncTotal_X_of_lt {i : σ} (hn : 1 < n) : (X i (R := R)).truncTotal n = MvPolynomial.X i := by
  classical
  ext d
  by_cases hd : d = Finsupp.single i 1
  · simp [coeff_truncTotal_eq_ite, MvPolynomial.coeff_X', hd, Finsupp.degree_single, hn]
  · have hdsym : Finsupp.single i 1 ≠ d := fun h => hd h.symm
    simp [coeff_truncTotal_eq_ite, MvPolynomial.coeff_X', MvPowerSeries.coeff_X, hdsym]
    intro _ h
    exact (hd h).elim

-- `truncTotal_eq_sum` is now in mathlib (`Mathlib.RingTheory.MvPowerSeries.Trunc`).

theorem truncTotal_succ_eq : p.truncTotal n.succ =
    p.truncTotal n + p.homogeneousComponent n := by
  rw [truncTotal_eq_sum, sum_range_succ, ← truncTotal_eq_sum]

lemma truncTotal_homogeneous_same : (p.homogeneousComponent n).truncTotal n = 0 := by
  ext d
  simp [coeff_truncTotal_eq_ite, coeff_homogeneousComponent]
  grind

lemma constantCoeff_eq_of_truncTotal_two_eq {q : MvPowerSeries σ R}
    (h : p.truncTotal 2 = q.truncTotal 2) :
    p.constantCoeff = q.constantCoeff := calc
  _ = (p.truncTotal 2).constantCoeff := by simp [constantCoeff_truncTotal_eq_ite]
  _ = _ := by simp [h, constantCoeff_truncTotal_eq_ite]

lemma truncTotal_two_eq_of_constantCoeff_eq_zero_of_homogeneousComponent_one_eq
    {p q : MvPowerSeries σ R} (hp : p.constantCoeff = 0)
    (hq : q.constantCoeff = 0) (h : p.homogeneousComponent 1 = q.homogeneousComponent 1) :
    p.truncTotal 2 = q.truncTotal 2 := by
  ext d
  by_cases hd : d.degree < 2
  · rw [coeff_truncTotal _ hd, coeff_truncTotal _ hd]
    rcases show d.degree = 0 ∨ d.degree = 1 by omega with hd0 | hd1
    · have hd_zero : d = 0 := d.degree_eq_zero_iff.mp hd0
      simp [hd_zero, hp, hq]
    · have hcoeff := congr_fun h d
      change coeff d (homogeneousComponent 1 p) =
        coeff d (homogeneousComponent 1 q) at hcoeff
      rw [coeff_homogeneousComponent, if_pos hd1, coeff_homogeneousComponent,
        if_pos hd1] at hcoeff
      exact hcoeff
  · simp [coeff_truncTotal_eq_ite, hd]

omit [Finite σ] in
lemma homogeneousComponent_one_eq_self_of_constantCoeff_eq_zero_of_coeff_zero_of_one_lt_degree
    {p : MvPowerSeries σ R} (h0 : p.constantCoeff = 0)
    (hgt : ∀ d : σ →₀ ℕ, 1 < d.degree → coeff d p = 0) :
    p.homogeneousComponent 1 = p := by
  ext d
  by_cases hd : d.degree = 1
  · simp [coeff_homogeneousComponent, hd]
  · rw [coeff_homogeneousComponent, if_neg hd]
    rcases Nat.lt_or_gt_of_ne hd with hd0 | hlt
    · have hd_zero : d = 0 := d.degree_eq_zero_iff.mp (by omega)
      simp [hd_zero, h0]
    · exact (hgt d hlt).symm

lemma eq_of_forall_truncTotal_eq {f g : MvPowerSeries σ R} :
    f = g ↔ ∀ k, f.truncTotal k = g.truncTotal k := by
  constructor
  · intro h k
    rw [h]
  · intro h
    ext d
    have hd : d.degree < d.degree + 1 := Nat.lt_succ_self _
    rw [← coeff_truncTotal _ hd, h (d.degree + 1), coeff_truncTotal _ hd]

lemma _root_.FormalGroup.truncTotal_two {F : FormalGroup R} :
    F.toPowerSeries.truncTotal 2 = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  ext n
  by_cases hn : n.degree < 2
  · rw [coeff_truncTotal _ hn]
    rcases show n.degree = 0 ∨ n.degree = 1 by omega with hn0 | hn1
    · have hn_zero : n = 0 := (Finsupp.degree_eq_zero_iff n).mp hn0
      simp [hn_zero, F.zero_constantCoeff, MvPolynomial.coeff_X']
    · have hn_single : ∃ i : Fin 2, n = Finsupp.single i 1 := (Finsupp.sum_eq_one_iff n).mp hn1
      rcases hn_single with ⟨i, rfl⟩
      fin_cases i
      · have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
          intro h
          have := DFunLike.congr_fun h (1 : Fin 2)
          simp at this
        simp [F.lin_coeff_X, MvPolynomial.coeff_X', hne]
      · have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
          intro h
          have := DFunLike.congr_fun h (0 : Fin 2)
          simp at this
        simp [F.lin_coeff_Y, MvPolynomial.coeff_X', hne]
  · rw [coeff_truncTotal_eq_zero _ (not_lt.mp hn)]
    have hn0 : Finsupp.single (0 : Fin 2) 1 ≠ n := fun h => by simp [← h] at hn
    have hn1 : Finsupp.single (1 : Fin 2) 1 ≠ n := fun h => by simp [← h] at hn
    simp [MvPolynomial.coeff_X', hn0, hn1]

end

-- The `truncTotal`/`subst` interaction lemmas below are now in mathlib
-- (`Mathlib.RingTheory.MvPowerSeries.Substitution`), under new names. We keep the old names as
-- aliases so that the rest of this project is unaffected.

alias HasSubst.truncTotal_toMvPowerSeries := HasSubst.truncTotal

alias truncTotal_subst_eq_truncTotal_right_of_le :=
  truncTotal_subst_eq_truncTotal_subst_truncTotal_of_le

alias truncTotal_subst_eq_subst_sum := truncTotal_subst_eq_truncTotal_subst_sum

alias truncTotal_subst_eq_sum_subst := truncTotal_subst_eq_truncTotal_sum_subst

alias truncTotal_subst_eq_truncTotal_left := truncTotal_subst_eq_truncTotal_truncTotal_subst

alias truncTotal_subst_eq_sum_subst_of_le :=
  truncTotal_subst_eq_truncTotal_sum_subst_truncTotal_of_le

alias truncTotal_subst_eq_sum := truncTotal_subst_eq_truncTotal_sum_subst_truncTotal

end MvPowerSeries

namespace PowerSeries

variable {R S σ τ : Type*} [CommRing R] [CommRing S] {f : PowerSeries R} {a b : MvPowerSeries σ S}
  {n : ℕ} [Algebra R S]

lemma trunc_eq_truncTotal :
    (MvPolynomial.uniqueAlgEquiv _ Unit).symm (f.trunc n) = MvPowerSeries.truncTotal n f := by
  ext d
  rw [MvPolynomial.coeff_uniqueAlgEquiv_symm, coeff_trunc]
  have hd : d default = d.degree := by
    rw [Finsupp.unique_single d]
    simp [Finsupp.degree_single]
  simp [MvPowerSeries.coeff_truncTotal_eq_ite, hd, PowerSeries.coeff_def hd]

lemma truncTotal_subst [Finite σ] (ha : PowerSeries.HasSubst a) :
    (f.subst a).truncTotal n = (f.subst (a.truncTotal n)).truncTotal n := by
  rw [subst, MvPowerSeries.truncTotal_subst_eq_truncTotal_right_of_le ha.const fun _ ↦ le_rfl,
    subst]

lemma truncTotal_subst_eq_trunc [Finite σ] (ha : a.constantCoeff = 0) :
    (f.subst a).truncTotal n = ((f.trunc n).toPowerSeries.subst a).truncTotal n := by
  rw [subst, MvPowerSeries.truncTotal_subst_eq_truncTotal_left (fun _ => ha)]
  congr
  ext d
  rw [Polynomial.coeff_coe, coeff_trunc, coeff, MvPolynomial.coeff_coe]
  simp [MvPowerSeries.coeff_truncTotal_eq_ite]

lemma constantCoeff_toMvPowerSeries {p : PowerSeries R} (hp : p.constantCoeff = 0) :
    ∀ i : σ, (p.toMvPowerSeries i).constantCoeff = 0 := by
  intro i
  rw [PowerSeries.toMvPowerSeries_apply,
    PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _ hp]

lemma homogeneousComponent_one_toMvPowerSeries (p : PowerSeries R) (i : σ) :
    (p.toMvPowerSeries i).homogeneousComponent 1 = p.coeff 1 • MvPowerSeries.X i := by
  classical
  ext d
  by_cases hdi : d = Finsupp.single i 1
  · simp [MvPowerSeries.coeff_homogeneousComponent, PowerSeries.toMvPowerSeries_apply,
      PowerSeries.coeff_subst_single, hdi]
  · have haux : ¬(d.degree = 1 ∧ d = Finsupp.single i (d i)) := by
      rintro ⟨hd, hd'⟩
      apply hdi
      rw [hd']
      congr
      rw [hd', Finsupp.degree_single] at hd
      exact hd
    by_cases hd1 : d.degree = 1
    · have hd' : ¬ d = Finsupp.single i (d i) := fun hd' => haux ⟨hd1, hd'⟩
      rw [MvPowerSeries.coeff_homogeneousComponent, PowerSeries.toMvPowerSeries_apply,
        PowerSeries.coeff_subst_single, if_pos hd1, if_neg hd']
      simp [MvPowerSeries.coeff_X, hdi]
    · rw [MvPowerSeries.coeff_homogeneousComponent, PowerSeries.toMvPowerSeries_apply,
        PowerSeries.coeff_subst_single, if_neg hd1]
      simp [MvPowerSeries.coeff_X, hdi]

lemma homogeneous_subst_add (hf : f.constantCoeff = 0) (ha : a.constantCoeff = 0)
    (hn : n ≠ 0) :
    (f.subst (a + b.homogeneousComponent n)).homogeneousComponent n =
      (f.subst a).homogeneousComponent n + f.coeff 1 • b.homogeneousComponent n := by
  let H := b.homogeneousComponent n
  have hH0 : H.constantCoeff = 0 := by
    simp +contextual [← MvPowerSeries.coeff_zero_eq_constantCoeff, H,
      MvPowerSeries.coeff_homogeneousComponent, hn.symm]
  have hsubst_add : HasSubst (a + H) := HasSubst.of_constantCoeff_zero (by simp [ha, hH0])
  have hsubst_a : PowerSeries.HasSubst a := HasSubst.of_constantCoeff_zero ha
  have hpow_eq {d : σ →₀ ℕ} (hd : d.degree = n) (k : ℕ) (hk : 2 ≤ k) :
      MvPowerSeries.coeff d ((a + H) ^ k) = MvPowerSeries.coeff d (a ^ k) := by
    let Q : MvPowerSeries σ S :=
      ∑ i ∈ Finset.range k, (a + H) ^ i * a ^ (k - 1 - i)
    have hQ0 : Q.constantCoeff = 0 := by
      simp only [Q, map_sum, map_mul, map_pow]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_lt : i < k := Finset.mem_range.mp hi
      by_cases hi0 : i = 0
      · have hpos : 0 < k - 1 - i := by
          rw [hi0, tsub_zero]
          exact Nat.sub_pos_of_lt (lt_of_lt_of_le Nat.one_lt_two hk)
        simpa [hi0, ha] using (zero_pow hpos.ne' : (0 : S) ^ (k - 1 - i) = 0)
      · have hpos : 0 < i := Nat.pos_of_ne_zero hi0
        simp [ha, hH0, zero_pow hpos.ne']
    have hH_order : (n : ℕ∞) ≤ H.order := by
      refine MvPowerSeries.nat_le_order fun e he => ?_
      rw [MvPowerSeries.coeff_homogeneousComponent]
      exact if_neg (ne_of_lt he)
    have hQ_order : (1 : ℕ∞) ≤ Q.order :=
      MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hQ0
    have hprod_order : (n + 1 : ℕ∞) ≤ (H * Q).order := by
      calc
        (n + 1 : ℕ∞) = (n : ℕ∞) + (1 : ℕ∞) := by norm_num
        _ ≤ H.order + Q.order := add_le_add hH_order hQ_order
        _ ≤ (H * Q).order := MvPowerSeries.order_mul_ge
    have hdiff : (a + H) ^ k - a ^ k = H * Q := by
      have hgeom := (Commute.all (a + H) a).mul_geom_sum₂ k
      simpa [Q, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hgeom.symm
    rw [← sub_eq_zero, ← map_sub, hdiff]
    exact MvPowerSeries.coeff_of_lt_order (by
      rw [hd]
      exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) hprod_order)
  ext d
  simp [MvPowerSeries.coeff_homogeneousComponent]
  by_cases h : d.degree = n
  · simp_rw [if_pos h]
    rw [PowerSeries.coeff_subst hsubst_add, PowerSeries.coeff_subst hsubst_a]
    have hterm (k : ℕ) :
        f.coeff k • MvPowerSeries.coeff d ((a + H) ^ k) =
          f.coeff k • MvPowerSeries.coeff d (a ^ k) +
            (if k = 1 then f.coeff 1 • MvPowerSeries.coeff d H else 0) := by
      rcases lt_or_ge k 2 with hk | hk
      · obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hk)
        · simp [PowerSeries.coeff_zero_eq_constantCoeff, hf]
        · simp [H]
      · rw [hpow_eq h k hk]
        simp [show k ≠ 1 by exact ne_of_gt (lt_of_lt_of_le Nat.one_lt_two hk)]
    calc
      finsum (fun k : ℕ => f.coeff k • MvPowerSeries.coeff d ((a + H) ^ k))
          = finsum (fun k : ℕ =>
              f.coeff k • MvPowerSeries.coeff d (a ^ k) +
                (if k = 1 then f.coeff 1 • MvPowerSeries.coeff d H else 0)) := by
            exact finsum_congr hterm
      _ = finsum (fun k : ℕ => f.coeff k • MvPowerSeries.coeff d (a ^ k)) +
            finsum (fun k : ℕ => if k = 1 then f.coeff 1 • MvPowerSeries.coeff d H else 0) := by
            rw [finsum_add_distrib]
            · exact PowerSeries.coeff_subst_finite hsubst_a f d
            · rw [Function.HasFiniteSupport]
              refine (Set.finite_singleton 1).subset ?_
              intro k hk
              simp only [Function.mem_support, ne_eq] at hk ⊢
              by_contra hk1
              exact hk (by simp [show k ≠ 1 by simpa using hk1])
      _ = finsum (fun k : ℕ => f.coeff k • MvPowerSeries.coeff d (a ^ k)) +
            f.coeff 1 • MvPowerSeries.coeff d H := by
            congr 1
            rw [finsum_eq_single (a := 1)]
            · simp
            · intro k hk
              simp [hk]
      _ = finsum (fun k : ℕ => f.coeff k • MvPowerSeries.coeff d (a ^ k)) +
            f.coeff 1 • MvPowerSeries.coeff d b := by
            simp [H, MvPowerSeries.coeff_homogeneousComponent, h]
  simp [if_neg h]

end PowerSeries
