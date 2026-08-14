module

public import FormalGroupLaws.ForMathlib.Trunc
public import FormalGroupLaws.ForMathlib.MvPowerSeries
public import Mathlib.RingTheory.MvPowerSeries.Trunc
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Uniqueness of an intertwining multivariate power series

This is the base-ring-agnostic core of the uniqueness half of the Lubin–Tate constructive lemma.
`FormalGroupLaws.LubinTateTheory.ConstructiveLem` proves the same statements for `f g : 𝓕 π` over
`𝒪[K]`; the arguments only ever use that the two series have zero constant term and linear
coefficient `π`, so everything is stated here for an arbitrary commutative ring `R`, an element
`r : R` and series `A B : R⟦X⟧` with `constantCoeff = 0` and `coeff 1 = r`.

The main result is `MvPowerSeries.eq_of_subst_eq_subst`: over a domain, a multivariate `G` with
zero constant term satisfying `A ∘ G = G ∘ (B(X_s))_s` is determined by its part of total
degree `< 2`, provided `r ≠ 0` and no power `r ^ m` (`m ≥ 1`) equals `1`.
-/

@[expose] public section

noncomputable section

open MvPowerSeries Classical

namespace MvPowerSeries

variable {R σ : Type*} [CommRing R] {r : R} {A B : PowerSeries R}

section Homogeneous

variable [Finite σ]

/-- **Substituting `B` into each variable multiplies a homogeneous part of degree `k` by `r ^ k`.**
This is `FormalGroup.LubinTate.homogeneous_subst_eq_homogeneous` with the base ring `𝒪[K]` and the
series `g : 𝓕 π` replaced by an arbitrary `B` with `constantCoeff B = 0` and `coeff 1 B = r`. -/
lemma homogeneousComponent_subst_toMvPowerSeries (hB0 : PowerSeries.constantCoeff B = 0)
    (hB1 : PowerSeries.coeff 1 B = r) {k : ℕ} {F : MvPowerSeries σ R} :
    homogeneousComponent k ((F.homogeneousComponent k).subst (B.toMvPowerSeries ·)) =
      r ^ k • homogeneousComponent k F := by
  have hlin (i : σ) : (B.toMvPowerSeries i).homogeneousComponent 1 = r • X i := by
    simpa [hB1] using PowerSeries.homogeneousComponent_one_toMvPowerSeries B i
  have hconst (i : σ) : (B.toMvPowerSeries i).constantCoeff = 0 :=
    PowerSeries.constantCoeff_toMvPowerSeries hB0 i
  have hpow_hom (i : σ) (e : ℕ) :
      homogeneousComponent e ((B.toMvPowerSeries i) ^ e) = (r • X i : MvPowerSeries σ R) ^ e := by
    induction e with
    | zero =>
      ext d
      by_cases hd : d = 0
      · simp [coeff_homogeneousComponent, hd]
      · have hdeg : d.degree ≠ 0 := fun h => hd (d.degree_eq_zero_iff.mp h)
        simp [coeff_homogeneousComponent, hdeg, coeff_one, hd]
    | succ e ih =>
      rw [pow_succ, pow_succ, homogeneousComponent_mul_of_le_order
        (le_order_pow_of_constantCoeff_eq_zero e (hconst i))
        (one_le_order_iff_constCoeff_eq_zero.mpr (hconst i)), ih, hlin]
  have hprod_order (n : σ →₀ ℕ) :
      (n.degree : ℕ∞) ≤ (n.prod fun i e => (B.toMvPowerSeries i) ^ e).order := by
    rw [Finsupp.prod]
    calc
      (n.degree : ℕ∞) = ↑(∑ i ∈ n.support, n i) := by rw [Finsupp.degree_apply]
      _ ≤ ∑ i ∈ n.support, ((B.toMvPowerSeries i) ^ n i).order := by
        exact_mod_cast Finset.sum_le_sum fun i _ =>
          le_order_pow_of_constantCoeff_eq_zero (n i) (hconst i)
      _ ≤ _ := le_order_prod _ n.support
  have hprod_hom (n : σ →₀ ℕ) :
      homogeneousComponent n.degree (n.prod fun i e => (B.toMvPowerSeries i) ^ e) =
        n.prod fun i e => (r • X i : MvPowerSeries σ R) ^ e := by
    induction n using Finsupp.induction₂ with
    | zero =>
      ext d
      by_cases hd : d = 0
      · simp [Finsupp.prod, coeff_homogeneousComponent, hd]
      · have hdeg : d.degree ≠ 0 := fun h => hd (d.degree_eq_zero_iff.mp h)
        simp [Finsupp.prod, coeff_homogeneousComponent, hdeg, coeff_one, hd]
    | add_single i e n he hni ih =>
      rw [map_add, Finsupp.degree_single]
      rw [Finsupp.prod_add_index_of_disjoint, Finsupp.prod_add_index_of_disjoint,
        Finsupp.prod_single_index, Finsupp.prod_single_index]
      · rw [homogeneousComponent_mul_of_le_order (hprod_order n)
          (le_order_pow_of_constantCoeff_eq_zero e (hconst i)), ih, hpow_hom]
      all_goals simp [he, hni]
  have hsubst_hom :
      homogeneousComponent k ((F.homogeneousComponent k).subst (B.toMvPowerSeries ·)) =
        homogeneousComponent k
          ((F.homogeneousComponent k).subst ((Function.const σ r) • X)) := by
    ext d
    by_cases hd : d.degree = k
    · rw [coeff_homogeneousComponent, coeff_homogeneousComponent, if_pos hd, if_pos hd,
        coeff_subst (hasSubst_of_constantCoeff_zero hconst),
        coeff_subst (HasSubst.smul_X (Function.const σ r))]
      refine finsum_congr fun n : σ →₀ ℕ => ?_
      by_cases hn : n.degree = k
      · have hdn : d.degree = n.degree := by rw [hd, hn]
        have hcoeff := congr_fun (hprod_hom n) d
        change coeff d (homogeneousComponent n.degree
            (n.prod fun i e => (B.toMvPowerSeries i) ^ e)) =
          coeff d (n.prod fun i e => (r • X i : MvPowerSeries σ R) ^ e) at hcoeff
        rw [coeff_homogeneousComponent, if_pos hdn] at hcoeff
        rw [coeff_homogeneousComponent, if_pos hn, hcoeff]
        simp [Function.const_apply]
      · simp [coeff_homogeneousComponent, hn]
    · rw [coeff_homogeneousComponent, coeff_homogeneousComponent, if_neg hd, if_neg hd]
  rw [hsubst_hom, ← MvPowerSeries.rescale_eq_subst
    (Function.const σ r) (F.homogeneousComponent k)]
  have hsupp : ∀ d ∈ (F.homogeneousComponent k).support, d.degree = k := by
    intro d hd
    by_contra hne
    refine hd ?_
    change coeff d (homogeneousComponent k F) = 0
    simp [coeff_homogeneousComponent, hne]
  rw [MvPowerSeries.rescale_homogeneous_eq_smul hsupp]
  ext d
  simp +contextual [coeff_homogeneousComponent]

end Homogeneous

section Aux

variable [Finite σ]

/-- `A(G) = A(G_k) + r · Δ_{k+1}  (mod deg k+2)`, where `Δ_{k+1}` is the degree-`k+1` homogeneous
part of `G`. Generalises `FormalGroup.LubinTate.truncTotal_subst_aux`. -/
lemma truncTotal_subst_left (hA0 : PowerSeries.constantCoeff A = 0)
    (hA1 : PowerSeries.coeff 1 A = r) {G : MvPowerSeries σ R} (k : ℕ)
    (hG : G.constantCoeff = 0) :
    ((A.subst G).truncTotal (k.succ + 1)).toMvPowerSeries =
      ((A.subst (G.truncTotal k.succ).toMvPowerSeries).truncTotal
        (k.succ + 1)).toMvPowerSeries + C r * G.homogeneousComponent k.succ := by
  rw [PowerSeries.truncTotal_subst _, truncTotal_succ_eq G, truncTotal_succ_eq,
    PowerSeries.homogeneous_subst_add hA0 _ k.succ_ne_zero,
      PowerSeries.truncTotal_subst _, map_add,
      truncTotal_homogeneous_same, _root_.add_zero, hA1, smul_eq_C_mul,
      ← _root_.add_assoc, add_left_inj]
  · conv_rhs => rw [truncTotal_succ_eq]
    congr! 4
    ext d
    simp [coeff_truncTotal_eq_ite]
    grind
  · exact PowerSeries.HasSubst.of_constantCoeff_zero <| by
      simpa [← coeff_zero_eq_constantCoeff, map_add, MvPolynomial.coeff_coe,
        coeff_homogeneousComponent, coeff_truncTotal_eq_ite]
  · simp [← coeff_zero_eq_constantCoeff_apply, ← MvPolynomial.constantCoeff_eq,
      constantCoeff_truncTotal_eq_ite, hG]
  · exact PowerSeries.HasSubst.of_constantCoeff_zero hG

/-- `G(B) = G_k(B) + r^{k+1} · Δ_{k+1}  (mod deg k+2)`.
Generalises `FormalGroup.LubinTate.truncTotal_subst_aux₂`. -/
lemma truncTotal_subst_right (hB0 : PowerSeries.constantCoeff B = 0)
    (hB1 : PowerSeries.coeff 1 B = r) {G : MvPowerSeries σ R} (k : ℕ) :
    ((G.subst (B.toMvPowerSeries ·)).truncTotal (k.succ + 1)).toMvPowerSeries =
      (((G.truncTotal k.succ).toMvPowerSeries.subst
        (B.toMvPowerSeries ·)).truncTotal (k.succ + 1)).toMvPowerSeries +
          C (r ^ k.succ) * G.homogeneousComponent k.succ := by
  have hasSubst_aux : HasSubst fun (i : σ) ↦ (PowerSeries.toMvPowerSeries i) B :=
    hasSubst_of_constantCoeff_zero (PowerSeries.constantCoeff_toMvPowerSeries hB0)
  rw [truncTotal_subst_eq_truncTotal_left (PowerSeries.constantCoeff_toMvPowerSeries hB0),
      truncTotal_succ_eq G, subst_add hasSubst_aux, map_add, MvPolynomial.coe_add]
  nth_rw 3 [truncTotal_succ_eq]
  nth_rw 2 [truncTotal_subst_eq_truncTotal_left
    (PowerSeries.constantCoeff_toMvPowerSeries hB0), ← substAlgHom_apply hasSubst_aux]
  rw [truncTotal_homogeneous_same, MvPolynomial.coe_zero, map_zero, map_zero, MvPolynomial.coe_zero,
    _root_.zero_add, add_right_inj,
    homogeneousComponent_subst_toMvPowerSeries hB0 hB1, smul_eq_C_mul]

/-- Combining the two: `(r - r^{k+1}) · Δ_{k+1}` is determined by `G` truncated at degree `k+1`.
Generalises `FormalGroup.LubinTate.contructive_lemma_unique_aux`. -/
lemma sub_mul_homogeneousComponent_eq (hA0 : PowerSeries.constantCoeff A = 0)
    (hA1 : PowerSeries.coeff 1 A = r) (hB0 : PowerSeries.constantCoeff B = 0)
    (hB1 : PowerSeries.coeff 1 B = r) (k : ℕ) {G : MvPowerSeries σ R}
    (hG : G.constantCoeff = 0)
    (h_subst : A.subst G = G.subst (B.toMvPowerSeries ·)) :
    (C r - C (r ^ (k + 1))) * G.homogeneousComponent (k + 1) =
      (((G.truncTotal k.succ).toMvPowerSeries.subst
        (B.toMvPowerSeries ·)).truncTotal (k.succ + 1)).toMvPowerSeries -
          ((A.subst (G.truncTotal k.succ).toMvPowerSeries).truncTotal
            (k.succ + 1)).toMvPowerSeries := by
  rw [sub_mul, ← sub_eq_of_eq_add' (truncTotal_subst_left hA0 hA1 k hG),
    ← sub_eq_of_eq_add' (truncTotal_subst_right hB0 hB1 k), h_subst]
  ring

end Aux

section Unique

variable [Finite σ] [IsDomain R]

omit [Finite σ] in
/-- Cancelling a nonzero constant. -/
lemma cancel_C_mul' {a : R} (ha : a ≠ 0) {F G : MvPowerSeries σ R} (h : C a * F = C a * G) :
    F = G := by
  have hFG : C a * (F - G) = 0 := by rw [mul_sub, sub_eq_zero, h]
  have ha' : C a (σ := σ) ≠ 0 := fun hc => ha (C_injective (by rw [hc, map_zero]))
  exact sub_eq_zero.mp <| eq_zero_of_ne_zero_of_mul_left_eq_zero ha' hFG

/-- **Uniqueness of an intertwining series.** Over a domain, a multivariate `G` with zero constant
term satisfying `A ∘ G = G ∘ (B(X_s))_s` is determined by its total-degree-`< 2` part, as soon as
the common linear coefficient `r` of `A` and `B` satisfies `r ≠ 0` and `r ^ m ≠ 1` for `m ≥ 1`.

This is the base-ring-agnostic form of `FormalGroup.LubinTate.constructive_lemma_unique`: the
induction compares homogeneous components of degree `k + 1`, where the left substitution
contributes `r · Δ_{k+1}` and the right one `r^{k+1} · Δ_{k+1}`, so `Δ_{k+1}` is pinned down by
cancelling `r - r^{k+1} = r(1 - r^k) ≠ 0`. -/
theorem eq_of_subst_eq_subst (hr0 : r ≠ 0) (hrne : ∀ m, 1 ≤ m → r ^ m ≠ 1)
    (hA0 : PowerSeries.constantCoeff A = 0) (hA1 : PowerSeries.coeff 1 A = r)
    (hB0 : PowerSeries.constantCoeff B = 0) (hB1 : PowerSeries.coeff 1 B = r)
    {G₁ G₂ : MvPowerSeries σ R} (hG₁ : G₁.constantCoeff = 0)
    (h_trunc : G₁.truncTotal 2 = G₂.truncTotal 2)
    (h₁ : A.subst G₁ = G₁.subst (B.toMvPowerSeries ·))
    (h₂ : A.subst G₂ = G₂.subst (B.toMvPowerSeries ·)) :
    G₁ = G₂ := by
  have hG₂ : G₂.constantCoeff = 0 := by
    rw [← constantCoeff_eq_of_truncTotal_two_eq _ h_trunc, hG₁]
  have key : ∀ n : ℕ, G₁.truncTotal (n + 1) = G₂.truncTotal (n + 1) := by
    intro n
    induction n using Nat.caseStrongRecOn with
    | zero => simp [truncTotal_degree_one, constantCoeff_eq_of_truncTotal_two_eq _ h_trunc]
    | ind n ih =>
      by_cases! hn : n = 0
      · simp [hn, h_trunc]
      have hinj {s t : MvPolynomial σ R} : s.toMvPowerSeries = t.toMvPowerSeries → s = t :=
        fun h ↦ MvPolynomial.ext s t (congrFun h)
      apply hinj
      rw [truncTotal_succ_eq, truncTotal_succ_eq G₂, ih _ (le_refl n), add_right_inj]
      obtain eq₁ := sub_mul_homogeneousComponent_eq hA0 hA1 hB0 hB1 n hG₁ h₁
      obtain eq₂ := sub_mul_homogeneousComponent_eq hA0 hA1 hB0 hB1 n hG₂ h₂
      rw [ih _ (refl n), ← eq₂, ← map_sub] at eq₁
      have hne : r - r ^ (n + 1) ≠ 0 := by
        have hfac : r - r ^ (n + 1) = r * (1 - r ^ n) := by rw [pow_succ']; ring
        rw [hfac]
        exact mul_ne_zero hr0 (sub_ne_zero.mpr fun hc => hrne n (by omega) hc.symm)
      exact cancel_C_mul' hne eq₁
  ext d : 1
  rw [← coeff_truncTotal _ (lt_add_one _), key, coeff_truncTotal _ (lt_add_one _)]

end Unique

end MvPowerSeries
