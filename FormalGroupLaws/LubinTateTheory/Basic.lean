module

public import FormalGroupLaws.Basic
public import FormalGroupLaws.LubinTateTheory.ConstructiveLem
public import FormalGroupLaws.AddInverse
public import Mathlib.RingTheory.Valuation.Extension

@[expose] public section

noncomputable section

open ValuativeRel MvPowerSeries Classical Finsupp

namespace FormalGroup.LubinTate

section

variable {K σ : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {π : (valuation K).Uniformizer}

variable (f g h : LubinTate.𝓕 π)

name_power_vars X₀, X₁, X₂ over 𝒪[K]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
@[simp]
lemma L_one : (L (equivFunOnFinite.symm (1 : Fin 2 → 𝒪[K]))).toMvPowerSeries = X 0 + X 1 := by
  simp [L, MvPolynomial.sumSMulX, linearCombination, Finsupp.sum]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
-- @[simp]
lemma L_one' :
    (L (equivFunOnFinite.symm (1 : Fin 2 → 𝒪[K]))) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  simp [L, MvPolynomial.sumSMulX, linearCombination, Finsupp.sum]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
lemma L_two : (L (equivFunOnFinite.symm (1 : Fin 3 → 𝒪[K]))) = MvPolynomial.X 0 +
    MvPolynomial.X 1 + MvPolynomial.X 2 := by
  simp [L, MvPolynomial.sumSMulX, linearCombination, Finsupp.sum, Fin.sum_univ_three]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
lemma L_single {a : 𝒪[K]} : (L (single () a)) = a • MvPolynomial.X () := by
  simp [L, MvPolynomial.sumSMulX]

lemma assoc_truncTotal_left :
    let Φ := Phi f f (equivFunOnFinite.symm 1)
    (Φ.subst ![Φ.subst ![X₀, X₁], X₂]).truncTotal 2 =
      (Phi f f (equivFunOnFinite.symm 1)).truncTotal 2 := by
  intro Φ
  have : Φ = Phi f f (equivFunOnFinite.symm 1) := rfl
  rw [this, truncTotal_subst, Phi_truncTotal_two, L_one]
  have aux : (fun i ↦ ((truncTotal 2) (![subst ![X₀, X₁]
    (Phi f f (equivFunOnFinite.symm 1)), X₂] i)).toMvPowerSeries) = ![X₀ + X₁, X₂] := by
    funext i; fin_cases i
    · simp [truncTotal_subst_eq_truncTotal_left, Phi_truncTotal_two, L_one,
        subst_add HasSubst.X_X, subst_X HasSubst.X_X]
    · simp
  · simp [aux, subst_add, hasSubst_of_constantCoeff_zero, Phi_truncTotal_two, L_two]
  · simp [constantCoeff_subst_eq_zero, hasSubst_of_constantCoeff_zero]

lemma assoc_truncTotal_right :
    let Φ := Phi f f (equivFunOnFinite.symm 1)
    (Φ.subst ![X₀, Φ.subst ![X₁, X₂]]).truncTotal 2 =
      (Phi f f (equivFunOnFinite.symm 1)).truncTotal 2 := by
  intro Φ
  have : Φ = Phi f f (equivFunOnFinite.symm 1) := rfl
  rw [this, truncTotal_subst, Phi_truncTotal_two, L_one]
  have aux : (fun i ↦ ↑((truncTotal 2) (![X₀, subst ![X₁, X₂]
    (Phi f f (equivFunOnFinite.symm 1))] i))) = ![X₀, X₁ + X₂] := by
    funext i; fin_cases i
    · simp
    · simp [truncTotal_subst_eq_truncTotal_left, Phi_truncTotal_two, L_one,
        subst_add HasSubst.X_X, subst_X HasSubst.X_X]
  · simp [aux, subst_add, Phi_truncTotal_two, L_two, subst_X, hasSubst_of_constantCoeff_zero,
      _root_.add_assoc]
  · simp [constantCoeff_subst_eq_zero, hasSubst_of_constantCoeff_zero]

lemma f_Phi_eq_Phi_f {p q : MvPowerSeries σ 𝒪[K]} (h : HasSubst ![p, q]) :
    let Φ := Phi f f (equivFunOnFinite.symm 1)
    f.toPowerSeries.subst (Φ.subst ![p, q]) =
      Φ.subst ![f.toPowerSeries.subst p, f.toPowerSeries.subst q] := by
  intro _
  rw [PowerSeries.subst, ← subst_comp_subst_apply _ h, ← PowerSeries.subst,
    constructive_lemma f f (equivFunOnFinite.symm 1), subst_comp_subst_apply _ h]
  congr! 2 with i
  fin_cases i <;> simp [PowerSeries.toMvPowerSeries_val _ h]
  · exact PowerSeries.HasSubst.toMvPowerSeries constantCoeff_F
  · exact hasSubst_of_constantCoeff_zero (congrFun rfl)

lemma subst_left :
    let Φ := Phi f f (equivFunOnFinite.symm 1)
    let Φ₁ := Φ.subst ![Φ.subst ![X₀, X₁], X₂]
    f.toPowerSeries.subst Φ₁ = Φ₁.subst (f.toPowerSeries.toMvPowerSeries · ) := by
  intro Φ Φ₁
  obtain h1 := PowerSeries.HasSubst.toMvPowerSeries (σ := Fin 3) (constantCoeff_F (f := f))
  rw [f_Phi_eq_Phi_f f (HasSubst.cons_subst_zero_left _ _ _ rfl), f_Phi_eq_Phi_f f (HasSubst.X_X), subst_comp_subst_apply
    (HasSubst.cons_subst_zero_left _ _ _ rfl) h1]
  congr! 2 with i
  fin_cases i
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
    rw [subst_comp_subst_apply HasSubst.X_X h1]
    congr! 2 with j
    fin_cases j <;>
    simp [← PowerSeries.toMvPowerSeries_apply, subst_X, h1]
  · simp [← PowerSeries.toMvPowerSeries_apply, subst_X, h1]

lemma subst_right :
    let Φ := Phi f f (equivFunOnFinite.symm 1)
    let Φ₁ := Φ.subst ![X₀, Φ.subst ![X₁, X₂]]
    f.toPowerSeries.subst Φ₁ = Φ₁.subst (f.toPowerSeries.toMvPowerSeries · ) := by
  intro Φ Φ₁
  obtain h1 := PowerSeries.HasSubst.toMvPowerSeries (σ := Fin 3) (constantCoeff_F (f := f))
  rw [f_Phi_eq_Phi_f f (HasSubst.cons_subst_zero_right _ _ _ rfl), f_Phi_eq_Phi_f f (HasSubst.X_X), subst_comp_subst_apply
    (HasSubst.cons_subst_zero_right _ _ _ rfl) h1]
  congr! 2 with i
  fin_cases i
  · simp [← PowerSeries.toMvPowerSeries_apply, subst_X, h1]
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, subst_comp_subst_apply HasSubst.X_X h1]
    congr! 2 with j
    fin_cases j <;>
    simp [← PowerSeries.toMvPowerSeries_apply, subst_X, h1]

/-- Lubin-Tate formal group law related to `f : 𝓕 π`, namely a multivariate power series $F$
with two variable such that $f(F(X,Y)) = F(f(X), f(Y))$. -/
def formalGroup : FormalGroup 𝒪[K] where
  toPowerSeries := Phi f f (equivFunOnFinite.symm 1)
  zero_constantCoeff := LubinTate.constantCoeff_Phi ..
  lin_coeff_X := calc
    _ = ((LubinTate.Phi f f (equivFunOnFinite.symm 1)).truncTotal 2).coeff
      (single (0 : Fin 2) 1) := by simp [coeff_truncTotal_eq_ite]
    _ = _ := by
      simp [Phi_truncTotal_two, L, MvPolynomial.sumSMulX, linearCombination, Finsupp.sum]
  lin_coeff_Y := calc
    _ = ((LubinTate.Phi f f (equivFunOnFinite.symm 1)).truncTotal 2).coeff
      (single (1 : Fin 2) 1) := by simp [coeff_truncTotal_eq_ite]
    _ = _ := by
      simp [Phi_truncTotal_two, L, MvPolynomial.sumSMulX, linearCombination, Finsupp.sum]
  assoc := by
    rw [constructive_lemma_unique _ _ _ (assoc_truncTotal_left f) (subst_left f),
      constructive_lemma_unique _ _ _ (assoc_truncTotal_right f) (subst_right f)]

local notation "F" => formalGroup

lemma formalGroup_apply : (F f).toPowerSeries = Phi f f (equivFunOnFinite.symm 1) := rfl

/-- The power series `f : 𝓕 π` is a formal group homomorphism of the Lubin-Tate formal
  group law `F f` associated to `f : 𝓕 π` -/
def LT_hom : FormalGroupHom (F f) (F f) where
  toPowerSeries := f.toPowerSeries
  zero_constantCoeff := constantCoeff_F
  hom := constructive_lemma f f _

lemma self_hom_apply :
    PowerSeries.subst (Phi f f (equivFunOnFinite.symm (1 : Fin 2 → 𝒪[K]))) f.toPowerSeries =
      subst (fun x ↦ (PowerSeries.toMvPowerSeries x) f.toPowerSeries)
        (Phi f f (equivFunOnFinite.symm 1)) := (LT_hom f).hom

instance : (F f).IsComm where
  comm := by
    rw [formalGroup_apply]
    have aux : HasSubst fun x : Fin 2 ↦ (PowerSeries.toMvPowerSeries x) f.toPowerSeries :=
      PowerSeries.HasSubst.toMvPowerSeries constantCoeff_F
    refine (constructive_lemma_unique f f (equivFunOnFinite.symm 1) ?_ ?_).symm
    · simp [Phi_truncTotal_two, L_one', truncTotal_subst_eq_truncTotal_left, Phi_truncTotal_two,
        subst_add, HasSubst.X_X, _root_.add_comm]
    · rw [PowerSeries.subst, ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero
        (congrFun rfl)) HasSubst.X_X, ← PowerSeries.subst, self_hom_apply,
          subst_comp_subst_apply aux HasSubst.X_X, subst_comp_subst_apply HasSubst.X_X aux]
      congr! 2 with i
      fin_cases i
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta,
        Matrix.cons_val_zero]
        rw [subst_X aux, PowerSeries.toMvPowerSeries_val _ HasSubst.X_X, PowerSeries.toMvPowerSeries_apply]
        simp
      · simp
        rw [subst_X aux, PowerSeries.toMvPowerSeries_val _ HasSubst.X_X, PowerSeries.toMvPowerSeries_apply]
        simp

variable {a : 𝒪[K]}

lemma SMul_trunc_two : PowerSeries.trunc 2 (Phi f g (single () a)) = a • Polynomial.X := by
  ext n : 1
  by_cases hn : n < 2
  · rw [PowerSeries.coeff_trunc, if_pos hn, PowerSeries.coeff]
    calc
      _ = MvPolynomial.coeff (single () n) ((Phi f g (single () a)).truncTotal 2) := by
        simp [coeff_truncTotal_eq_ite, hn]
      _ = _ := by
        rw [Phi_truncTotal_two, L_single]
        simp [Polynomial.coeff_X]
        grind
  have : 1 ≠ n := by grind
  simp [PowerSeries.coeff_trunc, hn, Polynomial.coeff_X, this]

lemma SMul_truncTotal_left :
    (PowerSeries.subst (F g).toPowerSeries (Phi f g (single () a))).truncTotal 2 =
      a • (MvPolynomial.X 0 + MvPolynomial.X 1) := by
  simp [PowerSeries.truncTotal_subst_eq_trunc, SMul_trunc_two, PowerSeries.subst_smul,
    PowerSeries.subst_X, (F g).truncTotal_two, PowerSeries.HasSubst, (F g).zero_constantCoeff]


lemma SMul_truncTotal_left' :
    (PowerSeries.subst (F g).toPowerSeries (Phi f g (single () a))).truncTotal 2 =
      (Phi f g (equivFunOnFinite.symm ![a, a])).truncTotal 2 := by
  rw [SMul_truncTotal_left, Phi_truncTotal_two]
  by_cases ha : a = 0
  · subst ha
    have hsupp : (Function.support ![(0 : 𝒪[K]), 0]).toFinset = ∅ := by simp
    simp [hsupp, L, MvPolynomial.sumSMulX, linearCombination, Finsupp.sum]
  · have hsupp : (Function.support ![a, a]).toFinset = Finset.univ := by
      ext i; fin_cases i <;> simp [Function.mem_support, ha]
    simp [hsupp, L, MvPolynomial.sumSMulX, linearCombination, Finsupp.sum]

lemma SMul_truncTotal_right :
    ((F f).toPowerSeries.subst fun x ↦ PowerSeries.toMvPowerSeries x
      (Phi f g (single () a))).truncTotal 2 = a • (MvPolynomial.X 0 + MvPolynomial.X 1) := by
  have : HasSubst fun (x : Fin 2) ↦ (PowerSeries.toMvPowerSeries x) (Phi f g (single () a)) := by
    apply PowerSeries.HasSubst.toMvPowerSeries
    rw [PowerSeries.constantCoeff, constantCoeff_Phi]
  rw [truncTotal_subst_eq_truncTotal_left _, (F f).truncTotal_two]
  simp only [Fin.isValue, MvPolynomial.coe_add, MvPolynomial.coe_X, smul_add]
  rw [subst_add this, subst_X this, subst_X this, map_add, PowerSeries.toMvPowerSeries_apply,
    PowerSeries.toMvPowerSeries_apply, PowerSeries.truncTotal_subst_eq_trunc (constantCoeff_X _),
      PowerSeries.truncTotal_subst_eq_trunc (constantCoeff_X _) (f := Phi f g _), SMul_trunc_two]
  simp [PowerSeries.subst_smul, PowerSeries.subst_X, truncTotal_X_of_lt]
  · simp [PowerSeries.constantCoeff_toMvPowerSeries, PowerSeries.constantCoeff]

lemma SMul_truncTotal_right' :
    ((F f).toPowerSeries.subst fun x ↦ PowerSeries.toMvPowerSeries x
      (Phi f g (single () a))).truncTotal 2 =
        (Phi f g (equivFunOnFinite.symm ![a, a])).truncTotal 2 := by
  rw [SMul_truncTotal_right, Phi_truncTotal_two]
  by_cases ha : a = 0
  · subst ha
    have hsupp : (Function.support ![(0 : 𝒪[K]), 0]).toFinset = ∅ := by simp
    simp [hsupp, L, MvPolynomial.sumSMulX, linearCombination, Finsupp.sum]
  · have hsupp : (Function.support ![a, a]).toFinset = Finset.univ := by
      ext i; fin_cases i <;> simp [Function.mem_support, ha]
    simp [hsupp, L, MvPolynomial.sumSMulX, linearCombination, Finsupp.sum]

/-- For any multivariate power series `p` with property `PowerSeries.HasSubst p`, we have that
`f ∘ [a]_{f,g} ∘ p = [a]_{f,g} g ∘ p`. -/
lemma SMul_subst_aux {p : MvPowerSeries σ 𝒪[K]} (hp : PowerSeries.HasSubst p) :
    f.toPowerSeries.subst (PowerSeries.subst p (Phi f g (single () a))) =
      PowerSeries.subst (g.toPowerSeries.subst p) (Phi f g (single () a)) := by
  have := PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_F (f := g))
  rw [← PowerSeries.subst_comp_subst_apply _ hp, constructive_lemma,
    ← PowerSeries.subst_comp_subst_apply this hp]
  congr; funext _
  rw [PowerSeries.toMvPowerSeries_apply, PowerSeries.subst, subst_self, id]
  · exact PowerSeries.HasSubst.of_constantCoeff_zero' rfl

lemma SMul_subst_left :
    let Φ := PowerSeries.subst (F g).toPowerSeries (Phi f g (single () a))
    f.toPowerSeries.subst Φ = Φ.subst (g.toPowerSeries.toMvPowerSeries · ) := by
  intro Φ
  /- can we avoid erw here. `self_hom_apply` need erw -/
  rw (transparency := .default) [SMul_subst_aux, self_hom_apply]
  rw [PowerSeries.subst, ← subst_comp_subst_apply]
  congr
  · exact hasSubst_of_constantCoeff_zero (congrFun rfl)
  · exact PowerSeries.HasSubst.toMvPowerSeries constantCoeff_F
  · exact PowerSeries.HasSubst.of_constantCoeff_zero rfl

lemma SMul_subst_right :
    let Φ := (F f).toPowerSeries.subst fun x ↦ PowerSeries.toMvPowerSeries x (Phi f g (single () a))
    f.toPowerSeries.subst Φ = Φ.subst (g.toPowerSeries.toMvPowerSeries ·) := by
  have aux : HasSubst fun (x : Fin 2) ↦ PowerSeries.toMvPowerSeries x (Phi f g (single () a)) :=
    PowerSeries.HasSubst.toMvPowerSeries rfl
  have {f : 𝓕 π} := PowerSeries.HasSubst.toMvPowerSeries (constantCoeff_F (f := f)) (σ := Fin 2)
  intro Φ
  rw [PowerSeries.subst, ← subst_comp_subst_apply _ aux, ← PowerSeries.subst]
  erw [self_hom_apply]
  rw [subst_comp_subst_apply this aux, subst_comp_subst_apply aux this]
  congr! 2 with i
  · rw [PowerSeries.toMvPowerSeries_val _ aux, PowerSeries.toMvPowerSeries_val _ this,
      PowerSeries.toMvPowerSeries_apply, PowerSeries.toMvPowerSeries_apply, SMul_subst_aux _ _
        (PowerSeries.HasSubst.X i)]
  · exact hasSubst_of_constantCoeff_zero (congrFun rfl)

variable (a) in
/-- For all `f, g ∈ F_π` there is a unique power series`[a]_f,g` such that
`PowerSeries.trunc 2 [a]_f,g = a * X` and `f ∘ [a]_f,g = [a]_f,g ∘ g`, and this
`[a]_f,g` turn out to be a formal group homomorphim from `F_g` to `F_f`. -/
def SMul : FormalGroupHom (F g) (F f) where
  toPowerSeries := Phi f g (single () a)
  zero_constantCoeff := constantCoeff_Phi _ _ _
  hom := by
    rw [constructive_lemma_unique _ _ _ (SMul_truncTotal_left' f g) (SMul_subst_left f g),
      constructive_lemma_unique _ _ _ (SMul_truncTotal_right' f g) (SMul_subst_right f g)]

@[simp]
lemma SMul_apply : (SMul f g a).toPowerSeries = Phi f g (single () a) := rfl

/-- Local notation for scalar multiplication of Lubin-Tate formal group law,
`[a]_ f g`. -/
local notation "[" a "]_" => fun f g => SMul f g a

-- local notation "[" a "]" => fun f => SMul f f a

lemma SMul_pi : (SMul f f π).toPowerSeries = f.toPowerSeries := by
  rw [SMul_apply, ← constructive_lemma_unique f f (single () π)]
  · rw [Phi_truncTotal_two, L_single, ← PowerSeries.trunc_eq_truncTotal, f.trunc_two]
    simp [MvPolynomial.smul_eq_C_mul]
  · rw [PowerSeries.subst]
    congr! 2
    rw [PowerSeries.toMvPowerSeries_apply, PowerSeries.subst, subst_self, id]

lemma SMul_one : (SMul f f 1).toPowerSeries = .X := by
  rw [SMul_apply, ← constructive_lemma_unique f f (single () 1)]
  · rw [PowerSeries.X, truncTotal_X_of_lt one_lt_two, Phi_truncTotal_two, L_single, one_smul]
  have : HasSubst fun (x : Unit) ↦ (PowerSeries.toMvPowerSeries x) f.toPowerSeries :=
    PowerSeries.HasSubst.toMvPowerSeries constantCoeff_F
  rw [PowerSeries.X, subst_X this, PowerSeries.subst, subst_self, id,
    PowerSeries.toMvPowerSeries_apply, PowerSeries.subst, subst_self, id]

lemma SMul_zero : (SMul f f 0).toPowerSeries = 0 := by
  rw [SMul_apply, ← constructive_lemma_unique f f (single () 0)]
  · simp [Phi_truncTotal_two]
  · rw [PowerSeries.subst_zero_of_constantCoeff_zero constantCoeff_F]
    have hsubst : HasSubst fun x : Unit ↦ (PowerSeries.toMvPowerSeries x) f.toPowerSeries :=
      PowerSeries.HasSubst.toMvPowerSeries constantCoeff_F
    rw [← MvPowerSeries.coe_substAlgHom hsubst, map_zero]

variable {b : 𝒪[K]}

/-- $[a]_{f,g} ∘ [b]_{g,h} = [ab]_{f,h}$. -/
lemma SMul_tower : PowerSeries.subst ([b]_ g h).toPowerSeries ([a]_ f g).toPowerSeries =
    ([a * b]_ f h).toPowerSeries := by
  simp only [SMul_apply]
  refine constructive_lemma_unique f h _ ?_ ?_
  · have : PowerSeries.HasSubst (Phi g h (single () b)) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' rfl
    rw [PowerSeries.truncTotal_subst_eq_trunc rfl, SMul_trunc_two]
    ext n
    simp [PowerSeries.subst_smul, map_smul, PowerSeries.subst_X,
      ← PowerSeries.trunc_eq_truncTotal, ← PowerSeries.trunc_eq_truncTotal,
        SMul_trunc_two, mul_assoc]
  conv_rhs =>
    rw [PowerSeries.subst, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (congrFun rfl))
      (PowerSeries.HasSubst.toMvPowerSeries constantCoeff_F)]
  rw [SMul_subst_aux _ _ (PowerSeries.HasSubst.of_constantCoeff_zero' rfl), PowerSeries.subst,
    constructive_lemma]

lemma SMul_add : ([a + b]_ f g).toPowerSeries =
    (F f).toPowerSeries.subst ![([a]_ f g).toPowerSeries, ([b]_ f g).toPowerSeries] := by
  simp only [SMul_apply, formalGroup_apply]
  have : HasSubst ![Phi f g (single () a), Phi f g (single () b)] :=
    hasSubst_of_constantCoeff_zero <| by simpa using ⟨rfl, rfl⟩
  refine (constructive_lemma_unique f g _ ?_ ?_).symm
  · rw [truncTotal_subst_eq_truncTotal_left, Phi_truncTotal_two, L_one, subst_add this,
      subst_X this, subst_X this, Phi_truncTotal_two, L_single]
    simp [Phi_truncTotal_two, L_single, add_smul]
    · simpa using ⟨rfl, rfl⟩
  rw [PowerSeries.subst, ← subst_comp_subst_apply _ this, ← PowerSeries.subst, self_hom_apply,
    subst_comp_subst_apply _ this, subst_comp_subst_apply this _]
  congr! 2 with i
  fin_cases i <;> simp [← constructive_lemma, PowerSeries.toMvPowerSeries_val _ this]
  · exact PowerSeries.HasSubst.toMvPowerSeries constantCoeff_F
  · exact PowerSeries.HasSubst.toMvPowerSeries constantCoeff_F
  · exact hasSubst_of_constantCoeff_zero (congrFun rfl)

end

section

variable {K σ : Type*} [Field K] [ValuativeRel K]
  [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]


variable {π : (valuation K).Uniformizer} (f : 𝓕 π)

local notation "F" => formalGroup

instance : IsLinearTopology 𝒪[K] 𝒪[K] := by
  refine IsLinearTopology.mk_of_hasBasis 𝒪[K]
    (p := fun _ : (ValueGroupWithZero K)ˣ ↦ True) (s := Valuation.ltIdeal (valuation K)) ?_
  rw [nhds_subtype_eq_comap]
  exact (IsValuativeTopology.hasBasis_nhds_zero K).comap _

omit [IsUniformAddGroup K] in
lemma PowerSeries.hasEval_of_mem_maximalIdeal (x : 𝓂[K]) :
    PowerSeries.HasEval (x : 𝒪[K]) := by
  have hz : valuation K (((x : 𝒪[K]) : K)) < 1 :=
    (Valuation.mem_maximalIdeal_iff K (valuation K)).mp x.2
  rw [PowerSeries.hasEval_def, IsTopologicallyNilpotent, tendsto_subtype_rng]
  change Filter.Tendsto (fun n : ℕ ↦ (((x : 𝒪[K]) : K) ^ n))
    Filter.atTop (nhds (0 : K))
  rw [(IsValuativeTopology.hasBasis_nhds_zero K).tendsto_right_iff]
  intro γ _
  obtain ⟨n, hn⟩ := exists_pow_lt₀ hz γ
  refine Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩
  simpa [map_pow] using (pow_le_pow_right_of_le_one' hz.le hm).trans_lt hn

omit [IsUniformAddGroup K] in
lemma MvPowerSeries.hasEval_of_forall_mem_maximalIdeal [Finite σ] {a : σ → 𝒪[K]}
    (ha : ∀ i, a i ∈ 𝓂[K]) :
    HasEval a := by
  refine { hpow := ?_, tendsto_zero := ?_ }
  · intro i
    exact PowerSeries.hasEval_of_mem_maximalIdeal ⟨a i, ha i⟩
  · rw [Filter.cofinite_eq_bot]
    exact Filter.tendsto_bot


lemma MvPowerSeries.aeval_mem_maximalIdeal_of_constantCoeff_eq_zero [Finite σ]
    {G : MvPowerSeries σ 𝒪[K]} (hG : G.constantCoeff = 0)
    {a : σ → 𝒪[K]} (ha : ∀ i, a i ∈ 𝓂[K]) :
    G.aeval (MvPowerSeries.hasEval_of_forall_mem_maximalIdeal ha) ∈ 𝓂[K] := by
  rw [MvPowerSeries.aeval_eq_sum]
  refine tsum_mem (IsNoetherianRing.isClosed_ideal (𝓂[K])) fun d ↦ ?_
  by_cases hd : d = 0
  · subst hd
    change (MvPowerSeries.coeff 0 G) • (1 : 𝒪[K]) ∈ 𝓂[K]
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff, hG]
    simp
  · have hprod : d.prod (fun s e ↦ (a s) ^ e) ∈ 𝓂[K] := by
      obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
        by_contra h
        apply hd
        ext i
        by_contra hi
        exact h ⟨i, hi⟩
      exact (𝓂[K]).prod_mem (Finsupp.mem_support_iff.mpr hi)
        ((𝓂[K]).pow_mem_of_mem (ha i) (d i) (Nat.pos_of_ne_zero hi))
    simpa [smul_eq_mul] using Ideal.mul_mem_left (𝓂[K]) (MvPowerSeries.coeff d G) hprod

open scoped MvPowerSeries.WithPiTopology in
lemma MvPowerSeries.subst_eq_aeval_of_hasSubst {τ : Type*}
    {a : σ → MvPowerSeries τ 𝒪[K]} (ha : HasSubst a)
    (G : MvPowerSeries σ 𝒪[K]) :
    G.subst a = G.aeval ha.hasEval := by
  ext e
  rw [MvPowerSeries.coeff_subst ha]
  have hsum := (MvPowerSeries.hasSum_aeval ha.hasEval G).map
    (MvPowerSeries.coeff e) (MvPowerSeries.WithPiTopology.continuous_coeff 𝒪[K] e)
  rw [← hsum.tsum_eq]
  let c : (σ →₀ ℕ) → 𝒪[K] :=
    fun d ↦ MvPowerSeries.coeff d G •
      MvPowerSeries.coeff e (d.prod fun s e ↦ a s ^ e)
  have hc : c.HasFiniteSupport := MvPowerSeries.coeff_subst_finite ha G e
  simpa [c] using (tsum_eq_finsum hc).symm

open scoped MvPowerSeries.WithPiTopology in
lemma MvPowerSeries.aeval_subst_of_hasSubst {τ : Type*}
    {a : σ → MvPowerSeries τ 𝒪[K]} (ha : HasSubst a)
    {b : τ → 𝒪[K]} (hb : HasEval b) (G : MvPowerSeries σ 𝒪[K]) :
    (G.subst a).aeval hb =
      G.aeval (ha.hasEval.map (MvPowerSeries.continuous_aeval hb)) := by
  rw [MvPowerSeries.subst_eq_aeval_of_hasSubst ha]
  exact DFunLike.congr_fun
    (MvPowerSeries.comp_aeval ha.hasEval (MvPowerSeries.continuous_aeval hb)) G

open scoped MvPowerSeries.WithPiTopology in
lemma PowerSeries.aeval_subst_of_hasSubst {g : PowerSeries 𝒪[K]}
    (hg : PowerSeries.HasSubst g) {x : 𝒪[K]} (hx : PowerSeries.HasEval x)
    (φ : PowerSeries 𝒪[K]) :
    PowerSeries.aeval hx (φ.subst g) =
      PowerSeries.aeval (hg.hasEval.map (PowerSeries.continuous_aeval hx)) φ := by
  simpa using MvPowerSeries.aeval_subst_of_hasSubst hg.const (PowerSeries.hasEval_iff.mp hx) φ

/-! ### `F(𝓂[L])` — points of the Lubin–Tate formal group over an extension `L / K`

For the Lubin–Tate formal group `F f` over `𝒪[K]` and an extension `L / K` of nonarchimedean
local fields, the topologically nilpotent elements of `𝒪[L]` are exactly the maximal ideal
`𝓂[L]`. The general `FormalGroup.Point` construction (specialised at `R = 𝒪[K]`, `S = 𝒪[L]`)
therefore endows `𝓂[L]` with the additive group law `x + y = F(x, y)`; this is the group
classically denoted `F(𝓂[L])`.

With the `HasExtension` instance below (which supplies `Algebra 𝒪[K] 𝒪[L]`), `𝒪[L]` satisfies
all the typeclass assumptions of `FormalGroup.Point`, so `(formalGroup f).Point 𝒪[L]` inherits
`Zero`, `Add` and `AddCommMonoid` (with `x + y = F(x, y)`) for free — no re-proving needed.

The `Gal(L / K)`-action, the `𝒪[K]`-scalar action, and the statement of **Theorem 2** are set up
here as scaffolding (`sorry`), to be completed against the reference. -/

section Extension

variable (L : Type*) [Field L] [Algebra K L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
  [IsNonarchimedeanLocalField L] [ValuativeExtension K L]

/-- A valuative extension `L / K` makes the canonical valuation on `L` an extension of the one on
`K`: both `valuation K` and the comap of `valuation L` along `algebraMap K L` are equivalent.
This is what equips `𝒪[L]` with its `𝒪[K]`-algebra structure, via
`Valuation.HasExtension.instAlgebraInteger`. -/
instance instHasExtensionValuation : (valuation K).HasExtension (valuation L) where
  val_isEquiv_comap := ValuativeRel.isEquiv (valuation K) ((valuation L).comap (algebraMap K L))

/-- `F(𝓂[L])`: the points of the Lubin–Tate formal group `F f` valued in the maximal ideal
`𝓂[L]`, realised as the general `FormalGroup.Point` at `S = 𝒪[L]`. As a type it is the subtype
of topologically nilpotent elements of `𝒪[L]`, which for a local field equals `𝓂[L]`. It inherits
`Zero`, `Add` and `AddCommMonoid` (with `x + y = F(x, y)`) from `FormalGroup.Point`. -/
abbrev Point := (formalGroup f).Point 𝒪[L]

/-- Sanity checks: `F(𝓂[L])` is a commutative group under the formal group law, with negation
`-x = ι_F(x)` — all inherited for free from `FormalGroup.Point` (the `AddCommGroup` instance in
`FormalGroupLaws.AddInverse`). No re-proving needed. -/
example (x y : Point f L) : x + y = y + x := _root_.add_comm x y
example (x : Point f L) : -x + x = 0 := _root_.neg_add_cancel x

/-- **Equation (13)**: the Lubin–Tate `𝒪[K]`-scalar action `a ·_f x = [a]_f(x)` on `F(𝓂[L])`,
obtained by evaluating the endomorphism series `[a]_f = SMul f f a` (Theorem 1) at `x`, via the
generic `FormalGroupHom.applyPoint`. -/
def pointSMul (a : 𝒪[K]) (x : Point f L) : Point f L := (SMul f f a).applyPoint x

/-- `one_smul` ← (11) `[1]_f = X`. -/
lemma pointSMul_one (x : Point f L) : pointSMul f L 1 x = x := by
  apply Subtype.ext
  letI : UniformSpace 𝒪[K] := ⊥
  show ((SMul f f 1).applyPoint x).val = x.val
  rw [(SMul f f 1).applyPoint_val_eq_eval₂ x, SMul_one]
  simp [PowerSeries.X, MvPowerSeries.eval₂_X]

/-- `zero_smul` ← `SMul_zero` `[0]_f = 0`. -/
lemma pointSMul_zero_scalar (x : Point f L) : pointSMul f L 0 x = 0 := by
  apply Subtype.ext
  letI : UniformSpace 𝒪[K] := ⊥
  show ((SMul f f 0).applyPoint x).val = (0 : Point f L).val
  rw [(SMul f f 0).applyPoint_val_eq_eval₂ x, SMul_zero, zero_apply, ← MvPolynomial.coe_zero,
    MvPowerSeries.eval₂_coe, MvPolynomial.eval₂_zero]

/-- `add_smul` ← (10) `[a+b]_f = F_f([a]_f, [b]_f)`. -/
lemma pointSMul_add_scalar (a b : 𝒪[K]) (x : Point f L) :
    pointSMul f L (a + b) x = pointSMul f L a x + pointSMul f L b x := by
  apply Subtype.ext
  letI : UniformSpace 𝒪[K] := ⊥
  have hb : MvPowerSeries.HasEval (fun _ : Unit ↦ x.val) := (formalGroup f).hasEval_point_single x
  have hA : MvPowerSeries.HasSubst
      ![(SMul f f a).toPowerSeries, (SMul f f b).toPowerSeries] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (by intro i; fin_cases i <;> simp)
  show ((SMul f f (a + b)).applyPoint x).val =
    ((SMul f f a).applyPoint x + (SMul f f b).applyPoint x).val
  rw [(SMul f f (a + b)).applyPoint_val_eq_eval₂ x, SMul_add, MvPowerSeries.eval₂_subst hA hb,
    add_eq_eval₂, (SMul f f a).applyPoint_val_eq_eval₂ x, (SMul f f b).applyPoint_val_eq_eval₂ x]
  congr 1
  funext i
  fin_cases i <;> simp

/-- **Equations (12)(13)**: `F(𝓂[L]) = M_f(L)` is an `𝒪[K]`-module, with addition `x + y =
F_f(x, y)` (inherited from `FormalGroup.Point`, eqn (12)) and scalar action `a · x = [a]_f(x)`
(eqn (13)). The module axioms are Theorem 1's identities: `one_smul` ← (11) `[1]_f = id`,
`mul_smul` ← (9) `[a]∘[b] = [ab]`, `smul_add` ← (8), `add_smul` ← (10) `[a+b] = [a] +_F [b]`,
`zero_smul` ← `SMul_zero`. -/
noncomputable instance instModulePoint : Module 𝒪[K] (Point f L) where
  smul := pointSMul f L
  one_smul := pointSMul_one f L
  mul_smul := sorry
  smul_zero := sorry
  smul_add := sorry
  add_smul := pointSMul_add_scalar f L
  zero_smul := pointSMul_zero_scalar f L

/-- The action of `σ ∈ Gal(L/K)` on `F(𝓂[L])` by the underlying Galois action on `𝒪[L]`
(well-defined: `σ` preserves the valuation, so maps `𝓂[L] → 𝓂[L]`, and fixes the `𝒪[K]`-coefficients
of `F_f` and of `[a]_f`, so it is an `𝒪[K]`-module automorphism). Scaffolding. -/
def pointGaloisSMul (σ : L ≃ₐ[K] L) (x : Point f L) : Point f L := sorry

/-- `Λ_{f,m}`: the `π^m`-torsion `𝒪[K]`-submodule of `M_f(L)` (Lubin–Tate torsion of level `m`),
i.e. `{x | [π^m]_f(x) = 0}`. -/
def torsion (m : ℕ) : Submodule 𝒪[K] (Point f L) :=
  LinearMap.ker (LinearMap.lsmul 𝒪[K] (Point f L) ((π : 𝒪[K]) ^ m))

/-- `Λ_f = ⋃ₘ Λ_{f,m}`: all Lubin–Tate torsion points. -/
def torsionAll : Submodule 𝒪[K] (Point f L) := ⨆ m, torsion f L m

/-! #### Theorem 2 (Lubin–Tate 1965), split into parts (a)–(f)

Statements only (`sorry` proofs). Caveat on the domain: in the paper parts (a), (c), (e), (f) live
over the separable closure `k_s` (resp. the tower `L_{π,m}`, `L_π = k(Λ_f)`); here they are phrased
over one Galois extension `L/K` taken large enough to contain the relevant torsion. Modelling
`M_f(k_s)`/`L_π` and the inverse-limit `G_π` faithfully needs extra (non-complete) infrastructure. -/

/-- **Theorem 2(a)**: the `𝒪[K]`-module `M_f(k_s)` is divisible — every nonzero `a ∈ 𝒪[K]` acts
surjectively. (Faithful over the separable closure.) -/
theorem theorem2_divisible (a : 𝒪[K]) (ha : a ≠ 0) :
    Function.Surjective (fun x : Point f L => a • x) := sorry

/-- **Theorem 2(b)**: `Λ_{f,m} ≅ A/π^m A` as `𝒪[K]`-modules. -/
theorem theorem2_torsion_iso (m : ℕ) :
    Nonempty (torsion f L m ≃ₗ[𝒪[K]] 𝒪[K] ⧸ Ideal.span {(π : 𝒪[K]) ^ m}) := sorry

/-- **Theorem 2(c)**: the full torsion `Λ_f ≅ k/A = K/𝒪[K]` as `𝒪[K]`-modules. -/
theorem theorem2_torsionAll_iso :
    Nonempty (torsionAll f L ≃ₗ[𝒪[K]] K ⧸ LinearMap.range (Algebra.linearMap 𝒪[K] K)) := sorry

/-- **Theorem 2(d)**: each `τ = σ ∈ Gal(L/K)` acts on the torsion `Λ_f` as a unique unit
`u ∈ A^×`: `τ·λ = [u]_f(λ) = u · λ` for all `λ ∈ Λ_f`. -/
theorem theorem2_galois_isScalar (σ : L ≃ₐ[K] L) :
    ∃! u : (𝒪[K])ˣ, ∀ x ∈ torsionAll f L, pointGaloisSMul f L σ x = (u : 𝒪[K]) • x := sorry

/-- **Theorem 2(e)**: the map `τ ↦ u` of (d) is a group isomorphism `Gal(L_π/K) ≅ A^×`
(with `G_{π,m} ↔ U/(1 + π^m A)`). Phrased for `L = L_π = k(Λ_f)`. -/
theorem theorem2_recip_iso :
    Nonempty ((L ≃ₐ[K] L) ≃* (𝒪[K])ˣ) := sorry

/-- **Theorem 2(f)**: `π` is a norm from `L_{π,m}/k` — there is `y ∈ L` with `N_{L/K}(y) = π`. -/
theorem theorem2_pi_isNorm :
    ∃ y : L, Algebra.norm K y = ((π : 𝒪[K]) : K) := sorry

end Extension

end
