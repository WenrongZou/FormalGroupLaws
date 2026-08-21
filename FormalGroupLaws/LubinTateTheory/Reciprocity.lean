module

public import FormalGroupLaws.LubinTateTheory.Theorem2
public import FormalGroupLaws.ForMathlib.MvPowerSeries.Uniqueness

@[expose] public section

noncomputable section

open ValuativeRel MvPowerSeries Classical Finsupp

namespace PowerSeries

/-- Composition of one-variable power series, `(p.comp q)(X) = p(q(X))`. This is
`PowerSeries.subst` with its arguments in the order one writes `p ∘ q`, and — unlike
`p.subst q`, whose result type displays as `MvPowerSeries Unit _` — it composes with itself. -/
abbrev comp {R : Type*} [CommRing R] (p q : PowerSeries R) : PowerSeries R :=
  PowerSeries.subst q p


section CoeffLemmas

variable {R : Type*} [CommRing R]

/-- If `A` has zero constant term then `A ^ k` has no coefficient in degrees below `k`. -/
theorem coeff_pow_of_lt {A : PowerSeries R} (hA : constantCoeff A = 0) {m k : ℕ} (h : m < k) :
    coeff m (A ^ k) = 0 :=
  coeff_of_lt_order m
    (lt_of_lt_of_le (by exact_mod_cast h) (le_order_pow_of_constantCoeff_eq_zero k hA))

/-- If `A` has zero constant term then the degree-`k` coefficient of `A ^ k` is `(coeff 1 A) ^ k`:
the lowest-order term of `A ^ k` is `(a₁ X) ^ k`. -/
theorem coeff_self_pow {A : PowerSeries R} (hA : constantCoeff A = 0) (k : ℕ) :
    coeff k (A ^ k) = coeff 1 A ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', coeff_mul,
      Finset.sum_eq_single_of_mem (1, k) (Finset.mem_antidiagonal.mpr (Nat.add_comm 1 k))]
    · rw [ih, pow_succ']
    · rintro ⟨i, j⟩ hij hne
      simp only [Finset.mem_antidiagonal] at hij
      simp only [ne_eq, Prod.mk.injEq, not_and] at hne
      dsimp only
      rcases i with _ | _ | i
      · rw [coeff_zero_eq_constantCoeff_apply, hA, zero_mul]
      · exact absurd (by omega : j = k) (hne rfl)
      · rw [coeff_pow_of_lt hA (by omega : j < k), mul_zero]

/-- Substituting into a monomial: `(b X^k) ∘ A = b A^k`. -/
theorem subst_C_mul_X_pow {A : PowerSeries R} (hA : HasSubst A) (b : R) (k : ℕ) :
    (C b * X ^ k : PowerSeries R).subst A = C b * A ^ k := by
  rw [subst_mul hA, subst_C, subst_pow hA, subst_X hA]
  rfl

/-- The linear coefficient of a composite is the product of the linear coefficients. -/
theorem coeff_one_subst {A p : PowerSeries R} (hA : constantCoeff A = 0) (hAs : HasSubst A) :
    coeff 1 (p.subst A) = coeff 1 p * coeff 1 A := by
  rw [coeff_subst' hAs, finsum_eq_single _ 1]
  · simp
  · intro d hd
    rcases d with _ | _ | d
    · simp
    · exact absurd rfl hd
    · rw [coeff_pow_of_lt hA (by omega), smul_zero]

/-- The degree-`n` coefficient of `p ∘ A` only depends on the coefficients of `p` up to degree
`n` (when `A` has zero constant term), because `A ^ d` starts in degree `d`. -/
theorem coeff_subst_congr {A p q : PowerSeries R} (hA : constantCoeff A = 0) (hAs : HasSubst A)
    {n : ℕ} (h : ∀ m ≤ n, coeff m p = coeff m q) :
    coeff n (p.subst A) = coeff n (q.subst A) := by
  rw [coeff_subst' hAs, coeff_subst' hAs]
  refine finsum_congr fun d => ?_
  by_cases hd : d ≤ n
  · rw [h d hd]
  · rw [coeff_pow_of_lt hA (by omega : n < d), smul_zero, smul_zero]

/-- If `D` has no coefficients below degree `n` and `A` has zero constant term, then the
degree-`n` coefficient of `D ∘ A` is `coeff n D * (coeff 1 A)^n`: only the `m = n` term of
`D ∘ A = ∑ₘ (coeff m D) Aᵐ` can contribute. -/
theorem coeff_subst_of_order_ge {A D : PowerSeries R} (hA : constantCoeff A = 0)
    (hAs : HasSubst A) {n : ℕ} (hD : ∀ m < n, coeff m D = 0) :
    coeff n (D.subst A) = coeff n D * coeff 1 A ^ n := by
  rw [coeff_subst' hAs, finsum_eq_single _ n]
  · rw [coeff_self_pow hA, smul_eq_mul]
  · intro m hm
    rcases lt_or_gt_of_ne hm with h | h
    · rw [hD m h, zero_smul]
    · rw [coeff_pow_of_lt hA h, smul_zero]

/-- Right cancellation for composition: a series with zero constant term and unit linear
coefficient is invertible for substitution, so it can be cancelled on the right. -/
theorem comp_right_cancel {p q ψ : PowerSeries R} (hψ0 : constantCoeff ψ = 0)
    (hψ1 : IsUnit (coeff 1 ψ)) (hpq : p.comp ψ = q.comp ψ) : p = q := by
  have hψs : HasSubst ψ := HasSubst.of_constantCoeff_zero' hψ0
  have hinv : HasSubst (ψ.substInvOfIsUnit hψ1) := HasSubst.substInvOfIsUnit ψ hψ1
  have hX : PowerSeries.subst (ψ.substInvOfIsUnit hψ1) ψ = X :=
    subst_substInvOfIsUnit_right ψ hψ0 hψ1
  have e : ∀ r : PowerSeries R, (r.comp ψ).comp (ψ.substInvOfIsUnit hψ1) = r := by
    intro r
    show PowerSeries.subst (ψ.substInvOfIsUnit hψ1) (PowerSeries.subst ψ r) = r
    rw [subst_comp_subst_apply hψs hinv r, hX, X_subst]
  rw [← e p, hpq, e q]

/-- If two series with zero constant term agree in all degrees `< n`, then so do their `k`-th
powers for every `k ≥ 2`. Indeed each monomial contributing to degree `n` of `G ^ k` is a product
of `k ≥ 2` coefficients whose degrees sum to `n`; either one of them is the (vanishing) constant
term, or they are all `≥ 1`, and then each single degree is `≤ n - 1 < n`. -/
theorem coeff_pow_congr {G₁ G₂ : PowerSeries R} (h₁ : constantCoeff G₁ = 0)
    (h₂ : constantCoeff G₂ = 0) {n : ℕ} (h : ∀ m < n, coeff m G₁ = coeff m G₂)
    {k : ℕ} (hk : 2 ≤ k) :
    coeff n (G₁ ^ k) = coeff n (G₂ ^ k) := by
  rw [coeff_pow, coeff_pow]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_finsuppAntidiag] at hl
  obtain ⟨hsum, -⟩ := hl
  by_cases hz : ∃ i ∈ Finset.range k, l i = 0
  · obtain ⟨i, hi, hli⟩ := hz
    rw [Finset.prod_eq_zero hi (by rw [hli, coeff_zero_eq_constantCoeff_apply, h₁]),
      Finset.prod_eq_zero hi (by rw [hli, coeff_zero_eq_constantCoeff_apply, h₂])]
  · push Not at hz
    refine Finset.prod_congr rfl fun i hi => h _ ?_
    -- pick a second index `j ≠ i`, which exists because `k ≥ 2`
    obtain ⟨j, hj, hij⟩ : ∃ j ∈ Finset.range k, i ≠ j := by
      rcases eq_or_ne i 0 with rfl | hne
      · exact ⟨1, Finset.mem_range.mpr (by omega), by omega⟩
      · exact ⟨0, Finset.mem_range.mpr (by omega), by omega⟩
    have hle : l i + l j ≤ n := by
      rw [← hsum, ← Finset.sum_pair hij]
      exact Finset.sum_le_sum_of_subset
        (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
    have := Nat.pos_of_ne_zero (hz j hj)
    omega

/-- If `A` has no terms in degrees `0` and `1`, then `coeff n (A ∘ G)` depends only on the
coefficients of `G` in degrees `< n`: the term `coeff k A • coeff n (G ^ k)` is only nonzero for
`k ≥ 2`, where `coeff_pow_congr` applies. -/
theorem coeff_subst_congr_right {A G₁ G₂ : PowerSeries R} (hA0 : coeff 0 A = 0)
    (hA1 : coeff 1 A = 0) (h₁ : constantCoeff G₁ = 0) (h₂ : constantCoeff G₂ = 0)
    (hs₁ : HasSubst G₁) (hs₂ : HasSubst G₂) {n : ℕ}
    (h : ∀ m < n, coeff m G₁ = coeff m G₂) :
    coeff n (A.subst G₁) = coeff n (A.subst G₂) := by
  rw [coeff_subst' hs₁, coeff_subst' hs₂]
  refine finsum_congr fun k => ?_
  rcases k with _ | _ | k
  · rw [hA0, zero_smul, zero_smul]
  · rw [hA1, zero_smul, zero_smul]
  · rw [coeff_pow_congr h₁ h₂ h (by omega)]

/-- **Uniqueness of an intertwining series.** Over a domain, a series `G` with zero constant term
and prescribed linear coefficient satisfying `F₁ ∘ G = G ∘ F₂` is unique, as soon as the common
linear coefficient `r` of `F₁` and `F₂` is nonzero and no power `r ^ m` (`m ≥ 1`) equals `1`.

The proof is the classical one: if `D = G₁ - G₂` first differs in degree `n ≥ 2`, then comparing
degree-`n` coefficients on both sides of `F₁ ∘ Gᵢ = Gᵢ ∘ F₂` gives
`r · coeff n D = coeff n D · rⁿ`, and `r - rⁿ = r (1 - rⁿ⁻¹) ≠ 0` forces `coeff n D = 0`. -/
theorem eq_of_comp_eq_comp [IsDomain R] {F₁ F₂ G₁ G₂ : PowerSeries R} {r : R} (hr0 : r ≠ 0)
    (hrne : ∀ m, 1 ≤ m → r ^ m ≠ 1)
    (hF₁0 : constantCoeff F₁ = 0) (hF₁1 : coeff 1 F₁ = r)
    (hF₂0 : constantCoeff F₂ = 0) (hF₂1 : coeff 1 F₂ = r)
    (hG₁0 : constantCoeff G₁ = 0) (hG₂0 : constantCoeff G₂ = 0)
    (hG1 : coeff 1 G₁ = coeff 1 G₂)
    (e₁ : F₁.comp G₁ = G₁.comp F₂) (e₂ : F₁.comp G₂ = G₂.comp F₂) :
    G₁ = G₂ := by
  have hs₁ : HasSubst G₁ := HasSubst.of_constantCoeff_zero' hG₁0
  have hs₂ : HasSubst G₂ := HasSubst.of_constantCoeff_zero' hG₂0
  have hsF₂ : HasSubst F₂ := HasSubst.of_constantCoeff_zero' hF₂0
  -- split off the linear part of `F₁`
  set F' : PowerSeries R := F₁ - C r * X with hF'def
  have hF'0 : coeff 0 F' = 0 := by
    rw [hF'def]; simp [coeff_zero_eq_constantCoeff_apply, hF₁0]
  have hF'1 : coeff 1 F' = 0 := by rw [hF'def]; simp [hF₁1]
  have hsplit : ∀ G : PowerSeries R, HasSubst G →
      F₁.subst G = C r * G + F'.subst G := by
    intro G hG
    have hFG : F₁ = C r * X + F' := by rw [hF'def]; ring
    rw [hFG, subst_add hG, subst_mul hG, subst_C, subst_X hG]
    rfl
  refine PowerSeries.ext fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | N
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hG₁0, hG₂0]
    · exact hG1
    · -- the difference vanishes below degree `N + 2`
      have hD : ∀ m < N + 2, coeff m (G₁ - G₂) = 0 := fun m hm => by
        rw [map_sub, sub_eq_zero]; exact ih m hm
      -- right-hand sides: `coeff (N+2) (Gᵢ ∘ F₂)` differ by `coeff (N+2) D * r ^ (N+2)`
      have hsubR : G₁.comp F₂ - G₂.comp F₂ = (G₁ - G₂).comp F₂ := by
        show subst F₂ G₁ - subst F₂ G₂ = subst F₂ (G₁ - G₂)
        rw [subst_sub hsF₂]
      have hR : coeff (N + 2) (G₁.comp F₂) - coeff (N + 2) (G₂.comp F₂)
          = coeff (N + 2) (G₁ - G₂) * r ^ (N + 2) := by
        rw [← map_sub, hsubR]
        show coeff (N + 2) ((G₁ - G₂).subst F₂) = _
        rw [coeff_subst_of_order_ge hF₂0 hsF₂ hD, hF₂1]
      -- left-hand sides: they differ by `r * coeff (N+2) D`
      have hL : coeff (N + 2) (F₁.comp G₁) - coeff (N + 2) (F₁.comp G₂)
          = r * coeff (N + 2) (G₁ - G₂) := by
        show coeff (N + 2) (F₁.subst G₁) - coeff (N + 2) (F₁.subst G₂) = _
        rw [hsplit G₁ hs₁, hsplit G₂ hs₂, map_add, map_add,
          coeff_subst_congr_right hF'0 hF'1 hG₁0 hG₂0 hs₁ hs₂ (fun m hm => ih m hm),
          coeff_C_mul, coeff_C_mul, map_sub]
        ring
      rw [e₁, e₂, hR] at hL
      -- `d * (r - r ^ (N+2)) = 0` in a domain, with `r - r ^ (N+2) = r (1 - r ^ (N+1)) ≠ 0`
      have hne : r - r ^ (N + 2) ≠ 0 := by
        have : r - r ^ (N + 2) = r * (1 - r ^ (N + 1)) := by rw [pow_succ']; ring
        rw [this]
        exact mul_ne_zero hr0 (sub_ne_zero.mpr fun hc => hrne (N + 1) (by omega) hc.symm)
      have hzero : coeff (N + 2) (G₁ - G₂) * (r - r ^ (N + 2)) = 0 := by linear_combination -hL
      rw [map_sub] at hzero
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hne)

/-- `C a` divides a series exactly when `a` divides every coefficient. -/
theorem C_dvd_iff_forall_coeff_dvd {a : R} {p : PowerSeries R} :
    C a ∣ p ↔ ∀ n, a ∣ coeff n p := by
  constructor
  · rintro ⟨v, rfl⟩ n
    exact ⟨coeff n v, by rw [coeff_C_mul]⟩
  · intro h
    choose b hb using h
    exact ⟨mk b, PowerSeries.ext fun n => by rw [coeff_C_mul, coeff_mk]; exact hb n⟩

/-- Congruence modulo `(a) · R⟦X⟧` in terms of divisibility. -/
theorem smodEq_map_C_span_iff {a : R} {p v : PowerSeries R} :
    p ≡ v [SMOD (Ideal.span {a}).map (C : R →+* PowerSeries R)] ↔ C a ∣ p - v := by
  rw [SModEq.sub_mem, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]

end CoeffLemmas

section MvLemmas

variable {R S σ : Type*} [CommRing R] [CommRing S]

/-- `toMvPowerSeries` commutes with a coefficient ring map. -/
theorem map_toMvPowerSeries (φ : R →+* S) (p : PowerSeries R) (i : σ) :
    MvPowerSeries.map φ (p.toMvPowerSeries i) = (PowerSeries.map φ p).toMvPowerSeries i := by
  rw [toMvPowerSeries_apply, toMvPowerSeries_apply,
    map_subst (HasSubst.of_constantCoeff_zero (by simp)), MvPowerSeries.map_X]

/-- Substituting a family into `p(X i)` is substituting the `i`-th member into `p`. -/
theorem subst_toMvPowerSeries {a : σ → MvPowerSeries σ S} (ha : MvPowerSeries.HasSubst a)
    (p : PowerSeries R) [Algebra R S] (i : σ) :
    MvPowerSeries.subst a (p.toMvPowerSeries i) = p.subst (a i) := by
  rw [toMvPowerSeries_apply, subst, MvPowerSeries.subst_comp_subst_apply
    (MvPowerSeries.hasSubst_of_constantCoeff_zero (by simp)) ha, subst]
  simp [MvPowerSeries.subst_X ha]

/-- `(p ∘ q)(X i) = p(q(X i))`. -/
theorem toMvPowerSeries_comp {p q : PowerSeries R} (hq : HasSubst q) (i : σ) :
    (p.comp q).toMvPowerSeries i = p.subst (q.toMvPowerSeries i) := by
  rw [toMvPowerSeries_apply, toMvPowerSeries_apply, comp,
    subst_comp_subst_apply hq (HasSubst.of_constantCoeff_zero (by simp)) p]

end MvLemmas

end PowerSeries

namespace FormalGroup.LubinTate

section

variable {K : Type*} [Field K] [ValuativeRel K]
  [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]

/-! # §2 of Lubin–Tate 1965 — the reciprocity law

This file proves **Lemma 2**, constructs the reciprocity map `r_π`, and proves **Theorem 3**,
continuing `FormalGroupLaws.LubinTateTheory.Theorem2`. It is free of `sorry`; what is still taken
as input (rather than built here) is packaged as explicit data or hypotheses:
`IsFrobeniusOfUnramifiedCompletion` for `B̂ = 𝒪̂_{K^ur}` and its Frobenius, and `ReciprocityData`
for the `π`-adic splitting of `k^×` together with the Theorem 2(e) action of `U` on `L_π`.

Notation, following the paper: `A = 𝒪[K]`, `k = K`, `U = A^×`, `π`/`ω` prime (uniformizing)
elements of `A`, `f ∈ 𝓕_π`, `g ∈ 𝓕_ω` the associated Lubin–Tate series, `F_f`/`F_g` their formal
groups, `[a]_f = SMul f f a` the `A`-action.

* `T` = maximal unramified extension of `k`; `σ` = Frobenius automorphism of `T/k`.
* `L_π = k(Λ_f)` is totally ramified over `k`, linearly disjoint from `T`, so
  `G(L_π T / k) ≅ G(L_π / k) × G(T / k) = G_π × G(T/k)`. We model this product decomposition
  directly by taking the Galois group of the compositum to be `(L ≃ₐ[K] L) × (T ≃ₐ[K] T)`.
* `r_π : k^× → G(L_π T / k)` is the reciprocity homomorphism defined by (a)/(b), equivalently
  (14)/(15).

Modelling caveats (as with Theorem 2): the maximal unramified extension `T`, its Frobenius, the
completion `Bhat`, and the compositum `L_π T` are taken as abstract data (`variable`s) satisfying the
paper's structural hypotheses, rather than constructed from scratch. -/

/-! ## Lemma 2

Let `Bhat` be the completion of the ring of integers `B` in the maximal unramified extension `T` of
`k`, with Frobenius `σ` acting on `Bhat`. For prime elements `π`, `ω = u·π` (`u ∈ U`) and series
`f ∈ 𝓕_π`, `g ∈ 𝓕_ω`, there is a formal series `θ(X)` over `Bhat` with `θ(X) ≡ εX (mod deg 2)`,
`ε` a unit, satisfying (16)–(18). -/

section Lemma2

local notation "q" => Fintype.card (IsLocalRing.ResidueField (Valuation.integer (valuation K)))

variable {π ω : (valuation K).Uniformizer} (u : (𝒪[K])ˣ)
  (hω : ω.val = (u : 𝒪[K]) * π.val) (f : 𝓕 π) (g : 𝓕 ω)
  (Bhat : Type*) [CommRing Bhat] [Algebra 𝒪[K] Bhat] (frob : Bhat ≃ₐ[𝒪[K]] Bhat)

/-- Base change of a power series from `A = 𝒪[K]` to `B̂`. -/
abbrev baseChange (p : PowerSeries 𝒪[K]) : PowerSeries Bhat :=
  PowerSeries.map (algebraMap 𝒪[K] Bhat) p

/-- The Frobenius twist `θ ↦ θ^σ`, i.e. `σ` applied to each coefficient. -/
abbrev frobSeries (θ : PowerSeries Bhat) : PowerSeries Bhat :=
  PowerSeries.map frob.toAlgHom.toRingHom θ

/-- `[a]_f` (for `f ∈ 𝓕_π`) read as a power series over `B̂`. -/
abbrev smulSeries (a : 𝒪[K]) : PowerSeries Bhat :=
  baseChange Bhat (SMul f f a).toPowerSeries

omit [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K] in
/-- Base change preserves substitutability: a series over `A` with zero constant term is still
substitutable after base change to `B̂`. -/
theorem hasSubst_baseChange {p : PowerSeries 𝒪[K]} (hp : PowerSeries.constantCoeff p = 0) :
    PowerSeries.HasSubst (baseChange Bhat p) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hp, map_zero])

omit [IsUniformAddGroup K] in
/-- A base-changed series has coefficients in `A`, hence is fixed by `σ`. -/
theorem frobSeries_baseChange (p : PowerSeries 𝒪[K]) :
    frobSeries Bhat frob (baseChange Bhat p) = baseChange Bhat p := by
  ext n
  simp [PowerSeries.coeff_map]

omit [IsUniformAddGroup K] in
/-- `[a]_f ∘ [b]_f = [ab]_f`, over `B̂`. -/
theorem smulSeries_subst (a b : 𝒪[K]) :
    PowerSeries.subst (smulSeries f Bhat b) (smulSeries f Bhat a)
      = smulSeries f Bhat (a * b) := by
  have hbs : PowerSeries.HasSubst (SMul f f b).toPowerSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (SMul f f b).zero_constantCoeff
  calc PowerSeries.subst (smulSeries f Bhat b) (smulSeries f Bhat a)
      = baseChange Bhat ((SMul f f a).toPowerSeries.subst (SMul f f b).toPowerSeries) :=
        (PowerSeries.map_subst hbs _).symm
    _ = smulSeries f Bhat (a * b) := by
        rw [SMul_tower (f := f) (g := f) (h := f) (a := a) (b := b)]


/-- The structural hypotheses on the pair `(B̂, σ)` that the proof of Lemma 2 uses, where `B̂` is
the completion of the ring of integers of the maximal unramified extension `T/k` and `σ` is the
Frobenius. Everything the paper needs about `B̂` is isolated here:

* `σ - 1` is surjective on the additive group `B̂` and on the unit group `B̂ˣ` — this is the only
  place unramifiedness enters, and it is what makes the coefficientwise construction of `φ` work;
* `A = 𝒪[K]` is exactly the fixed ring of `σ` — this is what lets `h = φ^σ ∘ f ∘ φ⁻¹` descend
  from `B̂` to `A`;
* `σ` lifts the `q`-power Frobenius of the residue field — this is what gives `h ≡ X^q (mod π)`,
  hence `h ∈ 𝓕_ω`. -/
structure IsFrobeniusOfUnramifiedCompletion : Prop where
  /-- `σ - 1` is surjective on the additive group of `B̂`. -/
  sub_frob_surjective : ∀ c : Bhat, ∃ a : Bhat, a - frob a = c
  /-- `σ - 1` is surjective on the unit group `B̂ˣ`. -/
  units_frob_surjective : ∀ v : Bhatˣ, ∃ ε : Bhatˣ, frob (ε : Bhat) = (ε : Bhat) * (v : Bhat)
  /-- `A = 𝒪[K]` embeds into `B̂`. -/
  algebraMap_injective : Function.Injective (algebraMap 𝒪[K] Bhat)
  /-- The fixed ring of `σ` is the image of `A = 𝒪[K]`. -/
  mem_range_of_frob_eq : ∀ b : Bhat, frob b = b → b ∈ (algebraMap 𝒪[K] Bhat).range
  /-- `σ` lifts the `q`-power Frobenius of the residue field: `σ b ≡ b ^ q (mod 𝓂)`. -/
  frob_sub_pow_mem : ∀ b : Bhat, frob b - b ^ q ∈ (𝓂[K]).map (algebraMap 𝒪[K] Bhat)
  /-- The series-level form of `frob_sub_pow_mem`: `p^q ≡ p^σ(X^q) (mod 𝓂 B̂)`. This follows from
  the pointwise version once one knows `x ↦ x^q` is additive modulo `𝓂 B̂`, i.e. that `B̂ ⧸ 𝓂 B̂`
  has characteristic `p` with `q = p^t`; since the data here never mentions `p` or `t`, it is
  recorded separately. (Over `A` the analogue is easy — the residue field of `A` is *finite* of
  size `q`, so `x ↦ x^q` is the identity there; over `B̂` it is a genuine Frobenius, which is
  exactly why the paper needs `σ` to lift it.) -/
  frobSeries_pow_mem : ∀ p : PowerSeries Bhat,
    p ^ q - PowerSeries.subst (PowerSeries.X ^ q) (PowerSeries.map frob.toAlgHom.toRingHom p)
      ∈ ((𝓂[K]).map (algebraMap 𝒪[K] Bhat)).map PowerSeries.C
  /-- `𝓂[K]` is the contraction of `𝓂 B̂`, i.e. `B̂ / A` is unramified. Needed to descend
  congruences modulo the maximal ideal from `B̂` back to `A`. -/
  mem_maximalIdeal_of_algebraMap_mem : ∀ a : 𝒪[K],
    algebraMap 𝒪[K] Bhat a ∈ (𝓂[K]).map (algebraMap 𝒪[K] Bhat) → a ∈ 𝓂[K]

/-! #### Step 1: the unit `ε` -/

/-- The unit `ε^σ = ε·u` of `B̂ˣ`. -/
def epsFrob (ε : Bhatˣ) : Bhatˣ := ε * Units.map (algebraMap 𝒪[K] Bhat).toMonoidHom u

omit [IsUniformAddGroup K] in
@[simp] theorem coe_epsFrob (ε : Bhatˣ) :
    ((epsFrob u Bhat ε : Bhatˣ) : Bhat) = (ε : Bhat) * algebraMap 𝒪[K] Bhat (u : 𝒪[K]) := rfl

/-- The correction coefficient used at level `n` when building `φ`: by surjectivity of `σ - 1` on
`B̂` it solves `a - a^σ = (ε^σ)^{-n}·(coeff n (ψ^σ) - coeff n (ψ ∘ [u]_f))`. -/
def phiCorr (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) (ε : Bhatˣ)
    (ψ : PowerSeries Bhat) (n : ℕ) : Bhat :=
  (hB.sub_frob_surjective ((((epsFrob u Bhat ε) ^ n)⁻¹ : Bhatˣ) *
    (PowerSeries.coeff n (frobSeries Bhat frob ψ)
      - PowerSeries.coeff n (ψ.subst (smulSeries f Bhat (u : 𝒪[K])))))).choose

theorem phiCorr_spec (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) (ε : Bhatˣ)
    (ψ : PowerSeries Bhat) (n : ℕ) :
    phiCorr u f Bhat frob hB ε ψ n - frob (phiCorr u f Bhat frob hB ε ψ n)
      = (((epsFrob u Bhat ε) ^ n)⁻¹ : Bhatˣ) *
        (PowerSeries.coeff n (frobSeries Bhat frob ψ)
          - PowerSeries.coeff n (ψ.subst (smulSeries f Bhat (u : 𝒪[K])))) :=
  (hB.sub_frob_surjective _).choose_spec

/-- The successive approximations to the series `φ` of (16): `φ₀ = 0`, `φ₁ = εX`, and `φₙ₊₁` is
`φₙ` corrected by the single monomial in degree `n+1` that kills the degree-`n+1` coefficient of
`φ^σ - φ ∘ [u]_f`. This is the analogue of `Phi_aux` in the constructive lemma. -/
def phiAux (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) (ε : Bhatˣ) :
    ℕ → PowerSeries Bhat
  | 0 => 0
  | 1 => PowerSeries.C (ε : Bhat) * PowerSeries.X
  | (n + 2) =>
      phiAux hB ε (n + 1)
        + PowerSeries.C (phiCorr u f Bhat frob hB ε (phiAux hB ε (n + 1)) (n + 2)
            * (ε : Bhat) ^ (n + 2)) * PowerSeries.X ^ (n + 2)

/-- **Lemma 2, step 1.** The unit `ε ∈ B̂ˣ` with `ε^σ = ε u`, obtained from the surjectivity of
`ε ↦ ε^{σ-1}` on `B̂ˣ`. It is the linear coefficient of the series `φ` built below. -/
def epsUnit (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) : Bhatˣ :=
  (hB.units_frob_surjective (Units.map (algebraMap 𝒪[K] Bhat).toMonoidHom u)).choose

omit [IsUniformAddGroup K] in
/-- The defining property of `epsUnit`: `ε^σ = ε u`. -/
theorem frob_epsUnit (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) :
    frob ((epsUnit u Bhat frob hB : Bhatˣ) : Bhat)
      = ((epsUnit u Bhat frob hB : Bhatˣ) : Bhat) * algebraMap 𝒪[K] Bhat (u : 𝒪[K]) :=
  (hB.units_frob_surjective _).choose_spec

omit [IsUniformAddGroup K] in
/-- The linear coefficient of `[a]_f` is `a`. -/
theorem coeff_one_SMul {ρ : (valuation K).Uniformizer} (f' g' : 𝓕 ρ) (a : 𝒪[K]) :
    PowerSeries.coeff 1 (SMul f' g' a).toPowerSeries = a := by
  have h := congrArg (fun p : Polynomial 𝒪[K] => p.coeff 1) (SMul_trunc_two (f := f') (g := g')
    (a := a))
  simpa [PowerSeries.coeff_trunc] using h

omit [IsUniformAddGroup K] in
/-- The linear coefficient of `[u]_f` over `B̂` is the image of `u`; in particular it is a unit. -/
theorem coeff_one_smulSeries (a : 𝒪[K]) :
    PowerSeries.coeff 1 (smulSeries f Bhat a) = algebraMap 𝒪[K] Bhat a := by
  rw [smulSeries, baseChange, PowerSeries.coeff_map, coeff_one_SMul]

omit [IsUniformAddGroup K] in
theorem constantCoeff_smulSeries (a : 𝒪[K]) :
    PowerSeries.constantCoeff (smulSeries f Bhat a) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, smulSeries, baseChange,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    (SMul f f a).zero_constantCoeff, map_zero]

omit [IsUniformAddGroup K] in
/-- Adding a degree-`n` monomial changes the degree-`n` coefficient of the Frobenius twist by
`σ` of that monomial's coefficient, and nothing below degree `n`. -/
theorem coeff_frobSeries_add_monomial (ψ : PowerSeries Bhat) (c : Bhat) (n m : ℕ) :
    PowerSeries.coeff m
        (frobSeries Bhat frob (ψ + PowerSeries.C c * PowerSeries.X ^ n))
      = PowerSeries.coeff m (frobSeries Bhat frob ψ) + (if m = n then frob c else 0) := by
  have : frobSeries Bhat frob (ψ + PowerSeries.C c * PowerSeries.X ^ n)
      = frobSeries Bhat frob ψ + PowerSeries.C (frob c) * PowerSeries.X ^ n := by
    simp [frobSeries, PowerSeries.map_C, PowerSeries.map_X]
  rw [this, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp

omit [IsUniformAddGroup K] in
/-- Adding a degree-`n` monomial changes the degree-`n` coefficient of `ψ ∘ A` by
`c · (coeff 1 A)^n`, and nothing below degree `n`. -/
theorem coeff_subst_add_monomial {A : PowerSeries Bhat} (hA : PowerSeries.constantCoeff A = 0)
    (hAs : PowerSeries.HasSubst A) (ψ : PowerSeries Bhat) (c : Bhat) (n m : ℕ) (hm : m ≤ n) :
    PowerSeries.coeff m ((ψ + PowerSeries.C c * PowerSeries.X ^ n).subst A)
      = PowerSeries.coeff m (ψ.subst A)
        + (if m = n then c * PowerSeries.coeff 1 A ^ n else 0) := by
  rw [PowerSeries.subst_add hAs, PowerSeries.subst_C_mul_X_pow hAs, map_add,
    PowerSeries.coeff_C_mul]
  rcases eq_or_lt_of_le hm with rfl | hlt
  · rw [if_pos rfl, PowerSeries.coeff_self_pow hA]
  · rw [if_neg (by omega), PowerSeries.coeff_pow_of_lt hA hlt, mul_zero, _root_.add_zero]

/-- **Lemma 2, step 2 (the correction works).** Adding the monomial
`phiCorr ψ n · εⁿ · Xⁿ` to `ψ` makes the degree-`n` coefficients of `ψ^σ` and `ψ ∘ [u]_f` agree.

This is the computation from the paper: writing `c = a εⁿ`, the new degree-`n` coefficient of
`ψ^σ - ψ ∘ [u]_f` is `(P - Q) - (a - a^σ)(ε^σ)ⁿ`, which vanishes by the choice of `a`. -/
theorem coeff_correction_eq (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) (ε : Bhatˣ)
    (hε : frob (ε : Bhat) = (ε : Bhat) * algebraMap 𝒪[K] Bhat (u : 𝒪[K]))
    (ψ : PowerSeries Bhat) (n : ℕ) :
    PowerSeries.coeff n (frobSeries Bhat frob
        (ψ + PowerSeries.C (phiCorr u f Bhat frob hB ε ψ n * (ε : Bhat) ^ n)
          * PowerSeries.X ^ n))
      = PowerSeries.coeff n
          ((ψ + PowerSeries.C (phiCorr u f Bhat frob hB ε ψ n * (ε : Bhat) ^ n)
            * PowerSeries.X ^ n).subst (smulSeries f Bhat (u : 𝒪[K]))) := by
  have hA0 : PowerSeries.constantCoeff (smulSeries f Bhat (u : 𝒪[K])) = 0 :=
    constantCoeff_smulSeries f Bhat (u : 𝒪[K])
  have hAs : PowerSeries.HasSubst (smulSeries f Bhat (u : 𝒪[K])) :=
    hasSubst_baseChange Bhat (SMul f f (u : 𝒪[K])).zero_constantCoeff
  rw [coeff_frobSeries_add_monomial Bhat frob ψ _ n n, if_pos rfl,
    coeff_subst_add_monomial Bhat hA0 hAs ψ _ n n le_rfl, if_pos rfl,
    coeff_one_smulSeries f Bhat (u : 𝒪[K])]
  set a := phiCorr u f Bhat frob hB ε ψ n with hadef
  set P := PowerSeries.coeff n (frobSeries Bhat frob ψ) with hP
  set Q := PowerSeries.coeff n (ψ.subst (smulSeries f Bhat (u : 𝒪[K]))) with hQ
  set E := epsFrob u Bhat ε with hE
  have hspec : a - frob a = (((E ^ n)⁻¹ : Bhatˣ) : Bhat) * (P - Q) :=
    phiCorr_spec u f Bhat frob hB ε ψ n
  have hEn : ((E ^ n : Bhatˣ) : Bhat)
      = (ε : Bhat) ^ n * algebraMap 𝒪[K] Bhat (u : 𝒪[K]) ^ n := by
    rw [Units.val_pow_eq_pow_val, hE, coe_epsFrob, mul_pow]
  have key : (a - frob a) * ((E ^ n : Bhatˣ) : Bhat) = P - Q := by
    rw [hspec, mul_comm ((((E ^ n)⁻¹ : Bhatˣ) : Bhat)) (P - Q), mul_assoc, Units.inv_mul, mul_one]
  have hfrob : frob (a * (ε : Bhat) ^ n) = frob a * ((E ^ n : Bhatˣ) : Bhat) := by
    rw [map_mul, map_pow, hε, hEn, mul_pow]
  rw [hfrob, mul_assoc a, ← hEn]
  linear_combination -key

/-! #### Step 2: the auxiliary series `φ` solving (16)

`φ` is built one coefficient at a time: `φ₁ = εX`, and if `φₙ` already satisfies (16) modulo
degree `n+1`, one corrects it by a single monomial. -/

/-- One correction step towards `φ`: `phiStep ψ n` adds to `ψ` the single degree-`(n+1)`
monomial that makes `ψ^σ` and `ψ ∘ [u]_f` agree in degree `n+1`. -/
def phiStep (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) (ε : Bhatˣ)
    (ψ : PowerSeries Bhat) (n : ℕ) : PowerSeries Bhat :=
  ψ + PowerSeries.C (phiCorr u f Bhat frob hB ε ψ (n + 1) * (ε : Bhat) ^ (n + 1))
    * PowerSeries.X ^ (n + 1)

omit [IsUniformAddGroup K] in
/-- **Lemma 2, step 2 (inductive step, part 1).** The correction does not disturb the coefficients
below degree `n+1`. -/
theorem trunc_phiStep (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) (ε : Bhatˣ)
    (ψ : PowerSeries Bhat) (n : ℕ) :
    PowerSeries.trunc (n + 1) (phiStep u f Bhat frob hB ε ψ n) = PowerSeries.trunc (n + 1) ψ := by
  ext m
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
  split_ifs with hm
  · rw [phiStep, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (by omega),
      mul_zero, _root_.add_zero]
  · rfl

/-- **Lemma 2, step 2 (inductive step, part 2).** If `ψ` satisfies (16) modulo degree `n+1`, then
`phiStep ψ n` satisfies it modulo degree `n+2`.

This is the computation from the paper: writing the correction as `a ε^{n+1} X^{n+1}`, the new
degree-`(n+1)` coefficient of `ψ^σ - ψ ∘ [u]_f` is `(P - Q) - (a - a^σ)(ε^σ)^{n+1}`, which
vanishes by the choice of `a` in `phiCorr`. -/
theorem trunc_frobSeries_phiStep (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob)
    (ε : Bhatˣ) (hε : frob (ε : Bhat) = (ε : Bhat) * algebraMap 𝒪[K] Bhat (u : 𝒪[K]))
    (n : ℕ) (φ : PowerSeries Bhat)
    (hφ : PowerSeries.trunc (n + 1) (frobSeries Bhat frob φ)
        = PowerSeries.trunc (n + 1) (φ.comp (smulSeries f Bhat (u : 𝒪[K])))) :
    PowerSeries.trunc (n + 2) (frobSeries Bhat frob (phiStep u f Bhat frob hB ε φ n))
      = PowerSeries.trunc (n + 2)
          ((phiStep u f Bhat frob hB ε φ n).comp (smulSeries f Bhat (u : 𝒪[K]))) := by
  have hA0 : PowerSeries.constantCoeff (smulSeries f Bhat (u : 𝒪[K])) = 0 :=
    constantCoeff_smulSeries f Bhat (u : 𝒪[K])
  have hAs : PowerSeries.HasSubst (smulSeries f Bhat (u : 𝒪[K])) :=
    hasSubst_baseChange Bhat (SMul f f (u : 𝒪[K])).zero_constantCoeff
  simp only [PowerSeries.comp, phiStep] at hφ ⊢
  ext m
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
  split_ifs with hm
  · rcases Nat.lt_or_ge m (n + 1) with hmn | hmn
    · rw [coeff_frobSeries_add_monomial Bhat frob φ _ (n + 1) m, if_neg (by omega),
        _root_.add_zero, coeff_subst_add_monomial Bhat hA0 hAs φ _ (n + 1) m (by omega),
        if_neg (by omega), _root_.add_zero]
      have hc := congrArg (fun p : Polynomial Bhat => p.coeff m) hφ
      simpa [PowerSeries.coeff_trunc, hmn] using hc
    · have hm1 : m = n + 1 := by omega
      subst hm1
      exact coeff_correction_eq u f Bhat frob hB ε hε φ (n + 1)
  · rfl

/-- The series `φ` of (16), defined — as `Phi` is in the constructive lemma — as the
coefficientwise limit of the approximations: its degree-`n` coefficient is the degree-`n`
coefficient of `phiAux n`. -/
def phi (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) (ε : Bhatˣ) : PowerSeries Bhat :=
  PowerSeries.mk fun n => PowerSeries.coeff n (phiAux u f Bhat frob hB ε n)

omit [IsUniformAddGroup K] in
theorem coeff_phi (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) (ε : Bhatˣ) (n : ℕ) :
    PowerSeries.coeff n (phi u f Bhat frob hB ε)
      = PowerSeries.coeff n (phiAux u f Bhat frob hB ε n) :=
  PowerSeries.coeff_mk n _

omit [IsUniformAddGroup K] in
/-- The approximations stabilise: passing from `phiAux n` to `phiAux (n+1)` only changes the
degree-`(n+1)` coefficient. -/
theorem coeff_phiAux_succ (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) (ε : Bhatˣ)
    {m n : ℕ} (hm : m ≤ n) :
    PowerSeries.coeff m (phiAux u f Bhat frob hB ε (n + 1))
      = PowerSeries.coeff m (phiAux u f Bhat frob hB ε n) := by
  match n with
  | 0 =>
    have hm0 : m = 0 := by omega
    subst hm0
    simp [phiAux]
  | (k + 1) =>
    rw [show phiAux u f Bhat frob hB ε (k + 2)
        = phiAux u f Bhat frob hB ε (k + 1)
          + PowerSeries.C (phiCorr u f Bhat frob hB ε (phiAux u f Bhat frob hB ε (k + 1)) (k + 2)
              * (ε : Bhat) ^ (k + 2)) * PowerSeries.X ^ (k + 2) from rfl,
      map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero,
      _root_.add_zero]

omit [IsUniformAddGroup K] in
/-- `φ` agrees with `phiAux n` up to degree `n`. -/
theorem coeff_phi_eq (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) (ε : Bhatˣ) {m : ℕ} :
    ∀ n, m ≤ n → PowerSeries.coeff m (phi u f Bhat frob hB ε)
      = PowerSeries.coeff m (phiAux u f Bhat frob hB ε n) := by
  intro n
  induction n with
  | zero =>
    intro h
    have hm0 : m = 0 := by omega
    subst hm0
    exact coeff_phi u f Bhat frob hB ε 0
  | succ k ih =>
    intro h
    rcases Nat.lt_or_ge m (k + 1) with hlt | hge
    · rw [coeff_phiAux_succ u f Bhat frob hB ε (by omega : m ≤ k)]
      exact ih (by omega)
    · have hmk : m = k + 1 := by omega
      subst hmk
      exact coeff_phi u f Bhat frob hB ε (k + 1)

/-- The invariant maintained by the construction: `phiAux n` satisfies (16) up to degree `n`. -/
theorem coeff_frobSeries_phiAux (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) (ε : Bhatˣ)
    (hε : frob (ε : Bhat) = (ε : Bhat) * algebraMap 𝒪[K] Bhat (u : 𝒪[K])) :
    ∀ n, ∀ m ≤ n,
      PowerSeries.coeff m (frobSeries Bhat frob (phiAux u f Bhat frob hB ε n))
        = PowerSeries.coeff m
            ((phiAux u f Bhat frob hB ε n).subst (smulSeries f Bhat (u : 𝒪[K]))) := by
  have hA0 : PowerSeries.constantCoeff (smulSeries f Bhat (u : 𝒪[K])) = 0 :=
    constantCoeff_smulSeries f Bhat (u : 𝒪[K])
  have hAs : PowerSeries.HasSubst (smulSeries f Bhat (u : 𝒪[K])) :=
    hasSubst_baseChange Bhat (SMul f f (u : 𝒪[K])).zero_constantCoeff
  intro n
  induction n with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    have hz : (0 : PowerSeries Bhat).subst (smulSeries f Bhat (u : 𝒪[K])) = 0 := by
      rw [← PowerSeries.coe_substAlgHom hAs, map_zero]
    show PowerSeries.coeff 0 (frobSeries Bhat frob 0) = PowerSeries.coeff 0
      ((0 : PowerSeries Bhat).subst (smulSeries f Bhat (u : 𝒪[K])))
    rw [hz, map_zero]
    simp [frobSeries]
  | succ k ih =>
    match k with
    | 0 =>
      intro m hm
      have h1 : phiAux u f Bhat frob hB ε 1 = PowerSeries.C (ε : Bhat) * PowerSeries.X := rfl
      have hL : frobSeries Bhat frob (PowerSeries.C (ε : Bhat) * PowerSeries.X)
          = PowerSeries.C (frob (ε : Bhat)) * PowerSeries.X := by
        simp [frobSeries, PowerSeries.map_C, PowerSeries.map_X]
      have hR : (PowerSeries.C (ε : Bhat) * PowerSeries.X).subst (smulSeries f Bhat (u : 𝒪[K]))
          = PowerSeries.C (ε : Bhat) * smulSeries f Bhat (u : 𝒪[K]) := by
        rw [PowerSeries.subst_mul hAs, PowerSeries.subst_C, PowerSeries.subst_X hAs]
        rfl
      rw [h1, hL, hR, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
      interval_cases m
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, hA0, mul_zero]
        simp
      · rw [coeff_one_smulSeries f Bhat (u : 𝒪[K]), hε]
        simp
    | (j + 1) =>
      intro m hm
      have hsucc : phiAux u f Bhat frob hB ε (j + 2)
          = phiAux u f Bhat frob hB ε (j + 1)
            + PowerSeries.C (phiCorr u f Bhat frob hB ε (phiAux u f Bhat frob hB ε (j + 1)) (j + 2)
                * (ε : Bhat) ^ (j + 2)) * PowerSeries.X ^ (j + 2) := rfl
      rcases Nat.lt_or_ge m (j + 2) with hlt | hge
      · rw [hsucc, coeff_frobSeries_add_monomial Bhat frob _ _ (j + 2) m, if_neg (by omega),
          _root_.add_zero, coeff_subst_add_monomial Bhat hA0 hAs _ _ (j + 2) m (by omega),
          if_neg (by omega), _root_.add_zero]
        exact ih m (by omega)
      · have hmj : m = j + 2 := by omega
        subst hmj
        rw [hsucc]
        exact coeff_correction_eq u f Bhat frob hB ε hε _ (j + 2)

omit [IsUniformAddGroup K] in
/-- **Lemma 2, step 2 (limit), part 1.** `φ` has zero constant term. -/
theorem constantCoeff_phi (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) (ε : Bhatˣ) :
    PowerSeries.constantCoeff (phi u f Bhat frob hB ε) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_phi_eq u f Bhat frob hB ε 0 le_rfl]
  rfl

omit [IsUniformAddGroup K] in
/-- **Lemma 2, step 2 (limit), part 2.** The linear coefficient of `φ` is the unit `ε`. -/
theorem coeff_one_phi (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) (ε : Bhatˣ) :
    PowerSeries.coeff 1 (phi u f Bhat frob hB ε) = (ε : Bhat) := by
  rw [coeff_phi_eq u f Bhat frob hB ε 1 le_rfl,
    show phiAux u f Bhat frob hB ε 1 = PowerSeries.C (ε : Bhat) * PowerSeries.X from rfl,
    PowerSeries.coeff_C_mul]
  simp

omit [IsUniformAddGroup K] in
theorem isUnit_coeff_one_phi (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) (ε : Bhatˣ) :
    IsUnit (PowerSeries.coeff 1 (phi u f Bhat frob hB ε)) := by
  rw [coeff_one_phi]
  exact ε.isUnit

/-- **Lemma 2, step 2 (limit), part 3.** The limit `φ` satisfies (16) exactly:
`φ^σ = φ ∘ [u]_f`. The approximations stabilise coefficientwise (each correction touches only one
degree), and the degree-`n` coefficient of `φ ∘ [u]_f` only sees `φ` up to degree `n`
(`PowerSeries.coeff_subst_congr`), so the invariant `coeff_frobSeries_phiAux` passes to the
limit. -/
theorem frobSeries_phi (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) (ε : Bhatˣ)
    (hε : frob (ε : Bhat) = (ε : Bhat) * algebraMap 𝒪[K] Bhat (u : 𝒪[K])) :
    frobSeries Bhat frob (phi u f Bhat frob hB ε)
      = (phi u f Bhat frob hB ε).comp (smulSeries f Bhat (u : 𝒪[K])) := by
  have hA0 : PowerSeries.constantCoeff (smulSeries f Bhat (u : 𝒪[K])) = 0 :=
    constantCoeff_smulSeries f Bhat (u : 𝒪[K])
  have hAs : PowerSeries.HasSubst (smulSeries f Bhat (u : 𝒪[K])) :=
    hasSubst_baseChange Bhat (SMul f f (u : 𝒪[K])).zero_constantCoeff
  simp only [PowerSeries.comp]
  ext n
  have hphi : ∀ m ≤ n, PowerSeries.coeff m (phi u f Bhat frob hB ε)
      = PowerSeries.coeff m (phiAux u f Bhat frob hB ε n) :=
    fun m hm => coeff_phi_eq u f Bhat frob hB ε n hm
  calc PowerSeries.coeff n (frobSeries Bhat frob (phi u f Bhat frob hB ε))
      = frob (PowerSeries.coeff n (phi u f Bhat frob hB ε)) := rfl
    _ = frob (PowerSeries.coeff n (phiAux u f Bhat frob hB ε n)) := by rw [hphi n le_rfl]
    _ = PowerSeries.coeff n (frobSeries Bhat frob (phiAux u f Bhat frob hB ε n)) := rfl
    _ = PowerSeries.coeff n
          ((phiAux u f Bhat frob hB ε n).subst (smulSeries f Bhat (u : 𝒪[K]))) :=
        coeff_frobSeries_phiAux u f Bhat frob hB ε hε n n le_rfl
    _ = PowerSeries.coeff n
          ((phi u f Bhat frob hB ε).subst (smulSeries f Bhat (u : 𝒪[K]))) :=
        (PowerSeries.coeff_subst_congr hA0 hAs hphi).symm

/-! #### The canonical `φ`

From here on we work with the explicit series produced by step 2. -/

/-- The series `φ` of step 2, for the canonical unit `ε = epsUnit`. -/
def phiOf (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) : PowerSeries Bhat :=
  phi u f Bhat frob hB (epsUnit u Bhat frob hB)

omit [IsUniformAddGroup K] in
theorem constantCoeff_phiOf (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) :
    PowerSeries.constantCoeff (phiOf u f Bhat frob hB) = 0 :=
  constantCoeff_phi u f Bhat frob hB _

omit [IsUniformAddGroup K] in
theorem isUnit_coeff_one_phiOf (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) :
    IsUnit (PowerSeries.coeff 1 (phiOf u f Bhat frob hB)) :=
  isUnit_coeff_one_phi u f Bhat frob hB _

/-- (16) for the canonical `φ`. -/
theorem frobSeries_phiOf (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) :
    frobSeries Bhat frob (phiOf u f Bhat frob hB)
      = (phiOf u f Bhat frob hB).comp (smulSeries f Bhat (u : 𝒪[K])) :=
  frobSeries_phi u f Bhat frob hB _ (frob_epsUnit u Bhat frob hB)

/-! #### Step 3: the conjugate `h = φ^σ ∘ f ∘ φ⁻¹`

`φ` has zero constant term and unit linear coefficient, so it is invertible for substitution and
`h = φ^σ ∘ f ∘ φ⁻¹` makes sense. Its characteristic property is `h ∘ φ = φ^σ ∘ f`, which is how it
is used below; no substitution inverse appears in any statement. -/

/-- **Lemma 2, step 3.** The conjugate `h = φ^σ ∘ f ∘ φ⁻¹`. -/
def conjSeries (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) : PowerSeries Bhat :=
  ((frobSeries Bhat frob (phiOf u f Bhat frob hB)).comp
      (baseChange Bhat f.toPowerSeries)).comp
    ((phiOf u f Bhat frob hB).substInvOfIsUnit (isUnit_coeff_one_phiOf u f Bhat frob hB))

theorem constantCoeff_conjSeries (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) :
    PowerSeries.constantCoeff (conjSeries u f Bhat frob hB) = 0 := by
  have hf0 : PowerSeries.constantCoeff (baseChange Bhat f.toPowerSeries) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_F, map_zero]
  have hφσ0 : PowerSeries.constantCoeff (frobSeries Bhat frob (phiOf u f Bhat frob hB)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_phiOf, map_zero]
  exact PowerSeries.constantCoeff_subst_eq_zero
    (PowerSeries.constantCoeff_substInvOfIsUnit _ _) _
    (PowerSeries.constantCoeff_subst_eq_zero hf0 _ hφσ0)

/-- The characteristic property of `conjSeries`: `h ∘ φ = φ^σ ∘ f`. -/
theorem conjSeries_comp_phiOf (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) :
    (conjSeries u f Bhat frob hB).comp (phiOf u f Bhat frob hB)
      = (frobSeries Bhat frob (phiOf u f Bhat frob hB)).comp
          (baseChange Bhat f.toPowerSeries) := by
  have hφs : PowerSeries.HasSubst (phiOf u f Bhat frob hB) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_phiOf u f Bhat frob hB)
  have hinv : PowerSeries.HasSubst
      ((phiOf u f Bhat frob hB).substInvOfIsUnit (isUnit_coeff_one_phiOf u f Bhat frob hB)) :=
    PowerSeries.HasSubst.substInvOfIsUnit _ _
  show PowerSeries.subst (phiOf u f Bhat frob hB) (PowerSeries.subst
    ((phiOf u f Bhat frob hB).substInvOfIsUnit (isUnit_coeff_one_phiOf u f Bhat frob hB)) _) = _
  rw [PowerSeries.subst_comp_subst_apply hinv hφs,
    PowerSeries.subst_substInvOfIsUnit_left _ (constantCoeff_phiOf u f Bhat frob hB) _,
    PowerSeries.X_subst]

include hω in
/-- **Lemma 2, step 3 (`h` conjugates `[ω]_f`).** Substituting (16) and `f = [π]_f` into
`h ∘ φ = φ^σ ∘ f` gives `h ∘ φ = φ ∘ [u]_f ∘ [π]_f = φ ∘ [ω]_f`, i.e. `h = φ ∘ [ω]_f ∘ φ⁻¹`. -/
theorem conjSeries_comp_eq (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) :
    (conjSeries u f Bhat frob hB).comp (phiOf u f Bhat frob hB)
      = (phiOf u f Bhat frob hB).comp (smulSeries f Bhat (ω : 𝒪[K])) := by
  have hfA : PowerSeries.HasSubst f.toPowerSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_F
  have hus : PowerSeries.HasSubst (smulSeries f Bhat (u : 𝒪[K])) :=
    hasSubst_baseChange Bhat (SMul f f (u : 𝒪[K])).zero_constantCoeff
  have hfs : PowerSeries.HasSubst (baseChange Bhat f.toPowerSeries) :=
    hasSubst_baseChange Bhat constantCoeff_F
  -- over `A`: `[u]_f ∘ f = [u]_f ∘ [π]_f = [uπ]_f = [ω]_f`
  have h1 : (SMul f f (u : 𝒪[K])).toPowerSeries.subst f.toPowerSeries
      = (SMul f f (ω : 𝒪[K])).toPowerSeries := by
    rw [← SMul_pi (f := f),
      SMul_tower (f := f) (g := f) (h := f) (a := (u : 𝒪[K])) (b := (π : 𝒪[K])), hω]
  have key : PowerSeries.subst (baseChange Bhat f.toPowerSeries)
      (smulSeries f Bhat (u : 𝒪[K])) = smulSeries f Bhat (ω : 𝒪[K]) := by
    calc PowerSeries.subst (baseChange Bhat f.toPowerSeries) (smulSeries f Bhat (u : 𝒪[K]))
        = baseChange Bhat ((SMul f f (u : 𝒪[K])).toPowerSeries.subst f.toPowerSeries) :=
          (PowerSeries.map_subst hfA _).symm
      _ = smulSeries f Bhat (ω : 𝒪[K]) := by rw [h1]
  rw [conjSeries_comp_phiOf, frobSeries_phiOf]
  show PowerSeries.subst (baseChange Bhat f.toPowerSeries)
      (PowerSeries.subst (smulSeries f Bhat (u : 𝒪[K])) (phiOf u f Bhat frob hB)) = _
  rw [PowerSeries.subst_comp_subst_apply hus hfs, key]

include hω in
/-- **Lemma 2, step 3 (`h` is `σ`-invariant).** Applying `σ` to `h = φ ∘ [ω]_f ∘ φ⁻¹` and using
(16) twice turns it into `h^σ = φ ∘ [u]_f ∘ [ω]_f ∘ [u⁻¹]_f ∘ φ⁻¹ = h`, since `[ω]_f` commutes
with `[u]_f`. -/
theorem frobSeries_conjSeries (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) :
    frobSeries Bhat frob (conjSeries u f Bhat frob hB) = conjSeries u f Bhat frob hB := by
  have hφ0 : PowerSeries.constantCoeff (phiOf u f Bhat frob hB) = 0 :=
    constantCoeff_phiOf u f Bhat frob hB
  have hφs : PowerSeries.HasSubst (phiOf u f Bhat frob hB) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hφ0
  have hus : PowerSeries.HasSubst (smulSeries f Bhat (u : 𝒪[K])) :=
    hasSubst_baseChange Bhat (SMul f f (u : 𝒪[K])).zero_constantCoeff
  have hωs : PowerSeries.HasSubst (smulSeries f Bhat (ω : 𝒪[K])) :=
    hasSubst_baseChange Bhat (SMul f f (ω : 𝒪[K])).zero_constantCoeff
  -- `φ^σ` is again invertible for substitution
  have hφσ0 : PowerSeries.constantCoeff (frobSeries Bhat frob (phiOf u f Bhat frob hB)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hφ0, map_zero]
  have hφσ1 : IsUnit (PowerSeries.coeff 1 (frobSeries Bhat frob (phiOf u f Bhat frob hB))) := by
    rw [PowerSeries.coeff_map]
    exact (isUnit_coeff_one_phiOf u f Bhat frob hB).map frob.toAlgHom.toRingHom
  -- it suffices to check the identity after composing with `φ^σ` on the right
  refine PowerSeries.comp_right_cancel hφσ0 hφσ1 ?_
  simp only [PowerSeries.comp]
  calc PowerSeries.subst (frobSeries Bhat frob (phiOf u f Bhat frob hB))
        (frobSeries Bhat frob (conjSeries u f Bhat frob hB))
      = frobSeries Bhat frob
          (PowerSeries.subst (phiOf u f Bhat frob hB) (conjSeries u f Bhat frob hB)) :=
        (PowerSeries.map_subst hφs _).symm
    _ = frobSeries Bhat frob
          (PowerSeries.subst (smulSeries f Bhat (ω : 𝒪[K])) (phiOf u f Bhat frob hB)) := by
        rw [show PowerSeries.subst (phiOf u f Bhat frob hB) (conjSeries u f Bhat frob hB)
            = PowerSeries.subst (smulSeries f Bhat (ω : 𝒪[K])) (phiOf u f Bhat frob hB) from
          conjSeries_comp_eq u hω f Bhat frob hB]
    _ = PowerSeries.subst (frobSeries Bhat frob (smulSeries f Bhat (ω : 𝒪[K])))
          (frobSeries Bhat frob (phiOf u f Bhat frob hB)) := PowerSeries.map_subst hωs _
    _ = PowerSeries.subst (smulSeries f Bhat (ω : 𝒪[K]))
          (PowerSeries.subst (smulSeries f Bhat (u : 𝒪[K])) (phiOf u f Bhat frob hB)) := by
        rw [frobSeries_baseChange]
        rw [show frobSeries Bhat frob (phiOf u f Bhat frob hB)
            = PowerSeries.subst (smulSeries f Bhat (u : 𝒪[K])) (phiOf u f Bhat frob hB) from
          frobSeries_phiOf u f Bhat frob hB]
    _ = PowerSeries.subst (PowerSeries.subst (smulSeries f Bhat (ω : 𝒪[K]))
          (smulSeries f Bhat (u : 𝒪[K]))) (phiOf u f Bhat frob hB) :=
        PowerSeries.subst_comp_subst_apply hus hωs _
    _ = PowerSeries.subst (smulSeries f Bhat ((u : 𝒪[K]) * (ω : 𝒪[K])))
          (phiOf u f Bhat frob hB) := by rw [smulSeries_subst]
    _ = PowerSeries.subst (PowerSeries.subst (smulSeries f Bhat (u : 𝒪[K]))
          (smulSeries f Bhat (ω : 𝒪[K]))) (phiOf u f Bhat frob hB) := by
        rw [smulSeries_subst, mul_comm]
    _ = PowerSeries.subst (smulSeries f Bhat (u : 𝒪[K]))
          (PowerSeries.subst (smulSeries f Bhat (ω : 𝒪[K])) (phiOf u f Bhat frob hB)) :=
        (PowerSeries.subst_comp_subst_apply hωs hus _).symm
    _ = PowerSeries.subst (smulSeries f Bhat (u : 𝒪[K]))
          (PowerSeries.subst (phiOf u f Bhat frob hB) (conjSeries u f Bhat frob hB)) := by
        rw [show PowerSeries.subst (phiOf u f Bhat frob hB) (conjSeries u f Bhat frob hB)
            = PowerSeries.subst (smulSeries f Bhat (ω : 𝒪[K])) (phiOf u f Bhat frob hB) from
          conjSeries_comp_eq u hω f Bhat frob hB]
    _ = PowerSeries.subst (PowerSeries.subst (smulSeries f Bhat (u : 𝒪[K]))
          (phiOf u f Bhat frob hB)) (conjSeries u f Bhat frob hB) :=
        PowerSeries.subst_comp_subst_apply hφs hus _
    _ = PowerSeries.subst (frobSeries Bhat frob (phiOf u f Bhat frob hB))
          (conjSeries u f Bhat frob hB) := by
        rw [show frobSeries Bhat frob (phiOf u f Bhat frob hB)
            = PowerSeries.subst (smulSeries f Bhat (u : 𝒪[K])) (phiOf u f Bhat frob hB) from
          frobSeries_phiOf u f Bhat frob hB]

omit [IsUniformAddGroup K] in
/-- Each coefficient of a `σ`-invariant series lies in the fixed ring `A = 𝒪[K]`. -/
theorem coeff_mem_range_of_frobSeries_eq
    (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) (h : PowerSeries Bhat)
    (hh : frobSeries Bhat frob h = h) (n : ℕ) :
    PowerSeries.coeff n h ∈ (algebraMap 𝒪[K] Bhat).range := by
  refine hB.mem_range_of_frob_eq _ ?_
  simpa [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) hh

/-- **Lemma 2, step 3 (descent).** A `σ`-invariant series over `B̂` descends to `A`: this is that
series read coefficientwise in the fixed ring of `σ`. -/
def descend (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) (h : PowerSeries Bhat)
    (hh : frobSeries Bhat frob h = h) : PowerSeries 𝒪[K] :=
  PowerSeries.mk fun n =>
    (RingHom.mem_range.mp (coeff_mem_range_of_frobSeries_eq Bhat frob hB h hh n)).choose

omit [IsUniformAddGroup K] in
theorem baseChange_descend (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob)
    (h : PowerSeries Bhat) (hh : frobSeries Bhat frob h = h) :
    baseChange Bhat (descend Bhat frob hB h hh) = h := by
  refine PowerSeries.ext fun n => ?_
  rw [baseChange, PowerSeries.coeff_map, descend, PowerSeries.coeff_mk]
  exact (RingHom.mem_range.mp (coeff_mem_range_of_frobSeries_eq Bhat frob hB h hh n)).choose_spec

include hω in
/-- The descended conjugate, as a series over `A = 𝒪[K]`. -/
def hZero (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) : PowerSeries 𝒪[K] :=
  descend Bhat frob hB (conjSeries u f Bhat frob hB) (frobSeries_conjSeries u hω f Bhat frob hB)

include hω in
theorem baseChange_hZero (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) :
    baseChange Bhat (hZero u hω f Bhat frob hB) = conjSeries u f Bhat frob hB :=
  baseChange_descend Bhat frob hB _ _

include hω in
theorem hZero_comp_phiOf (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) :
    (baseChange Bhat (hZero u hω f Bhat frob hB)).comp (phiOf u f Bhat frob hB)
      = (phiOf u f Bhat frob hB).comp (smulSeries f Bhat (ω : 𝒪[K])) := by
  rw [baseChange_hZero]
  exact conjSeries_comp_eq u hω f Bhat frob hB

include hω in
/-- `h` has zero constant term (it is the descent of `conjSeries`, which has one). -/
theorem constantCoeff_hZero (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) :
    PowerSeries.constantCoeff (hZero u hω f Bhat frob hB) = 0 := by
  apply hB.algebraMap_injective
  rw [map_zero]
  calc algebraMap 𝒪[K] Bhat (PowerSeries.constantCoeff (hZero u hω f Bhat frob hB))
      = PowerSeries.constantCoeff (baseChange Bhat (hZero u hω f Bhat frob hB)) := by
        simp only [baseChange, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_map]
    _ = 0 := by
        rw [baseChange_hZero]
        exact constantCoeff_conjSeries u f Bhat frob hB

include hω in
/-- The linear coefficient of `h` is `ω`: comparing linear coefficients in
`h ∘ φ = φ ∘ [ω]_f` gives `h₁ φ₁ = φ₁ ω`, and `φ₁` is a unit. -/
theorem coeff_one_hZero (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) :
    PowerSeries.coeff 1 (hZero u hω f Bhat frob hB) = (ω : 𝒪[K]) := by
  apply hB.algebraMap_injective
  have hbc : algebraMap 𝒪[K] Bhat (PowerSeries.coeff 1 (hZero u hω f Bhat frob hB))
      = PowerSeries.coeff 1 (conjSeries u f Bhat frob hB) := by
    conv_rhs => rw [← baseChange_hZero u hω f Bhat frob hB]
    rw [baseChange, PowerSeries.coeff_map]
  rw [hbc]
  have hφ0 : PowerSeries.constantCoeff (phiOf u f Bhat frob hB) = 0 :=
    constantCoeff_phiOf u f Bhat frob hB
  have hφs : PowerSeries.HasSubst (phiOf u f Bhat frob hB) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hφ0
  have hω0 : PowerSeries.constantCoeff (smulSeries f Bhat (ω : 𝒪[K])) = 0 :=
    constantCoeff_smulSeries f Bhat (ω : 𝒪[K])
  have hωs : PowerSeries.HasSubst (smulSeries f Bhat (ω : 𝒪[K])) :=
    hasSubst_baseChange Bhat (SMul f f (ω : 𝒪[K])).zero_constantCoeff
  have key := congrArg (PowerSeries.coeff 1) (conjSeries_comp_eq u hω f Bhat frob hB)
  simp only [PowerSeries.comp] at key
  rw [PowerSeries.coeff_one_subst hφ0 hφs, PowerSeries.coeff_one_subst hω0 hωs,
    coeff_one_smulSeries] at key
  refine (isUnit_coeff_one_phiOf u f Bhat frob hB).mul_left_cancel ?_
  rw [← key, mul_comm]

include hω in
/-- **Lemma 2, step 3 (`h ≡ ωX mod deg 2`).** Read off from `h = φ ∘ [ω]_f ∘ φ⁻¹`. -/
theorem trunc_two_hZero (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) :
    PowerSeries.trunc 2 (hZero u hω f Bhat frob hB)
      = Polynomial.C (ω : 𝒪[K]) * Polynomial.X := by
  ext m
  rw [PowerSeries.coeff_trunc, Polynomial.coeff_C_mul, Polynomial.coeff_X]
  match m with
  | 0 =>
    rw [if_pos (by omega), if_neg (by omega), mul_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_hZero]
  | 1 => rw [if_pos (by omega), if_pos rfl, mul_one, coeff_one_hZero]
  | (k + 2) => rw [if_neg (by omega), if_neg (by omega), mul_zero]

/-- **Descent of congruences.** A congruence modulo `𝓂 B̂` between base-changed series descends
to a congruence modulo `𝓂[K]` over `A`. This is where `mem_maximalIdeal_of_algebraMap_mem`
(unramifiedness) is used. -/
theorem smodEq_of_baseChange (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob)
    {p v : PowerSeries 𝒪[K]}
    (h : baseChange Bhat p - baseChange Bhat v
      ∈ ((𝓂[K]).map (algebraMap 𝒪[K] Bhat)).map PowerSeries.C) :
    p ≡ v [SMOD (𝓂[K]).map PowerSeries.C] := by
  obtain ⟨ϖ⟩ : Nonempty ((valuation K).Uniformizer) := inferInstance
  have hmA : (𝓂[K] : Ideal 𝒪[K]) = Ideal.span {(ϖ : 𝒪[K])} := maximalIdeal_eq_span ϖ
  have hmB : (𝓂[K]).map (algebraMap 𝒪[K] Bhat)
      = Ideal.span {algebraMap 𝒪[K] Bhat (ϖ : 𝒪[K])} := by
    rw [hmA, Ideal.map_span, Set.image_singleton]
  rw [hmB] at h
  have hdvd : PowerSeries.C (algebraMap 𝒪[K] Bhat (ϖ : 𝒪[K]))
      ∣ baseChange Bhat p - baseChange Bhat v := by
    rwa [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at h
  rw [hmA, PowerSeries.smodEq_map_C_span_iff, PowerSeries.C_dvd_iff_forall_coeff_dvd]
  intro n
  have hsub : baseChange Bhat p - baseChange Bhat v = baseChange Bhat (p - v) := by
    rw [baseChange, baseChange, baseChange, map_sub]
  have hcn : algebraMap 𝒪[K] Bhat (PowerSeries.coeff n (p - v))
      ∈ (𝓂[K]).map (algebraMap 𝒪[K] Bhat) := by
    rw [hmB, Ideal.mem_span_singleton]
    have hd := PowerSeries.C_dvd_iff_forall_coeff_dvd.mp hdvd n
    rwa [hsub, baseChange, PowerSeries.coeff_map] at hd
  rw [← Ideal.mem_span_singleton, ← hmA]
  exact hB.mem_maximalIdeal_of_algebraMap_mem _ hcn

/-- Membership in `𝓂 B̂ · B̂⟦X⟧` is divisibility by `C (ι ϖ)` for a uniformizer `ϖ`. -/
theorem mem_map_C_iff_dvd (ϖ : (valuation K).Uniformizer) (z : PowerSeries Bhat) :
    z ∈ ((𝓂[K]).map (algebraMap 𝒪[K] Bhat)).map PowerSeries.C
      ↔ PowerSeries.C (algebraMap 𝒪[K] Bhat (ϖ : 𝒪[K])) ∣ z := by
  rw [maximalIdeal_eq_span ϖ, Ideal.map_span, Set.image_singleton, Ideal.map_span,
    Set.image_singleton, Ideal.mem_span_singleton]

/-- The base change of `f ≡ X^q (mod π)`: the first step of `conjSeries_mod_pi`. -/
theorem baseChange_sub_X_pow_mem :
    baseChange Bhat f.toPowerSeries - (PowerSeries.X : PowerSeries Bhat) ^ q
      ∈ ((𝓂[K]).map (algebraMap 𝒪[K] Bhat)).map PowerSeries.C := by
  obtain ⟨ϖ⟩ : Nonempty ((valuation K).Uniformizer) := inferInstance
  rw [mem_map_C_iff_dvd Bhat ϖ]
  have hA : PowerSeries.C (ϖ : 𝒪[K]) ∣ f.toPowerSeries - PowerSeries.X ^ q := by
    have hm := SModEq.sub_mem.mp f.mod_pi
    rwa [maximalIdeal_eq_span ϖ, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton] at hm
  obtain ⟨w, hw⟩ := hA
  refine ⟨PowerSeries.map (algebraMap 𝒪[K] Bhat) w, ?_⟩
  have hmap := congrArg (PowerSeries.map (algebraMap 𝒪[K] Bhat)) hw
  rwa [map_sub, map_pow, PowerSeries.map_X, map_mul, PowerSeries.map_C] at hmap

/-- Membership in `𝓂 B̂ · B̂⟦X⟧` is vanishing after reduction mod `𝓂 B̂`. -/
theorem mem_map_C_iff_map_quotient_eq_zero (z : PowerSeries Bhat) :
    z ∈ ((𝓂[K]).map (algebraMap 𝒪[K] Bhat)).map PowerSeries.C
      ↔ PowerSeries.map (Ideal.Quotient.mk ((𝓂[K]).map (algebraMap 𝒪[K] Bhat))) z = 0 := by
  obtain ⟨ϖ⟩ : Nonempty ((valuation K).Uniformizer) := inferInstance
  rw [mem_map_C_iff_dvd Bhat ϖ, PowerSeries.C_dvd_iff_forall_coeff_dvd]
  have hstep : ∀ n, algebraMap 𝒪[K] Bhat (ϖ : 𝒪[K]) ∣ PowerSeries.coeff n z ↔
      Ideal.Quotient.mk ((𝓂[K]).map (algebraMap 𝒪[K] Bhat)) (PowerSeries.coeff n z) = 0 := by
    intro n
    rw [Ideal.Quotient.eq_zero_iff_mem, maximalIdeal_eq_span ϖ, Ideal.map_span,
      Set.image_singleton, Ideal.mem_span_singleton]
  constructor
  · intro hz
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_map]
    simpa using (hstep n).mp (hz n)
  · intro hz n
    refine (hstep n).mpr ?_
    have hc := congrArg (PowerSeries.coeff n) hz
    rw [PowerSeries.coeff_map] at hc
    simpa using hc

include hω in
/-- **The `B̂`-side congruence** `h ≡ X^q (mod 𝓂 B̂)`. Everything is pushed into the quotient
`B̂ ⧸ 𝓂 B̂`, where the congruences become equalities:

* `h ∘ φ = φ^σ ∘ f` together with `f ≡ X^q` gives `h' ∘ φ' = X^q ∘ φ'`;
* `hB.frobSeries_pow_mem` gives `φ'^q = X^q ∘ φ'` on the nose;
* `φ'` still has zero constant term and unit linear coefficient, so it cancels on the right
  (`PowerSeries.comp_right_cancel`). -/
theorem conjSeries_mod_pi (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) :
    conjSeries u f Bhat frob hB - PowerSeries.X ^ q
      ∈ ((𝓂[K]).map (algebraMap 𝒪[K] Bhat)).map PowerSeries.C := by
  have hφ0 : PowerSeries.constantCoeff (phiOf u f Bhat frob hB) = 0 :=
    constantCoeff_phiOf u f Bhat frob hB
  have hφ1 : IsUnit (PowerSeries.coeff 1 (phiOf u f Bhat frob hB)) :=
    isUnit_coeff_one_phiOf u f Bhat frob hB
  have hφs : PowerSeries.HasSubst (phiOf u f Bhat frob hB) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hφ0
  have hfs : PowerSeries.HasSubst (baseChange Bhat f.toPowerSeries) :=
    hasSubst_baseChange Bhat constantCoeff_F
  have hXq : PowerSeries.HasSubst ((PowerSeries.X : PowerSeries Bhat) ^ q) :=
    PowerSeries.HasSubst.X_pow qK_neZero
  set Q := Ideal.Quotient.mk ((𝓂[K]).map (algebraMap 𝒪[K] Bhat)) with hQ
  set φ' := PowerSeries.map Q (phiOf u f Bhat frob hB) with hφ'
  have hφ'0 : PowerSeries.constantCoeff φ' = 0 := by
    rw [hφ', ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hφ0, map_zero]
  have hφ'1 : IsUnit (PowerSeries.coeff 1 φ') := by
    rw [hφ', PowerSeries.coeff_map]
    exact hφ1.map Q
  have hφ's : PowerSeries.HasSubst φ' := PowerSeries.HasSubst.of_constantCoeff_zero' hφ'0
  -- `f ≡ X^q (mod π)` becomes an equality downstairs
  have h2 : PowerSeries.map Q (baseChange Bhat f.toPowerSeries)
      = (PowerSeries.X : PowerSeries (Bhat ⧸ (𝓂[K]).map (algebraMap 𝒪[K] Bhat))) ^ q := by
    have hz := (mem_map_C_iff_map_quotient_eq_zero Bhat _).mp (baseChange_sub_X_pow_mem f Bhat)
    rw [map_sub, sub_eq_zero, map_pow, PowerSeries.map_X] at hz
    exact hz
  -- the series-level Frobenius lift becomes an equality downstairs
  have h5 : φ' ^ q
      = PowerSeries.subst ((PowerSeries.X : PowerSeries
          (Bhat ⧸ (𝓂[K]).map (algebraMap 𝒪[K] Bhat))) ^ q)
        (PowerSeries.map Q (frobSeries Bhat frob (phiOf u f Bhat frob hB))) := by
    have hz := (mem_map_C_iff_map_quotient_eq_zero Bhat _).mp
      (hB.frobSeries_pow_mem (phiOf u f Bhat frob hB))
    rw [map_sub, sub_eq_zero] at hz
    calc φ' ^ q = PowerSeries.map Q ((phiOf u f Bhat frob hB) ^ q) := by rw [hφ', map_pow]
      _ = PowerSeries.map Q (PowerSeries.subst ((PowerSeries.X : PowerSeries Bhat) ^ q)
            (PowerSeries.map frob.toAlgHom.toRingHom (phiOf u f Bhat frob hB))) := hz
      _ = PowerSeries.subst (PowerSeries.map Q ((PowerSeries.X : PowerSeries Bhat) ^ q))
            (PowerSeries.map Q (frobSeries Bhat frob (phiOf u f Bhat frob hB))) :=
          PowerSeries.map_subst hXq _
      _ = _ := by rw [map_pow, PowerSeries.map_X]
  have h6 : PowerSeries.subst φ'
      ((PowerSeries.X : PowerSeries (Bhat ⧸ (𝓂[K]).map (algebraMap 𝒪[K] Bhat))) ^ q)
      = φ' ^ q := by
    rw [PowerSeries.subst_pow hφ's, PowerSeries.subst_X hφ's]
  rw [mem_map_C_iff_map_quotient_eq_zero, map_sub, sub_eq_zero, map_pow, PowerSeries.map_X]
  refine PowerSeries.comp_right_cancel hφ'0 hφ'1 ?_
  show PowerSeries.subst φ' (PowerSeries.map Q (conjSeries u f Bhat frob hB))
    = PowerSeries.subst φ' ((PowerSeries.X : PowerSeries _) ^ q)
  calc PowerSeries.subst φ' (PowerSeries.map Q (conjSeries u f Bhat frob hB))
      = PowerSeries.map Q (PowerSeries.subst (phiOf u f Bhat frob hB)
          (conjSeries u f Bhat frob hB)) := (PowerSeries.map_subst hφs _).symm
    _ = PowerSeries.map Q (PowerSeries.subst (baseChange Bhat f.toPowerSeries)
          (frobSeries Bhat frob (phiOf u f Bhat frob hB))) :=
        congrArg _ (conjSeries_comp_phiOf u f Bhat frob hB)
    _ = PowerSeries.subst (PowerSeries.map Q (baseChange Bhat f.toPowerSeries))
          (PowerSeries.map Q (frobSeries Bhat frob (phiOf u f Bhat frob hB))) :=
        PowerSeries.map_subst hfs _
    _ = PowerSeries.subst ((PowerSeries.X : PowerSeries _) ^ q)
          (PowerSeries.map Q (frobSeries Bhat frob (phiOf u f Bhat frob hB))) := by rw [h2]
    _ = φ' ^ q := h5.symm
    _ = PowerSeries.subst φ' ((PowerSeries.X : PowerSeries _) ^ q) := h6.symm

include hω in
/-- **Lemma 2, step 3 (`h ≡ X^q mod π`).** Because `f ≡ X^q (mod π)` and `σ` lifts the `q`-power
Frobenius, `φ^σ(f(φ⁻¹(X))) ≡ φ^σ((φ^σ)⁻¹(X^q)) = X^q`; this is `conjSeries_mod_pi`, descended to
`A` by `smodEq_of_baseChange`. -/
theorem mod_pi_hZero (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) :
    hZero u hω f Bhat frob hB ≡ PowerSeries.X ^ q [SMOD (𝓂[K]).map PowerSeries.C] := by
  refine smodEq_of_baseChange Bhat frob hB ?_
  rw [baseChange_hZero,
    show baseChange Bhat (PowerSeries.X ^ q : PowerSeries 𝒪[K])
      = (PowerSeries.X : PowerSeries Bhat) ^ q by
      rw [baseChange, map_pow, PowerSeries.map_X]]
  exact conjSeries_mod_pi u hω f Bhat frob hB

include hω in
/-- **Lemma 2, step 3 (`h ∈ 𝓕_ω`).** The descended conjugate, packaged as a Lubin–Tate series for
the prime `ω`. -/
def hSeries (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) : 𝓕 ω where
  toPowerSeries := hZero u hω f Bhat frob hB
  trunc_two := trunc_two_hZero u hω f Bhat frob hB
  mod_pi := mod_pi_hZero u hω f Bhat frob hB

include hω in
@[simp] theorem hSeries_toPowerSeries (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) :
    (hSeries u hω f Bhat frob hB).toPowerSeries = hZero u hω f Bhat frob hB := rfl

/-! #### Step 4: correcting `φ` to `θ = [1]_{g,h} ∘ φ` -/

include hω in
/-- **Lemma 2, step 4.** The series `θ = [1]_{g,h} ∘ φ` of Lemma 2. -/
def theta (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) : PowerSeries Bhat :=
  (baseChange Bhat (SMul g (hSeries u hω f Bhat frob hB) 1).toPowerSeries).comp
    (phiOf u f Bhat frob hB)

include hω in
/-- `θ` has zero constant term. -/
theorem constantCoeff_theta (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) :
    PowerSeries.constantCoeff (theta u hω f g Bhat frob hB) = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_phiOf u f Bhat frob hB) _
    (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, baseChange, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply,
        (SMul g (hSeries u hω f Bhat frob hB) 1).zero_constantCoeff, map_zero])

include hω in
/-- `[1]_{g,h}(X) ≡ X (mod deg 2)`, so `θ` has the same (unit) linear coefficient as `φ`. -/
theorem isUnit_coeff_one_theta (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) :
    IsUnit (PowerSeries.coeff 1 (theta u hω f g Bhat frob hB)) := by
  have hφ0 : PowerSeries.constantCoeff (phiOf u f Bhat frob hB) = 0 :=
    constantCoeff_phiOf u f Bhat frob hB
  rw [theta, PowerSeries.coeff_one_subst hφ0
      (PowerSeries.HasSubst.of_constantCoeff_zero' hφ0), baseChange, PowerSeries.coeff_map,
    coeff_one_SMul, map_one, one_mul]
  exact isUnit_coeff_one_phiOf u f Bhat frob hB

include hω in
/-- **(16) for `θ`.** `[1]_{g,h}` has coefficients in `A`, hence is fixed by `σ`; so twisting
`θ = [1]_{g,h} ∘ φ` by `σ` only twists `φ`, and (16) for `φ` gives (16) for `θ`. -/
theorem frobSeries_theta (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) :
    frobSeries Bhat frob (theta u hω f g Bhat frob hB)
      = (theta u hω f g Bhat frob hB).comp (smulSeries f Bhat (u : 𝒪[K])) := by
  have hφs : PowerSeries.HasSubst (phiOf u f Bhat frob hB) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_phiOf u f Bhat frob hB)
  have hus : PowerSeries.HasSubst (smulSeries f Bhat (u : 𝒪[K])) :=
    hasSubst_baseChange Bhat (SMul f f (u : 𝒪[K])).zero_constantCoeff
  have hP : PowerSeries.map frob.toAlgHom.toRingHom
        (baseChange Bhat (SMul g (hSeries u hω f Bhat frob hB) 1).toPowerSeries)
      = baseChange Bhat (SMul g (hSeries u hω f Bhat frob hB) 1).toPowerSeries := by
    ext n
    simp [PowerSeries.coeff_map]
  calc frobSeries Bhat frob (theta u hω f g Bhat frob hB)
      = PowerSeries.subst (frobSeries Bhat frob (phiOf u f Bhat frob hB))
          (PowerSeries.map frob.toAlgHom.toRingHom
            (baseChange Bhat
              (SMul g (hSeries u hω f Bhat frob hB) 1).toPowerSeries)) :=
        PowerSeries.map_subst hφs _
    _ = PowerSeries.subst (PowerSeries.subst (smulSeries f Bhat (u : 𝒪[K]))
            (phiOf u f Bhat frob hB))
          (baseChange Bhat (SMul g (hSeries u hω f Bhat frob hB) 1).toPowerSeries) := by
        rw [hP, frobSeries_phiOf]
    _ = _ := (PowerSeries.subst_comp_subst_apply hφs hus _).symm

include hω in
/-- **`θ` conjugates `[ω]_f` into `g`.** `[1]_{g,h}` is an isomorphism `F_h → F_g`, so
`g ∘ [1]_{g,h} = [1]_{g,h} ∘ h`; combined with `h ∘ φ = φ ∘ [ω]_f` this gives
`g ∘ θ = θ ∘ [ω]_f`, i.e. `g = θ ∘ [ω]_f ∘ θ⁻¹`. -/
theorem g_comp_theta (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) :
    (baseChange Bhat g.toPowerSeries).comp (theta u hω f g Bhat frob hB)
      = (theta u hω f g Bhat frob hB).comp (smulSeries f Bhat (ω : 𝒪[K])) := by
  set h := hSeries u hω f Bhat frob hB with hhdef
  have hφs : PowerSeries.HasSubst (phiOf u f Bhat frob hB) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_phiOf u f Bhat frob hB)
  have hPs : PowerSeries.HasSubst (baseChange Bhat (SMul g h 1).toPowerSeries) :=
    hasSubst_baseChange Bhat (SMul g h 1).zero_constantCoeff
  have hHs : PowerSeries.HasSubst (baseChange Bhat h.toPowerSeries) :=
    hasSubst_baseChange Bhat constantCoeff_F
  have hωs : PowerSeries.HasSubst (smulSeries f Bhat (ω : 𝒪[K])) :=
    hasSubst_baseChange Bhat (SMul f f (ω : 𝒪[K])).zero_constantCoeff
  have hgh : g.toPowerSeries.subst (SMul g h 1).toPowerSeries
      = (SMul g h 1).toPowerSeries.subst h.toPowerSeries := by
    have := SMul_subst_aux (f := g) (g := h) (a := 1)
      (p := (PowerSeries.X : PowerSeries 𝒪[K]))
      (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp))
    simpa [PowerSeries.X_subst, SMul_apply] using this
  have hghB : (baseChange Bhat g.toPowerSeries).comp (baseChange Bhat (SMul g h 1).toPowerSeries)
      = (baseChange Bhat (SMul g h 1).toPowerSeries).comp (baseChange Bhat h.toPowerSeries) := by
    have h1s : PowerSeries.HasSubst (SMul g h 1).toPowerSeries :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (SMul g h 1).zero_constantCoeff
    have hhs : PowerSeries.HasSubst h.toPowerSeries :=
      PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_F
    calc (baseChange Bhat g.toPowerSeries).comp (baseChange Bhat (SMul g h 1).toPowerSeries)
        = baseChange Bhat (g.toPowerSeries.subst (SMul g h 1).toPowerSeries) :=
          (PowerSeries.map_subst h1s _).symm
      _ = baseChange Bhat ((SMul g h 1).toPowerSeries.subst h.toPowerSeries) := by rw [hgh]
      _ = _ := PowerSeries.map_subst hhs _
  have hcomp : (baseChange Bhat h.toPowerSeries).comp (phiOf u f Bhat frob hB)
      = (phiOf u f Bhat frob hB).comp (smulSeries f Bhat (ω : 𝒪[K])) := by
    rw [hhdef, hSeries_toPowerSeries]
    exact hZero_comp_phiOf u hω f Bhat frob hB
  calc (baseChange Bhat g.toPowerSeries).comp (theta u hω f g Bhat frob hB)
      = ((baseChange Bhat g.toPowerSeries).comp
          (baseChange Bhat (SMul g h 1).toPowerSeries)).comp (phiOf u f Bhat frob hB) :=
        (PowerSeries.subst_comp_subst_apply hPs hφs _).symm
    _ = ((baseChange Bhat (SMul g h 1).toPowerSeries).comp
          (baseChange Bhat h.toPowerSeries)).comp (phiOf u f Bhat frob hB) := by rw [hghB]
    _ = (baseChange Bhat (SMul g h 1).toPowerSeries).comp
          ((baseChange Bhat h.toPowerSeries).comp (phiOf u f Bhat frob hB)) :=
        PowerSeries.subst_comp_subst_apply hHs hφs _
    _ = (baseChange Bhat (SMul g h 1).toPowerSeries).comp
          ((phiOf u f Bhat frob hB).comp (smulSeries f Bhat (ω : 𝒪[K]))) := by rw [hcomp]
    _ = _ := (PowerSeries.subst_comp_subst_apply hφs hωs _).symm

/-! #### Step 5: (17) and (18) from uniqueness in the constructive lemma -/

/-! Both (17) and (18) come from the *uniqueness* half of the constructive lemma, applied over
`B̂` rather than over `A`. That generalisation is the one piece of infrastructure still missing:
`constructive_lemma_unique` is stated for `𝓕 π` over `𝒪[K]`, and its proof cancels
`C (π - π^(n+1))`, so the base ring has to be a domain. -/

/-- **Uniqueness in the constructive lemma, base changed to `B̂`.** A series over `B̂` with linear
part `a X` intertwining the base changes of `f₁` and `f₂` is the base change of `[a]_{f₁,f₂}`.

This is `FormalGroup.LubinTate.constructive_lemma_unique` with the coefficient ring `𝒪[K]`
replaced by an `𝒪[K]`-algebra. `IsDomain Bhat` is needed because the original proof cancels
`C (π - π^(n+1))`, using `MvPowerSeries.NoZeroDivisors`; the completion of the ring of integers of
the maximal unramified extension is a domain, so this costs nothing in the intended model.

Proving it means generalising `ConstructiveLem.lean` from `𝒪[K]` to an arbitrary
`𝒪[K]`-algebra which is a domain — a refactor of that file rather than a new argument.

Note the hypotheses: `IsDomain Bhat` alone is **not** enough. The proof ends by cancelling
`ρ - ρⁿ = ρ(1 - ρⁿ⁻¹)` against the leading coefficient of `G₁ - G₂`, which needs `ι ρ ≠ 0` and
`(ι ρ)ⁿ⁻¹ ≠ 1` in `B̂`; both follow from injectivity of `ι = algebraMap 𝒪[K] B̂` (in `𝒪[K]` the
uniformizer `ρ` is a nonzero non-unit), and can fail without it. At the call sites this is
`hB.algebraMap_injective`.

The analytic input is already available: with `D = G₁ - G₂` of order `n ≥ 2`,
`PowerSeries.coeff_subst_of_order_ge` gives `coeff n (D ∘ F₂) = coeff n D * (ι ρ)ⁿ`, and the
matching `coeff n (F₁ ∘ G₁ - F₁ ∘ G₂) = ι ρ * coeff n D` is the remaining step — it needs
`coeff n (G₁ᵏ) = coeff n (G₂ᵏ)` for `k ≥ 2`, which holds because each factor in the degree-`n`
part of `Gᵏ` sits in degree `≤ n - k + 1 < n`, where `G₁` and `G₂` agree. -/
theorem constructive_lemma_unique_baseChange [IsDomain Bhat]
    (hinj : Function.Injective (algebraMap 𝒪[K] Bhat))
    {ρ : (valuation K).Uniformizer} (f₁ f₂ : 𝓕 ρ) (a : 𝒪[K]) (G : PowerSeries Bhat)
    (h_trunc : PowerSeries.trunc 2 G
      = Polynomial.C (algebraMap 𝒪[K] Bhat a) * Polynomial.X)
    (h_subst : (baseChange Bhat f₁.toPowerSeries).comp G
      = G.comp (baseChange Bhat f₂.toPowerSeries)) :
    G = baseChange Bhat (SMul f₁ f₂ a).toPowerSeries := by
  -- coefficients of a base change
  have hbc0 : ∀ p : PowerSeries 𝒪[K], PowerSeries.constantCoeff p = 0 →
      PowerSeries.constantCoeff (baseChange Bhat p) = 0 := fun p hp => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, baseChange, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hp, map_zero]
  have hbc1 : ∀ p : PowerSeries 𝒪[K], PowerSeries.coeff 1 (baseChange Bhat p)
      = algebraMap 𝒪[K] Bhat (PowerSeries.coeff 1 p) := fun p => by
    rw [baseChange, PowerSeries.coeff_map]
  -- the linear coefficient `ι ρ` of `f₁` and `f₂` is nonzero and has no power equal to `1`
  have hr0 : algebraMap 𝒪[K] Bhat ρ.val ≠ 0 := fun h =>
    ρ.ne_zero (by rw [show (ρ.val : 𝒪[K]) = 0 from hinj (by rw [h, map_zero])]; rfl)
  have hrne : ∀ m, 1 ≤ m → algebraMap 𝒪[K] Bhat ρ.val ^ m ≠ 1 := by
    intro m hm hc
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hpow : (ρ.val : 𝒪[K]) ^ (k + 1) = 1 := hinj (by rw [map_pow, map_one]; exact hc)
    exact ρ.valuation_gt_one.not_isUnit
      (isUnit_of_dvd_one ⟨(ρ.val : 𝒪[K]) ^ k, by rw [← hpow, pow_succ']⟩)
  -- `G` has zero constant term and linear coefficient `ι a`
  have hG0 : PowerSeries.constantCoeff G = 0 :=
    calc PowerSeries.constantCoeff G = (PowerSeries.trunc 2 G).constantCoeff := by
          simp [Polynomial.constantCoeff_apply, PowerSeries.coeff_trunc]
      _ = 0 := by simp [h_trunc]
  have hG1 : PowerSeries.coeff 1 G = algebraMap 𝒪[K] Bhat a := by
    have := congrArg (fun p : Polynomial Bhat => p.coeff 1) h_trunc
    simpa [PowerSeries.coeff_trunc] using this
  -- the intertwining relation for `[a]_{f₁,f₂}`, base changed to `B̂`
  have hgh : f₁.toPowerSeries.subst (SMul f₁ f₂ a).toPowerSeries
      = (SMul f₁ f₂ a).toPowerSeries.subst f₂.toPowerSeries := by
    have := SMul_subst_aux (f := f₁) (g := f₂) (a := a)
      (p := (PowerSeries.X : PowerSeries 𝒪[K]))
      (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp))
    simpa [PowerSeries.X_subst, SMul_apply] using this
  have e₂ : (baseChange Bhat f₁.toPowerSeries).comp (baseChange Bhat (SMul f₁ f₂ a).toPowerSeries)
      = (baseChange Bhat (SMul f₁ f₂ a).toPowerSeries).comp (baseChange Bhat f₂.toPowerSeries) := by
    have has : PowerSeries.HasSubst (SMul f₁ f₂ a).toPowerSeries :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (SMul f₁ f₂ a).zero_constantCoeff
    have hfs : PowerSeries.HasSubst f₂.toPowerSeries :=
      PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_F
    calc (baseChange Bhat f₁.toPowerSeries).comp (baseChange Bhat (SMul f₁ f₂ a).toPowerSeries)
        = baseChange Bhat (f₁.toPowerSeries.subst (SMul f₁ f₂ a).toPowerSeries) :=
          (PowerSeries.map_subst has _).symm
      _ = baseChange Bhat ((SMul f₁ f₂ a).toPowerSeries.subst f₂.toPowerSeries) := by rw [hgh]
      _ = _ := PowerSeries.map_subst hfs _
  exact PowerSeries.eq_of_comp_eq_comp hr0 hrne
    (hbc0 _ constantCoeff_F) (by rw [hbc1, coeff_one_F])
    (hbc0 _ constantCoeff_F) (by rw [hbc1, coeff_one_F])
    hG0 (hbc0 _ (SMul f₁ f₂ a).zero_constantCoeff)
    (by rw [hG1, hbc1, coeff_one_SMul]) h_subst e₂

/-- The conjugate `A_a = θ ∘ [a]_f ∘ θ⁻¹` of the paper's proof of (18). -/
def thetaConj (θ : PowerSeries Bhat) (hθ1 : IsUnit (PowerSeries.coeff 1 θ)) (a : 𝒪[K]) :
    PowerSeries Bhat :=
  (θ.comp (smulSeries f Bhat a)).comp (θ.substInvOfIsUnit hθ1)

/-- The characteristic property of `A_a`: `A_a ∘ θ = θ ∘ [a]_f`. -/
theorem thetaConj_comp (θ : PowerSeries Bhat) (hθ0 : PowerSeries.constantCoeff θ = 0)
    (hθ1 : IsUnit (PowerSeries.coeff 1 θ)) (a : 𝒪[K]) :
    (thetaConj f Bhat θ hθ1 a).comp θ = θ.comp (smulSeries f Bhat a) := by
  have hθs : PowerSeries.HasSubst θ := PowerSeries.HasSubst.of_constantCoeff_zero' hθ0
  have hinv : PowerSeries.HasSubst (θ.substInvOfIsUnit hθ1) :=
    PowerSeries.HasSubst.substInvOfIsUnit _ _
  show PowerSeries.subst θ (PowerSeries.subst (θ.substInvOfIsUnit hθ1) _) = _
  rw [PowerSeries.subst_comp_subst_apply hinv hθs,
    PowerSeries.subst_substInvOfIsUnit_left _ hθ0 _, PowerSeries.X_subst]

theorem constantCoeff_thetaConj (θ : PowerSeries Bhat) (hθ0 : PowerSeries.constantCoeff θ = 0)
    (hθ1 : IsUnit (PowerSeries.coeff 1 θ)) (a : 𝒪[K]) :
    PowerSeries.constantCoeff (thetaConj f Bhat θ hθ1 a) = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero (PowerSeries.constantCoeff_substInvOfIsUnit _ _) _
    (PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_smulSeries f Bhat a) _ hθ0)

/-- `A_a` has linear part `a X`: its linear coefficient is `θ₁ · a · θ₁⁻¹ = a`. -/
theorem trunc_two_thetaConj (θ : PowerSeries Bhat) (hθ0 : PowerSeries.constantCoeff θ = 0)
    (hθ1 : IsUnit (PowerSeries.coeff 1 θ)) (a : 𝒪[K]) :
    PowerSeries.trunc 2 (thetaConj f Bhat θ hθ1 a)
      = Polynomial.C (algebraMap 𝒪[K] Bhat a) * Polynomial.X := by
  have ha0 : PowerSeries.constantCoeff (smulSeries f Bhat a) = 0 :=
    constantCoeff_smulSeries f Bhat a
  have has : PowerSeries.HasSubst (smulSeries f Bhat a) :=
    hasSubst_baseChange Bhat (SMul f f a).zero_constantCoeff
  have hinv0 : PowerSeries.constantCoeff (θ.substInvOfIsUnit hθ1) = 0 :=
    PowerSeries.constantCoeff_substInvOfIsUnit _ _
  have hinvs : PowerSeries.HasSubst (θ.substInvOfIsUnit hθ1) :=
    PowerSeries.HasSubst.substInvOfIsUnit _ _
  -- constant term
  have h0 : PowerSeries.constantCoeff (thetaConj f Bhat θ hθ1 a) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero hinv0 _
      (PowerSeries.constantCoeff_subst_eq_zero ha0 _ hθ0)
  -- linear term: `θ₁ · a · θ₁⁻¹ = a`
  have h1 : PowerSeries.coeff 1 (thetaConj f Bhat θ hθ1 a) = algebraMap 𝒪[K] Bhat a := by
    have hu : PowerSeries.coeff 1 θ * ((hθ1.unit⁻¹ : Bhatˣ) : Bhat) = 1 := by
      have hmi := hθ1.unit.mul_inv
      rwa [hθ1.unit_spec] at hmi
    simp only [thetaConj, PowerSeries.comp]
    rw [PowerSeries.coeff_one_subst hinv0 hinvs, PowerSeries.coeff_one_subst ha0 has,
      coeff_one_smulSeries, PowerSeries.coeff_one_substInvOfIsUnit]
    calc PowerSeries.coeff 1 θ * algebraMap 𝒪[K] Bhat a * ((hθ1.unit⁻¹ : Bhatˣ) : Bhat)
        = PowerSeries.coeff 1 θ * ((hθ1.unit⁻¹ : Bhatˣ) : Bhat) * algebraMap 𝒪[K] Bhat a := by
          ring
      _ = algebraMap 𝒪[K] Bhat a := by rw [hu, one_mul]
  ext m
  rw [PowerSeries.coeff_trunc, Polynomial.coeff_C_mul, Polynomial.coeff_X]
  match m with
  | 0 =>
    rw [if_pos (by omega), if_neg (by omega), mul_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  | 1 => rw [if_pos (by omega), if_pos rfl, mul_one, h1]
  | (k + 2) => rw [if_neg (by omega), if_neg (by omega), mul_zero]

/-- `A_a` commutes with `g`: `g = θ ∘ [ω]_f ∘ θ⁻¹` and `[a]_f` commutes with `[ω]_f`. -/
theorem thetaConj_comm (θ : PowerSeries Bhat) (hθ0 : PowerSeries.constantCoeff θ = 0)
    (hθ1 : IsUnit (PowerSeries.coeff 1 θ))
    (hθω : (baseChange Bhat g.toPowerSeries).comp θ
        = θ.comp (smulSeries f Bhat (ω : 𝒪[K]))) (a : 𝒪[K]) :
    (baseChange Bhat g.toPowerSeries).comp (thetaConj f Bhat θ hθ1 a)
      = (thetaConj f Bhat θ hθ1 a).comp (baseChange Bhat g.toPowerSeries) := by
  have hθs : PowerSeries.HasSubst θ := PowerSeries.HasSubst.of_constantCoeff_zero' hθ0
  have hAs : PowerSeries.HasSubst (thetaConj f Bhat θ hθ1 a) :=
    PowerSeries.HasSubst.of_constantCoeff_zero'
      (constantCoeff_thetaConj f Bhat θ hθ0 hθ1 a)
  have hgs : PowerSeries.HasSubst (baseChange Bhat g.toPowerSeries) :=
    hasSubst_baseChange Bhat constantCoeff_F
  have has : PowerSeries.HasSubst (smulSeries f Bhat a) :=
    hasSubst_baseChange Bhat (SMul f f a).zero_constantCoeff
  have hωs : PowerSeries.HasSubst (smulSeries f Bhat (ω : 𝒪[K])) :=
    hasSubst_baseChange Bhat (SMul f f (ω : 𝒪[K])).zero_constantCoeff
  -- it suffices to check after composing with `θ` on the right
  refine PowerSeries.comp_right_cancel hθ0 hθ1 ?_
  calc ((baseChange Bhat g.toPowerSeries).comp (thetaConj f Bhat θ hθ1 a)).comp θ
      = (baseChange Bhat g.toPowerSeries).comp ((thetaConj f Bhat θ hθ1 a).comp θ) :=
        PowerSeries.subst_comp_subst_apply hAs hθs _
    _ = (baseChange Bhat g.toPowerSeries).comp (θ.comp (smulSeries f Bhat a)) := by
        rw [thetaConj_comp f Bhat θ hθ0 hθ1 a]
    _ = ((baseChange Bhat g.toPowerSeries).comp θ).comp (smulSeries f Bhat a) :=
        (PowerSeries.subst_comp_subst_apply hθs has _).symm
    _ = (θ.comp (smulSeries f Bhat (ω : 𝒪[K]))).comp (smulSeries f Bhat a) := by rw [hθω]
    _ = θ.comp ((smulSeries f Bhat (ω : 𝒪[K])).comp (smulSeries f Bhat a)) :=
        PowerSeries.subst_comp_subst_apply hωs has _
    _ = θ.comp (smulSeries f Bhat ((ω : 𝒪[K]) * a)) := by
        simp only [PowerSeries.comp]; rw [smulSeries_subst]
    _ = θ.comp (smulSeries f Bhat (a * (ω : 𝒪[K]))) := by rw [mul_comm]
    _ = θ.comp ((smulSeries f Bhat a).comp (smulSeries f Bhat (ω : 𝒪[K]))) := by
        simp only [PowerSeries.comp]; rw [smulSeries_subst]
    _ = (θ.comp (smulSeries f Bhat a)).comp (smulSeries f Bhat (ω : 𝒪[K])) :=
        (PowerSeries.subst_comp_subst_apply has hωs _).symm
    _ = ((thetaConj f Bhat θ hθ1 a).comp θ).comp (smulSeries f Bhat (ω : 𝒪[K])) := by
        rw [thetaConj_comp f Bhat θ hθ0 hθ1 a]
    _ = (thetaConj f Bhat θ hθ1 a).comp (θ.comp (smulSeries f Bhat (ω : 𝒪[K]))) :=
        PowerSeries.subst_comp_subst_apply hθs hωs _
    _ = (thetaConj f Bhat θ hθ1 a).comp ((baseChange Bhat g.toPowerSeries).comp θ) := by
        rw [← hθω]
    _ = ((thetaConj f Bhat θ hθ1 a).comp (baseChange Bhat g.toPowerSeries)).comp θ :=
        (PowerSeries.subst_comp_subst_apply hgs hθs _).symm

omit [IsUniformAddGroup K] in
/-- Base change preserves a vanishing constant term. -/
theorem constantCoeff_baseChange {p : PowerSeries 𝒪[K]} (hp : PowerSeries.constantCoeff p = 0) :
    PowerSeries.constantCoeff (baseChange Bhat p) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, baseChange, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hp, map_zero]

omit [IsUniformAddGroup K] in
/-- Base change on the linear coefficient. -/
theorem coeff_one_baseChange (p : PowerSeries 𝒪[K]) :
    PowerSeries.coeff 1 (baseChange Bhat p) = algebraMap 𝒪[K] Bhat (PowerSeries.coeff 1 p) := by
  rw [baseChange, PowerSeries.coeff_map]

/-! The four inputs to the uniqueness theorem for (17). Write `G₁ = θ ∘ F_f` and
`G₂ = F_g ∘ (θ, θ)`; both have zero constant term, the same linear part `θ₁ (X + Y)`, and both
intertwine `g` with `[ω]_f` acting coordinatewise. -/

/-- `G₁ = θ ∘ F_f` has zero constant term. -/
theorem constantCoeff_theta_subst (θ : PowerSeries Bhat)
    (hθ0 : PowerSeries.constantCoeff θ = 0) :
    MvPowerSeries.constantCoeff
      (θ.subst ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).toPowerSeries) = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero
    ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).zero_constantCoeff _ hθ0

omit [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K] in
/-- A formal group law has linear part `X + Y`. -/
theorem _root_.FormalGroup.homogeneousComponent_one {R : Type*} [CommRing R] (F : FormalGroup R) :
    MvPowerSeries.homogeneousComponent 1 F.toPowerSeries
      = (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) := by
  ext d
  rw [MvPowerSeries.coeff_homogeneousComponent]
  by_cases hd : d.degree = 1
  · obtain ⟨i, rfl⟩ : ∃ i : Fin 2, d = Finsupp.single i 1 := (Finsupp.sum_eq_one_iff d).mp hd
    fin_cases i
    · simpa [MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff] using F.lin_coeff_X
    · simpa [MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff] using F.lin_coeff_Y
  · rw [if_neg hd]
    have h0 : d ≠ Finsupp.single (0 : Fin 2) 1 := by rintro rfl; exact hd (by simp)
    have h1 : d ≠ Finsupp.single (1 : Fin 2) 1 := by rintro rfl; exact hd (by simp)
    simp [MvPowerSeries.coeff_X, h0, h1]

/-- `G₁ = θ ∘ F_f` and `G₂ = F_g ∘ (θ, θ)` agree in total degree `< 2`: both have linear part
`θ₁ · (X + Y)`. -/
theorem truncTotal_two_theta_subst (θ : PowerSeries Bhat)
    (hθ0 : PowerSeries.constantCoeff θ = 0) (hθ1 : IsUnit (PowerSeries.coeff 1 θ)) :
    (θ.subst ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).toPowerSeries).truncTotal 2
      = (((formalGroup g).map (algebraMap 𝒪[K] Bhat)).toPowerSeries.subst
          (θ.toMvPowerSeries ·)).truncTotal 2 := by
  have hFfB0 : MvPowerSeries.constantCoeff
      ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).toPowerSeries = 0 :=
    ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).zero_constantCoeff
  have hΘ0 : ∀ i : Fin 2, MvPowerSeries.constantCoeff (θ.toMvPowerSeries i) = 0 :=
    PowerSeries.constantCoeff_toMvPowerSeries hθ0
  have hFfB : PowerSeries.HasSubst ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).toPowerSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero hFfB0
  have hΘ : MvPowerSeries.HasSubst (fun i : Fin 2 => θ.toMvPowerSeries i) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero hΘ0
  have hθ0' : PowerSeries.coeff 0 θ = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hθ0]
  -- `θ ∘ F_f ≡ θ₁ · F_f` in total degree `< 2`
  have hleft : (θ.subst ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).toPowerSeries).truncTotal 2
      = (MvPowerSeries.C (PowerSeries.coeff 1 θ) *
          ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).toPowerSeries).truncTotal 2 := by
    rw [PowerSeries.truncTotal_subst_eq_trunc hFfB0]
    congr 1
    have hθtrunc : θ.trunc 2 = Polynomial.C (PowerSeries.coeff 1 θ) * Polynomial.X := by
      ext n
      rcases n with _ | _ | n <;>
        simp [PowerSeries.coeff_trunc, hθ0', Polynomial.coeff_C_mul, Polynomial.coeff_X]
    rw [hθtrunc]
    simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    rw [PowerSeries.subst_mul hFfB, PowerSeries.subst_C, PowerSeries.subst_X hFfB]
  -- `F_g ∘ (θ, θ) ≡ θ(X) + θ(Y)` in total degree `< 2`
  have hright : (((formalGroup g).map (algebraMap 𝒪[K] Bhat)).toPowerSeries.subst
        (θ.toMvPowerSeries ·)).truncTotal 2
      = (θ.toMvPowerSeries (0 : Fin 2) + θ.toMvPowerSeries (1 : Fin 2)).truncTotal 2 := by
    rw [MvPowerSeries.truncTotal_subst_eq_truncTotal_left hΘ0]
    congr 1
    rw [FormalGroup.truncTotal_two]
    simp only [MvPolynomial.coe_add, MvPolynomial.coe_X]
    rw [MvPowerSeries.subst_add hΘ, MvPowerSeries.subst_X hΘ, MvPowerSeries.subst_X hΘ]
  rw [hleft, hright]
  refine MvPowerSeries.truncTotal_two_eq_of_constantCoeff_eq_zero_of_homogeneousComponent_one_eq
    (by rw [map_mul, hFfB0, mul_zero]) (by rw [map_add, hΘ0 0, hΘ0 1, _root_.add_zero]) ?_
  rw [map_add, PowerSeries.homogeneousComponent_one_toMvPowerSeries,
    PowerSeries.homogeneousComponent_one_toMvPowerSeries, ← MvPowerSeries.smul_eq_C_mul,
    map_smul, FormalGroup.homogeneousComponent_one, smul_add]

/-- `g ∘ (θ ∘ F_f) = (θ ∘ F_f) ∘ ([ω]_f, [ω]_f)`, because `g ∘ θ = θ ∘ [ω]_f` and `[ω]_f` is an
endomorphism of `F_f`. -/
theorem theta_subst_intertwine_left (θ : PowerSeries Bhat)
    (hθ0 : PowerSeries.constantCoeff θ = 0) (hθ1 : IsUnit (PowerSeries.coeff 1 θ))
    (hθω : (baseChange Bhat g.toPowerSeries).comp θ
        = θ.comp (smulSeries f Bhat (ω : 𝒪[K]))) :
    (baseChange Bhat g.toPowerSeries).subst
        (θ.subst ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).toPowerSeries)
      = (θ.subst ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).toPowerSeries).subst
          ((smulSeries f Bhat (ω : 𝒪[K])).toMvPowerSeries ·) := by
  have hFfB : PowerSeries.HasSubst ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).toPowerSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero
      ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).zero_constantCoeff
  have hθs : PowerSeries.HasSubst θ := PowerSeries.HasSubst.of_constantCoeff_zero' hθ0
  have hBs : PowerSeries.HasSubst (smulSeries f Bhat (ω : 𝒪[K])) :=
    hasSubst_baseChange Bhat (SMul f f (ω : 𝒪[K])).zero_constantCoeff
  have hS : MvPowerSeries.HasSubst
      (fun i : Fin 2 => (smulSeries f Bhat (ω : 𝒪[K])).toMvPowerSeries i) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero
      (PowerSeries.constantCoeff_toMvPowerSeries (constantCoeff_smulSeries f Bhat _))
  have hθω' : PowerSeries.subst θ (baseChange Bhat g.toPowerSeries)
      = PowerSeries.subst (smulSeries f Bhat (ω : 𝒪[K])) θ := hθω
  -- `[ω]_f` is an endomorphism of `F_f`, base changed to `B̂`
  have hEndo : PowerSeries.subst ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).toPowerSeries
        (smulSeries f Bhat (ω : 𝒪[K]))
      = MvPowerSeries.subst (fun i : Fin 2 => (smulSeries f Bhat (ω : 𝒪[K])).toMvPowerSeries i)
          ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).toPowerSeries := by
    have hFf : PowerSeries.HasSubst (formalGroup f).toPowerSeries :=
      PowerSeries.HasSubst.of_constantCoeff_zero (formalGroup f).zero_constantCoeff
    have hfam : MvPowerSeries.HasSubst
        (fun i : Fin 2 => (SMul f f (ω : 𝒪[K])).toPowerSeries.toMvPowerSeries i) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero
        (PowerSeries.constantCoeff_toMvPowerSeries (SMul f f (ω : 𝒪[K])).zero_constantCoeff)
    have h := congrArg (MvPowerSeries.map (algebraMap 𝒪[K] Bhat)) (SMul f f (ω : 𝒪[K])).hom
    rw [PowerSeries.map_subst hFf, MvPowerSeries.map_subst hfam] at h
    simpa [smulSeries, baseChange, PowerSeries.map_toMvPowerSeries] using h
  calc PowerSeries.subst
        (PowerSeries.subst ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).toPowerSeries θ)
        (baseChange Bhat g.toPowerSeries)
      = PowerSeries.subst ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).toPowerSeries
          (PowerSeries.subst θ (baseChange Bhat g.toPowerSeries)) :=
        (PowerSeries.subst_comp_subst_apply hθs hFfB _).symm
    _ = PowerSeries.subst ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).toPowerSeries
          (PowerSeries.subst (smulSeries f Bhat (ω : 𝒪[K])) θ) := by rw [hθω']
    _ = PowerSeries.subst (PowerSeries.subst
          ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).toPowerSeries
            (smulSeries f Bhat (ω : 𝒪[K]))) θ :=
        PowerSeries.subst_comp_subst_apply hBs hFfB _
    _ = PowerSeries.subst (MvPowerSeries.subst
          (fun i : Fin 2 => (smulSeries f Bhat (ω : 𝒪[K])).toMvPowerSeries i)
            ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).toPowerSeries) θ := by rw [hEndo]
    _ = _ := by
        rw [PowerSeries.subst, PowerSeries.subst,
          MvPowerSeries.subst_comp_subst_apply hFfB.const hS]

/-- `g ∘ (F_g ∘ (θ, θ)) = (F_g ∘ (θ, θ)) ∘ ([ω]_f, [ω]_f)`, because `g` is an endomorphism of
`F_g` and `g ∘ θ = θ ∘ [ω]_f`. -/
theorem theta_subst_intertwine_right (θ : PowerSeries Bhat)
    (hθ0 : PowerSeries.constantCoeff θ = 0) (hθ1 : IsUnit (PowerSeries.coeff 1 θ))
    (hθω : (baseChange Bhat g.toPowerSeries).comp θ
        = θ.comp (smulSeries f Bhat (ω : 𝒪[K]))) :
    (baseChange Bhat g.toPowerSeries).subst
        (((formalGroup g).map (algebraMap 𝒪[K] Bhat)).toPowerSeries.subst (θ.toMvPowerSeries ·))
      = (((formalGroup g).map (algebraMap 𝒪[K] Bhat)).toPowerSeries.subst
          (θ.toMvPowerSeries ·)).subst
            ((smulSeries f Bhat (ω : 𝒪[K])).toMvPowerSeries ·) := by
  have hFgB : PowerSeries.HasSubst ((formalGroup g).map (algebraMap 𝒪[K] Bhat)).toPowerSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero
      ((formalGroup g).map (algebraMap 𝒪[K] Bhat)).zero_constantCoeff
  have hθs : PowerSeries.HasSubst θ := PowerSeries.HasSubst.of_constantCoeff_zero' hθ0
  have hBs : PowerSeries.HasSubst (smulSeries f Bhat (ω : 𝒪[K])) :=
    hasSubst_baseChange Bhat (SMul f f (ω : 𝒪[K])).zero_constantCoeff
  have hΘ : MvPowerSeries.HasSubst (fun i : Fin 2 => θ.toMvPowerSeries i) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero
      (PowerSeries.constantCoeff_toMvPowerSeries hθ0)
  have hS : MvPowerSeries.HasSubst
      (fun i : Fin 2 => (smulSeries f Bhat (ω : 𝒪[K])).toMvPowerSeries i) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero
      (PowerSeries.constantCoeff_toMvPowerSeries (constantCoeff_smulSeries f Bhat _))
  -- `g` is an endomorphism of `F_g`, base changed to `B̂`
  have hEndo : PowerSeries.subst ((formalGroup g).map (algebraMap 𝒪[K] Bhat)).toPowerSeries
        (baseChange Bhat g.toPowerSeries)
      = MvPowerSeries.subst (fun i : Fin 2 => (baseChange Bhat g.toPowerSeries).toMvPowerSeries i)
          ((formalGroup g).map (algebraMap 𝒪[K] Bhat)).toPowerSeries := by
    have hFg : PowerSeries.HasSubst (formalGroup g).toPowerSeries :=
      PowerSeries.HasSubst.of_constantCoeff_zero (formalGroup g).zero_constantCoeff
    have hfam : MvPowerSeries.HasSubst
        (fun i : Fin 2 => (LT_hom g).toPowerSeries.toMvPowerSeries i) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero
        (PowerSeries.constantCoeff_toMvPowerSeries (LT_hom g).zero_constantCoeff)
    have h := congrArg (MvPowerSeries.map (algebraMap 𝒪[K] Bhat)) (LT_hom g).hom
    rw [PowerSeries.map_subst hFg, MvPowerSeries.map_subst hfam] at h
    simpa [baseChange, PowerSeries.map_toMvPowerSeries, LT_hom] using h
  -- `g ∘ θ = θ ∘ [ω]_f`, read off in each variable
  have hfam : ∀ i : Fin 2,
      PowerSeries.subst (θ.toMvPowerSeries i) (baseChange Bhat g.toPowerSeries)
        = PowerSeries.subst ((smulSeries f Bhat (ω : 𝒪[K])).toMvPowerSeries i) θ := fun i => by
    rw [← PowerSeries.toMvPowerSeries_comp hθs i, ← PowerSeries.toMvPowerSeries_comp hBs i, hθω]
  calc PowerSeries.subst (MvPowerSeries.subst (fun i : Fin 2 => θ.toMvPowerSeries i)
        ((formalGroup g).map (algebraMap 𝒪[K] Bhat)).toPowerSeries)
        (baseChange Bhat g.toPowerSeries)
      = MvPowerSeries.subst (fun i : Fin 2 => θ.toMvPowerSeries i)
          (PowerSeries.subst ((formalGroup g).map (algebraMap 𝒪[K] Bhat)).toPowerSeries
            (baseChange Bhat g.toPowerSeries)) := by
        rw [PowerSeries.subst, PowerSeries.subst,
          MvPowerSeries.subst_comp_subst_apply hFgB.const hΘ]
    _ = MvPowerSeries.subst (fun i : Fin 2 => θ.toMvPowerSeries i)
          (MvPowerSeries.subst
            (fun i : Fin 2 => (baseChange Bhat g.toPowerSeries).toMvPowerSeries i)
            ((formalGroup g).map (algebraMap 𝒪[K] Bhat)).toPowerSeries) := by rw [hEndo]
    _ = MvPowerSeries.subst (fun i : Fin 2 => MvPowerSeries.subst
          (fun j : Fin 2 => θ.toMvPowerSeries j)
          ((baseChange Bhat g.toPowerSeries).toMvPowerSeries i))
            ((formalGroup g).map (algebraMap 𝒪[K] Bhat)).toPowerSeries :=
        MvPowerSeries.subst_comp_subst_apply
          (MvPowerSeries.hasSubst_of_constantCoeff_zero
            (PowerSeries.constantCoeff_toMvPowerSeries
              (constantCoeff_baseChange Bhat constantCoeff_F))) hΘ _
    _ = MvPowerSeries.subst (fun i : Fin 2 => MvPowerSeries.subst
          (fun j : Fin 2 => (smulSeries f Bhat (ω : 𝒪[K])).toMvPowerSeries j)
          (θ.toMvPowerSeries i))
            ((formalGroup g).map (algebraMap 𝒪[K] Bhat)).toPowerSeries := by
        simp only [PowerSeries.subst_toMvPowerSeries hΘ, PowerSeries.subst_toMvPowerSeries hS,
          hfam]
    _ = _ := (MvPowerSeries.subst_comp_subst_apply hΘ hS _).symm

/-- **Lemma 2, (17).** `F(X,Y) = θ(F_f(θ⁻¹X, θ⁻¹Y))` has linear part `X + Y` and commutes with
`g = θ ∘ [ω]_f ∘ θ⁻¹`, because `[ω]_f` is an endomorphism of `F_f`. By the uniqueness half of the
constructive lemma, `F = F_g`; that is exactly `θ(F_f(X,Y)) = F_g(θX, θY)`.

The one-variable counterpart of the required uniqueness is now available as
`PowerSeries.eq_of_comp_eq_comp` (used for (18) via `constructive_lemma_unique_baseChange`).
What is still missing is its `MvPowerSeries` analogue, with "degree `n`" replaced by "total
degree `n`": a series `G` in `σ` variables with zero constant term, prescribed linear part, and
`F₁ ∘ G = G ∘ (F₂(X_s))_s` is unique over a domain, as soon as the common linear coefficient `r`
of `F₁, F₂` satisfies `r ≠ 0` and `r ^ m ≠ 1` for `m ≥ 1`. The induction is identical — compare
coefficients in total degree `n ≥ 2` to get `r · coeff d D = coeff d D · rⁿ` — and needs:

* the multivariate `coeff_pow_congr`: for `|d| = n` and `k ≥ 2`, `coeff d (G₁ᵏ) = coeff d (G₂ᵏ)`
  as soon as `G₁, G₂` agree in all total degrees `< n` (same antidiagonal argument as the
  one-variable proof, with `Finsupp.sum` in place of the degree);
* the right-hand side computation `coeff e (D ∘ (F₂(X_s))_s) = coeff e D * r ^ |e|` for `D`
  vanishing below total degree `|e|`. This is the genuinely new ingredient: it needs that
  `∏_s (F₂(X_s)) ^ (d s)` has all its terms in multidegrees `≥ d` pointwise, so that among
  multidegrees of total degree `|d|` only `d` itself contributes, with coefficient
  `∏_s r ^ (d s) = r ^ |d|`. -/
theorem theta_hom [IsDomain Bhat] (hinj : Function.Injective (algebraMap 𝒪[K] Bhat))
    (θ : PowerSeries Bhat)
    (hθ0 : PowerSeries.constantCoeff θ = 0) (hθ1 : IsUnit (PowerSeries.coeff 1 θ))
    (hθω : (baseChange Bhat g.toPowerSeries).comp θ
        = θ.comp (smulSeries f Bhat (ω : 𝒪[K]))) :
    θ.subst ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).toPowerSeries
      = ((formalGroup g).map (algebraMap 𝒪[K] Bhat)).toPowerSeries.subst
          (θ.toMvPowerSeries ·) := by
  have hr0 : algebraMap 𝒪[K] Bhat ω.val ≠ 0 := fun h =>
    ω.ne_zero (by rw [show (ω.val : 𝒪[K]) = 0 from hinj (by rw [h, map_zero])]; rfl)
  have hrne : ∀ m, 1 ≤ m → algebraMap 𝒪[K] Bhat ω.val ^ m ≠ 1 := by
    intro m hm hc
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hpow : (ω.val : 𝒪[K]) ^ (k + 1) = 1 := hinj (by rw [map_pow, map_one]; exact hc)
    exact ω.valuation_gt_one.not_isUnit
      (isUnit_of_dvd_one ⟨(ω.val : 𝒪[K]) ^ k, by rw [← hpow, pow_succ']⟩)
  exact MvPowerSeries.eq_of_subst_eq_subst hr0 hrne
    (constantCoeff_baseChange Bhat constantCoeff_F)
    (by rw [coeff_one_baseChange, coeff_one_F])
    (constantCoeff_smulSeries f Bhat _) (coeff_one_smulSeries f Bhat _)
    (constantCoeff_theta_subst f Bhat θ hθ0)
    (truncTotal_two_theta_subst f g Bhat θ hθ0 hθ1)
    (theta_subst_intertwine_left f g Bhat θ hθ0 hθ1 hθω)
    (theta_subst_intertwine_right f g Bhat θ hθ0 hθ1 hθω)

/-- **Lemma 2, (18).** For `a ∈ A`, `A_a = θ ∘ [a]_f ∘ θ⁻¹` has linear part `aX` and commutes with
`g`, because `[a]_f` commutes with `[ω]_f`. By uniqueness in the constructive lemma `A_a = [a]_g`,
i.e. `θ ∘ [a]_f = [a]_g ∘ θ`. -/
theorem theta_smul [IsDomain Bhat] (hinj : Function.Injective (algebraMap 𝒪[K] Bhat))
    (θ : PowerSeries Bhat)
    (hθ0 : PowerSeries.constantCoeff θ = 0) (hθ1 : IsUnit (PowerSeries.coeff 1 θ))
    (hθω : (baseChange Bhat g.toPowerSeries).comp θ
        = θ.comp (smulSeries f Bhat (ω : 𝒪[K])))
    (a : 𝒪[K]) :
    θ.comp (smulSeries f Bhat a) = (baseChange Bhat (SMul g g a).toPowerSeries).comp θ := by
  rw [← thetaConj_comp f Bhat θ hθ0 hθ1 a,
    constructive_lemma_unique_baseChange Bhat hinj g g a (thetaConj f Bhat θ hθ1 a)
      (trunc_two_thetaConj f Bhat θ hθ0 hθ1 a)
      (thetaConj_comm f g Bhat θ hθ0 hθ1 hθω a)]

include hω in
/-- **Lemma 2.** There exists a series `θ ∈ Bhat⟦X⟧` with unit linear coefficient (so `θ ≡ εX`
`(mod deg 2)`, `ε = coeff₁ θ` a unit) and no constant term, satisfying:

* **(16)** `θ^σ(X) = θ([u]_f(X))` — the Frobenius twist of `θ` is `θ` precomposed with `[u]_f`;
* **(17)** `θ(F_f(X, Y)) = F_g(θ(X), θ(Y))` — i.e. `θ` is a homomorphism `F_f → F_g` over `Bhat`;
* **(18)** `θ([a]_f(X)) = [a]_g(θ(X))` for all `a ∈ A` — `θ` intertwines the two `A`-actions.

The witness is the explicitly constructed `theta`; (16) is `frobSeries_theta`, and (17)/(18) come
from `theta_hom` and `theta_smul` applied to it. -/
theorem lemma2 [IsDomain Bhat] (hB : IsFrobeniusOfUnramifiedCompletion Bhat frob) :
    ∃ θ : PowerSeries Bhat,
      IsUnit (PowerSeries.coeff 1 θ) ∧
      PowerSeries.constantCoeff θ = 0 ∧
      -- (16)
      PowerSeries.map frob.toAlgHom.toRingHom θ
        = θ.subst (PowerSeries.map (algebraMap 𝒪[K] Bhat) (SMul f f (u : 𝒪[K])).toPowerSeries) ∧
      -- (17): θ is a formal-group homomorphism F_f → F_g over Bhat
      θ.subst ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).toPowerSeries
        = ((formalGroup g).map (algebraMap 𝒪[K] Bhat)).toPowerSeries.subst (θ.toMvPowerSeries ·) ∧
      -- (18): θ intertwines the A-actions [a]_f and [a]_g
      (∀ a : 𝒪[K],
        θ.subst (PowerSeries.map (algebraMap 𝒪[K] Bhat) (SMul f f a).toPowerSeries)
          = (PowerSeries.map (algebraMap 𝒪[K] Bhat) (SMul g g a).toPowerSeries).subst θ) := by
  refine ⟨theta u hω f g Bhat frob hB, isUnit_coeff_one_theta u hω f g Bhat frob hB,
    constantCoeff_theta u hω f g Bhat frob hB, frobSeries_theta u hω f g Bhat frob hB,
    theta_hom f g Bhat hB.algebraMap_injective _ (constantCoeff_theta u hω f g Bhat frob hB)
      (isUnit_coeff_one_theta u hω f g Bhat frob hB) (g_comp_theta u hω f g Bhat frob hB),
    fun a => theta_smul f g Bhat hB.algebraMap_injective _
      (constantCoeff_theta u hω f g Bhat frob hB)
      (isUnit_coeff_one_theta u hω f g Bhat frob hB)
      (g_comp_theta u hω f g Bhat frob hB) a⟩

end Lemma2

/-! ## The reciprocity map `r_π` (prerequisites of Theorem 3)

Setup: `T/k` the (abstract) maximal unramified extension with Frobenius `σ`, and `L = L_π = k(Λ_f)`
the (totally ramified) field of `π`-power torsion, carrying the `𝒪[K]`-module `M_f(L)` and its
`Gal(L/K)`-action from `Theorem2`. The Galois group of the compositum `G(L_π T/k)` is modelled as
`(L ≃ₐ[K] L) × (T ≃ₐ[K] T)`. -/

section Reciprocity

variable {π : (valuation K).Uniformizer} (f : 𝓕 π)
  (T : Type*) [Field T] [Algebra K T] (frob : T ≃ₐ[K] T)
  (L : Type*) [Field L] [Algebra K L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] [FiniteDimensional K L]
  (n : ℕ) [IsLubinTateField f L n]

/-- The image of an integer unit `u ∈ U = A^×` in `k^× = Kˣ`. -/
def unitToUnitsK (u : (𝒪[K])ˣ) : Kˣ := Units.map (algebraMap 𝒪[K] K).toMonoidHom u

/-- A uniformizer `π ∈ A` as an element of `k^× = Kˣ`. -/
def uniformizerToUnitsK (π : (valuation K).Uniformizer) : Kˣ :=
  Units.mk0 (π.val : K) π.ne_zero

/-- `IsReciprocityMap f T σ L r` says that `r : k^× → G(L_π T/k) = (L ≃ₐ[K] L) × (T ≃ₐ[K] T)` is a
reciprocity homomorphism for `π` (in the sense of Lubin–Tate §2), i.e. it satisfies the two
defining relations on the generators of `k^×`:

* **(b)** `r(π)` is the identity on `L_π` and the Frobenius `σ` on `T`: `r(π) = (1, σ)`;
* **(a)/(15)** for a unit `u ∈ U`, `r(u)` is the identity on `T`, and acts on the torsion `Λ_f`
  as `[u⁻¹]_f`: `λ^{r(u)} = [u⁻¹]_f(λ)` for `λ ∈ Λ_f`. -/
structure IsReciprocityMap (r : Kˣ →* (L ≃ₐ[K] L) × (T ≃ₐ[K] T)) : Prop where
  /-- (b): `r(π) = (id_{L}, σ)`. -/
  map_uniformizer : r (uniformizerToUnitsK π) = (1, frob)
  /-- (a): `r(u)` is trivial on `T`. -/
  map_unit_on_T : ∀ u : (𝒪[K])ˣ, (r (unitToUnitsK u)).2 = 1
  /-- (15): `r(u)` acts on the `π`-torsion `Λ_f` as the scalar `[u⁻¹]_f = u⁻¹ · (-)`. -/
  map_unit_on_torsion : ∀ (u : (𝒪[K])ˣ) (x : Point f L), x ∈ torsionAll f L →
    pointGaloisSMul f L (r (unitToUnitsK u)).1 x = ((u⁻¹ : (𝒪[K])ˣ) : 𝒪[K]) • x

variable (π) in
/-- The one input to `r_π` that is not constructed here: the **`π`-adic splitting**
`k^× ≅ U × ⟨π⟩` of Lubin–Tate §2. Every `a ∈ k^×` is uniquely `u · π^m` with `u ∈ U = A^×` and
`m ∈ ℤ`, recorded by the two projections `unitPart` and `ord` (written multiplicatively, so
`ord : k^× →* Multiplicative ℤ`). It is data because mathlib has no `Kˣ ≃* 𝒪ˣ × ℤ` for a
discretely valued field.

The other half of `r_π` — the action of `U` on `L_π` — is *not* assumed: it is `unitActionOf`,
built from `galoisUnitEquiv` of Theorem 2(e). -/
structure ReciprocityData where
  /-- The `π`-adic valuation `a ↦ m`, written multiplicatively. -/
  ord : Kˣ →* Multiplicative ℤ
  /-- The unit part `a ↦ u = a · π^{-m}`. -/
  unitPart : Kˣ →* (𝒪[K])ˣ
  /-- `unitPart` and `ord` really do split `a` as `u · π^m`. -/
  mul_eq : ∀ a : Kˣ,
    unitToUnitsK (unitPart a) * uniformizerToUnitsK π ^ (Multiplicative.toAdd (ord a)) = a
  /-- `π` has valuation `1`. -/
  ord_uniformizer : ord (uniformizerToUnitsK π) = Multiplicative.ofAdd 1
  /-- `π` has trivial unit part. -/
  unitPart_uniformizer : unitPart (uniformizerToUnitsK π) = 1
  /-- A unit has valuation `0`. -/
  ord_unit : ∀ u : (𝒪[K])ˣ, ord (unitToUnitsK u) = 1
  /-- A unit is its own unit part. -/
  unitPart_unit : ∀ u : (𝒪[K])ˣ, unitPart (unitToUnitsK u) = u

/-- **The action of `A^×` on `L_π`, constructed** from the Theorem 2(e) identification rather
than assumed: `u` acts as the automorphism corresponding to `u⁻¹`. The inversion is what makes
relation (15) come out as `λ^{r(u)} = [u⁻¹]_f(λ)`. -/
def unitActionOf : (𝒪[K])ˣ →* (L ≃ₐ[K] L) :=
  (galoisUnitEquiv f L n).symm.toMonoidHom.comp
    ((Units.map (Ideal.Quotient.mk (Ideal.span {(π : 𝒪[K]) ^ n})).toMonoidHom).comp invMonoidHom)

/-- Relation (15) for the constructed action: it is `GaloisUnitEquiv.smul_torsion` (Theorem 2(d))
evaluated at `e⁻¹ u⁻¹`. -/
theorem unitActionOf_torsion (u : (𝒪[K])ˣ)
    (x : Point f L) (hx : x ∈ torsionAll f L) :
    pointGaloisSMul f L (unitActionOf f L n u) x = ((u⁻¹ : (𝒪[K])ˣ) : 𝒪[K]) • x := by
  set v : (𝒪[K] ⧸ Ideal.span {(π : 𝒪[K]) ^ n})ˣ :=
    Units.map (Ideal.Quotient.mk (Ideal.span {(π : 𝒪[K]) ^ n})).toMonoidHom u⁻¹ with hv
  set σ : L ≃ₐ[K] L := (galoisUnitEquiv f L n).symm v with hσ
  have hgal : galoisUnit f L n σ = v := (galoisUnitEquiv f L n).apply_symm_apply v
  have hdvd : (π : 𝒪[K]) ^ n ∣ galoisScalar f L n σ - ((u⁻¹ : (𝒪[K])ˣ) : 𝒪[K]) := by
    have h2 := congrArg Units.val hgal
    rw [galoisUnit_val] at h2
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    exact h2
  have hzero := smul_eq_zero_of_dvd f L n hdvd hx
  rw [sub_smul, sub_eq_zero] at hzero
  rw [show unitActionOf f L n u = σ from rfl, galoisScalar_smul f L n σ hx, hzero]

/-- **The reciprocity map `r_π`.** Writing `a ∈ k^×` as `u · π^m` with `u ∈ U` and `m ∈ ℤ`,
`r_π(a)` acts on `L_π` as the Theorem 2(e) automorphism attached to `u`, and on `T` as `σ^m`.
It is a homomorphism because `unitPart` and `ord` are. -/
def reciprocityMap (d : ReciprocityData π) : Kˣ →* (L ≃ₐ[K] L) × (T ≃ₐ[K] T) :=
  ((unitActionOf f L n).comp d.unitPart).prod
    (MonoidHom.comp
      { toFun := fun m => frob ^ (Multiplicative.toAdd m)
        map_one' := zpow_zero frob
        map_mul' := fun _ _ => zpow_add frob _ _ } d.ord)

@[simp]
theorem reciprocityMap_apply (d : ReciprocityData π) (a : Kˣ) :
    reciprocityMap f T frob L n d a
      = (unitActionOf f L n (d.unitPart a), frob ^ (Multiplicative.toAdd (d.ord a))) := rfl

/-- **Prerequisite of Theorem 3.** The explicitly constructed `reciprocityMap` satisfies the
defining relations (b) and (a)/(15) of a reciprocity map: on `π` the unit part is trivial and the
valuation is `1`, giving `(1, σ)`; on a unit `u` the valuation is `0`, giving `(unitAction u, 1)`,
and `unitAction u` acts on `Λ_f` as `[u⁻¹]_f` by construction. -/
theorem isReciprocityMap_reciprocityMap (d : ReciprocityData π) :
    IsReciprocityMap f T frob L (reciprocityMap f T frob L n d) where
  map_uniformizer :=
    Prod.ext (by simp [d.unitPart_uniformizer]) (by simp [d.ord_uniformizer])
  map_unit_on_T u := by simp [d.ord_unit u]
  map_unit_on_torsion u x hx := by
    simpa [d.unitPart_unit u] using unitActionOf_torsion f L n u x hx

include n in
/-- **Existence of `r_π`**, from the explicit construction. -/
theorem exists_reciprocityMap (d : ReciprocityData π) :
    ∃ r : Kˣ →* (L ≃ₐ[K] L) × (T ≃ₐ[K] T), IsReciprocityMap f T frob L r :=
  ⟨reciprocityMap f T frob L n d, isReciprocityMap_reciprocityMap f T frob L n d⟩

/-- **Equation (14).** For `a = u·πᵐ ∈ k^×` (`u ∈ U`), the reciprocity map acts on `T` as the
`m`-th power of Frobenius: `r_π(a) = σᵐ` on `T`. -/
theorem reciprocity_eqn14 {r : Kˣ →* (L ≃ₐ[K] L) × (T ≃ₐ[K] T)}
    (hr : IsReciprocityMap f T frob L r) (u : (𝒪[K])ˣ) (m : ℕ) :
    (r (unitToUnitsK u * uniformizerToUnitsK π ^ m)).2 = frob ^ m := by
  rw [map_mul, map_pow, hr.map_uniformizer]
  simp [hr.map_unit_on_T u]

/-- **Equation (15).** For `a = u·πᵐ ∈ k^×`, the reciprocity map acts on `Λ_f` as `[u⁻¹]_f`:
`λ^{r_π(a)} = [u⁻¹]_f(λ)` for `λ ∈ Λ_f`. (The `πᵐ`-part acts trivially on the torsion.) -/
theorem reciprocity_eqn15 {r : Kˣ →* (L ≃ₐ[K] L) × (T ≃ₐ[K] T)}
    (hr : IsReciprocityMap f T frob L r) (u : (𝒪[K])ˣ) (m : ℕ)
    (x : Point f L) (hx : x ∈ torsionAll f L) :
    pointGaloisSMul f L (r (unitToUnitsK u * uniformizerToUnitsK π ^ m)).1 x
      = ((u⁻¹ : (𝒪[K])ˣ) : 𝒪[K]) • x := by
  have h1 : (r (unitToUnitsK u * uniformizerToUnitsK π ^ m)).1 = (r (unitToUnitsK u)).1 := by
    rw [map_mul, map_pow, hr.map_uniformizer]
    simp
  rw [h1]
  exact hr.map_unit_on_torsion u x hx

/-! ## Theorem 3

*The field `L_π T` and the homomorphism `r_π` are independent of `π`.* Modelled here, over a fixed
compositum `G(L_π T/k) = (L ≃ₐ[K] L) × (T ≃ₐ[K] T)`, as: any two reciprocity maps coincide. Field
independence (`L_π T = L_ω T`) is encoded by the shared codomain. -/

include n in
/-- **Theorem 3.** The reciprocity homomorphism `r_π` does not depend on the choice of prime `π`:
any two maps satisfying the reciprocity relations are equal.

This is the paper's argument, and it uses two facts beyond the relations packaged in
`IsReciprocityMap`, both of which have to be supplied:

* `d.mul_eq`, the `π`-adic splitting `a = u · π^m` of `k^×` — the relations only pin `r` down on
  the generators `U` and `π`, so reaching a general `a` needs the factorisation;
* faithfulness of the action of `Gal(L/K)` on the torsion `Λ_f` — relation (15) determines `r(u)`
  only through that action, so without it two different automorphisms could satisfy it. This is
  now *supplied* by the `IsLubinTateField f L` hypothesis in scope, via
  `eq_of_pointGaloisSMul_eq`, rather than assumed.

Given those, the proof is short: `r₁` and `r₂` agree on `U` (same action on `Λ_f` by (15), both
trivial on `T` by (a)) and on `π` (both `(1, σ)` by (b)), hence on all of `k^×`. -/
theorem theorem3_independent_of_pi (d : ReciprocityData π)
    (r₁ r₂ : Kˣ →* (L ≃ₐ[K] L) × (T ≃ₐ[K] T))
    (h₁ : IsReciprocityMap f T frob L r₁) (h₂ : IsReciprocityMap f T frob L r₂) :
    r₁ = r₂ := by
  -- on a unit `u ∈ U`: the two agree on `T` (both trivial) and on `L` (both act as `[u⁻¹]_f`)
  have hunit : ∀ u : (𝒪[K])ˣ, r₁ (unitToUnitsK u) = r₂ (unitToUnitsK u) := fun u =>
    Prod.ext
      (eq_of_pointGaloisSMul_eq (n := n) f L fun x hx => by
        rw [h₁.map_unit_on_torsion u x hx, h₂.map_unit_on_torsion u x hx])
      (by rw [h₁.map_unit_on_T u, h₂.map_unit_on_T u])
  -- a general `a ∈ k^×` is `u · π^m`, and both maps send `π` to `(1, σ)`
  refine MonoidHom.ext fun a => ?_
  rw [← d.mul_eq a, map_mul, map_mul, map_zpow, map_zpow, hunit, h₁.map_uniformizer,
    h₂.map_uniformizer]

end Reciprocity

end

end FormalGroup.LubinTate
