module

public import FormalGroupLaws.LubinTateTheory.Basic
public import FormalGroupLaws.ForMathlib.ValuationIntegersExtension
public import Mathlib.RingTheory.Valuation.Integral

/-!
# The action of `Gal(L/K)` on `M_f(L) = F(𝓂[L])`

For a finite extension `L / K` of nonarchimedean local fields, a `K`-algebra automorphism `σ` of
`L` restricts to a ring automorphism of `𝒪[L]` (`galoisIntegerEquiv`) and hence acts on the points
`Point f L = F(𝓂[L])` of the Lubin–Tate formal group (`pointGaloisSMul`).

## Main results

* `algEquiv_mem_integer`, `galoisInteger`, `galoisIntegerEquiv` — `σ` preserves `𝒪[L]`, because
  `𝒪[L]` is the integral closure of `𝒪[K]` in `L`.
* `valuation_algEquiv_le`, `continuous_algEquiv`, `continuous_galoisInteger` — `σ` preserves the
  valuative relation, hence permutes the valuation balls, hence is continuous.
* `pointGaloisSMul` — the resulting action on `M_f(L)`, and `pointGaloisSMul_smul`, the fact that
  it is `𝒪[K]`-**linear**: `σ([a]_f(x)) = [a]_f(σ x)`. Linearity is where continuity is needed —
  `[a]_f(x)` is an infinite sum, moved through `σ` by `FormalGroupHom.applyPoint_map`.
-/

@[expose] public section

noncomputable section

open ValuativeRel MvPowerSeries Classical Finsupp

namespace FormalGroup.LubinTate

section

variable {K : Type*} [Field K] [ValuativeRel K]
  [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]

variable {π : (valuation K).Uniformizer} (f : 𝓕 π)

section Extension

variable (L : Type*) [Field L] [Algebra K L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
  [IsNonarchimedeanLocalField L] [ValuativeExtension K L] [FiniteDimensional K L]

/- `Point f L` carries a stand-alone `Zero` instance (`FormalGroup.instZeroPoint`) besides the one
reachable through `Module 𝒪[K] (Point f L)`; the two are definitionally equal but are not
identified during instance synthesis, so the generic `smul_zero` does not apply to
`(0 : Point f L)`. This is the project's own `smul_zero`, routed through `pointSMul_smul_zero`. -/
omit [FiniteDimensional K L] in
theorem point_smul_zero (a : 𝒪[K]) : a • (0 : Point f L) = 0 := pointSMul_smul_zero f L a


/-- A `K`-algebra automorphism `σ` of `L` maps `𝒪[L]` into itself: `x ∈ 𝒪[L]` is integral over
`𝒪[K]` (`instIsIntegral_integer`); `σ` fixes `𝒪[K]`, so `σ x` is integral over `𝒪[K]` too; and
`𝒪[L]`, being integrally closed in `L`, contains every such element. -/
theorem algEquiv_mem_integer (σ : L ≃ₐ[K] L) (x : 𝒪[L]) : σ (x : L) ∈ 𝒪[L] := by
  have h1 : IsIntegral 𝒪[K] (x : L) := by
    exact (Algebra.IsIntegral.isIntegral (R := 𝒪[K]) x).map
      (IsScalarTower.toAlgHom 𝒪[K] 𝒪[L] L)
  have h2 : IsIntegral 𝒪[K] (σ (x : L)) := h1.map (AlgEquiv.restrictScalars 𝒪[K] σ).toAlgHom
  exact (Valuation.integer.integers (valuation L)).mem_of_integral h2.tower_top

/-- The restriction of a `K`-algebra automorphism `σ` of `L` to a ring endomorphism of `𝒪[L]`
(`algEquiv_mem_integer`). -/
def galoisInteger (σ : L ≃ₐ[K] L) : 𝒪[L] →+* 𝒪[L] where
  toFun x := ⟨σ (x : L), algEquiv_mem_integer L σ x⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by apply Subtype.ext; simp
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp

/-- `σ` as a ring **automorphism** of `𝒪[L]` (its inverse is induced by `σ⁻¹`). -/
def galoisIntegerEquiv (σ : L ≃ₐ[K] L) : 𝒪[L] ≃+* 𝒪[L] :=
  RingEquiv.ofRingHom (galoisInteger L σ) (galoisInteger L σ.symm)
    (RingHom.ext fun x => Subtype.ext (σ.apply_symm_apply (x : L)))
    (RingHom.ext fun x => Subtype.ext (σ.symm_apply_apply (x : L)))

/-! #### Continuity of the Galois action

`σ ∈ Gal(L/K)` maps `𝒪[L]` into itself (`algEquiv_mem_integer`), so it *preserves the valuative
relation*: `v x ≤ v y ↔ v (σ x) ≤ v (σ y)`, because `x / y ∈ 𝒪[L] ↔ σ(x/y) = σ x / σ y ∈ 𝒪[L]`
(the converse direction is `σ⁻¹`). That is exactly the statement that `σ` is a homeomorphism for
the valuative topology — the valuation balls are permuted among themselves — and this is what
allows `σ` to be pushed through the infinite sums defining the Lubin–Tate action `[a]_f`.

(Only the *relation*, not the valuation, is needed: `v (σ x) = v x` also holds — it is the
uniqueness of the valuation extension — but proving it would require the spectral norm, whereas
continuity only needs the balls to match up, which the surjectivity of `valuation L` supplies.) -/

/-- `σ ∈ Gal(L/K)` preserves the valuative relation: `v x ≤ v y → v (σ x) ≤ v (σ y)`. Proof: for
`y ≠ 0` the hypothesis says `x / y ∈ 𝒪[L]`, hence `σ (x / y) = σ x / σ y ∈ 𝒪[L]`
(`algEquiv_mem_integer`). -/
theorem valuation_algEquiv_le (σ : L ≃ₐ[K] L) {x y : L} (h : valuation L x ≤ valuation L y) :
    valuation L (σ x) ≤ valuation L (σ y) := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [map_zero, le_zero_iff] at h
    have hx : x = 0 := by simpa using h
    simp [hx]
  · have hvy : 0 < valuation L y := by simpa [pos_iff_ne_zero] using hy
    have hmem : x / y ∈ 𝒪[L] := by
      rw [Valuation.mem_integer_iff, map_div₀, div_le_one₀ hvy]
      exact h
    have hσ := algEquiv_mem_integer L σ ⟨x / y, hmem⟩
    rw [Valuation.mem_integer_iff] at hσ
    simp only [map_div₀] at hσ
    have hσy : 0 < valuation L (σ y) := by
      simp only [pos_iff_ne_zero, ne_eq, _root_.map_eq_zero]
      exact fun h0 => hy (σ.injective (by simpa using h0))
    rwa [div_le_one₀ hσy] at hσ

/-- The strict form of `valuation_algEquiv_le`, obtained by applying that lemma to `σ⁻¹`. -/
theorem valuation_algEquiv_lt (σ : L ≃ₐ[K] L) {x y : L} (h : valuation L x < valuation L y) :
    valuation L (σ x) < valuation L (σ y) := by
  by_contra hcon
  rw [not_lt] at hcon
  have hle := valuation_algEquiv_le L σ.symm hcon
  simp only [AlgEquiv.symm_apply_apply] at hle
  exact absurd hle (not_le.mpr h)

/-- **`σ ∈ Gal(L/K)` is continuous.** Given a target ball of radius `γ`, write `γ = v s`
(`valuation_surjective`) and take the source ball of radius `v (σ⁻¹ s)`; `valuation_algEquiv_lt`
maps one into the other. -/
theorem continuous_algEquiv (σ : L ≃ₐ[K] L) : Continuous (σ : L → L) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,
    (IsValuativeTopology.hasBasis_nhds x).tendsto_iff (IsValuativeTopology.hasBasis_nhds (σ x))]
  intro γ _
  obtain ⟨s, hs⟩ := ValuativeRel.valuation_surjective (γ : ValueGroupWithZero L)
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact γ.ne_zero (by simpa using hs.symm)
  set t : L := σ.symm s with ht
  have hσt : σ t = s := σ.apply_symm_apply s
  have ht0 : valuation L t ≠ 0 := by
    simp only [ne_eq, _root_.map_eq_zero]
    intro h0
    exact hs0 (by rw [← hσt, h0, map_zero])
  refine ⟨Units.mk0 (valuation L t) ht0, trivial, fun z hz => ?_⟩
  simp only [Set.mem_ofPred_eq, Units.val_mk0] at hz ⊢
  have hlt := valuation_algEquiv_lt L σ (x := z - x) (y := t) hz
  rwa [map_sub, hσt, hs] at hlt

/-- The restriction `galoisInteger L σ` of `σ` to `𝒪[L]` is continuous (`𝒪[L]` carries the
subspace topology). -/
theorem continuous_galoisInteger (σ : L ≃ₐ[K] L) : Continuous (galoisInteger L σ) :=
  Continuous.subtype_mk ((continuous_algEquiv L σ).comp continuous_subtype_val) _

/-- `σ` as an **`𝒪[K]`-algebra** endomorphism of `𝒪[L]`: it fixes `𝒪[K]` because it fixes `K`
(`AlgEquiv.commutes`). This is the form required by `MvPowerSeries.comp_aeval`. -/
def galoisIntegerAlgHom (σ : L ≃ₐ[K] L) : 𝒪[L] →ₐ[𝒪[K]] 𝒪[L] where
  __ := galoisInteger L σ
  commutes' r := by
    apply Subtype.ext
    show σ ((algebraMap 𝒪[K] 𝒪[L] r : L)) = ((algebraMap 𝒪[K] 𝒪[L] r : L))
    rw [Valuation.HasExtension.val_algebraMap]
    exact σ.commutes _

omit [IsUniformAddGroup L] in
/-- In the compact DVR `𝒪[L]`, an element is topologically nilpotent iff it lies in the maximal
ideal, i.e. iff its valuation is `< 1`. -/
theorem isTopologicallyNilpotent_integer_iff (a : 𝒪[L]) :
    IsTopologicallyNilpotent a ↔ valuation L (a : L) < 1 := by
  have hle : valuation L (a : L) ≤ 1 := a.2
  rw [IsTopologicallyNilpotent, tendsto_subtype_rng]
  simp only [ZeroMemClass.coe_zero, SubmonoidClass.coe_pow]
  constructor
  · intro h
    obtain ⟨m, hm⟩ :=
      ((IsValuativeTopology.hasBasis_nhds_zero L).tendsto_right_iff.mp h 1 trivial).exists
    simp only [Set.mem_ofPred_eq, map_pow, Units.val_one] at hm
    by_contra hge
    rw [not_lt] at hge
    rw [le_antisymm hle hge, one_pow] at hm
    exact lt_irrefl 1 hm
  · intro hlt
    rw [(IsValuativeTopology.hasBasis_nhds_zero L).tendsto_right_iff]
    intro γ _
    obtain ⟨n, hn⟩ := exists_pow_lt₀ hlt γ
    refine Filter.eventually_atTop.mpr ⟨n, fun m hm => ?_⟩
    simpa [map_pow] using (pow_le_pow_right_of_le_one' hlt.le hm).trans_lt hn

omit [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L] in
/-- In `𝒪[L]`, an element is a unit iff its valuation is `= 1`. -/
theorem isUnit_integer_iff (a : 𝒪[L]) : IsUnit a ↔ valuation L (a : L) = 1 := by
  constructor
  · intro hu
    exact Valuation.Integers.one_of_isUnit (Valuation.integer.integers (valuation L)) hu
  · intro hv
    exact Valuation.Integers.isUnit_of_one' (Valuation.integer.integers (valuation L)) hv

omit [IsUniformAddGroup L] in
/-- In `𝒪[L]`, topologically nilpotent ⟺ non-unit (the topological nilradical is `𝓂[L]`). -/
theorem nilpotent_iff_not_isUnit (a : 𝒪[L]) :
    IsTopologicallyNilpotent a ↔ ¬ IsUnit a := by
  rw [isTopologicallyNilpotent_integer_iff, isUnit_integer_iff]
  exact ⟨fun h => h.ne, fun h => lt_of_le_of_ne a.2 h⟩

/-- The action of `σ ∈ Gal(L/K)` on `F(𝓂[L])` by the underlying Galois action on `𝒪[L]`:
`σ` restricts to the ring automorphism `galoisIntegerEquiv σ` of `𝒪[L]` (`algEquiv_mem_integer`),
which preserves units, hence — by `nilpotent_iff_not_isUnit` — topological nilpotency; so it maps
the point `x` to a point. As `σ` fixes the `𝒪[K]`-coefficients of `F_f` and of every `[a]_f`, this
is an `𝒪[K]`-module automorphism of `M_f(L)`. -/
def pointGaloisSMul (σ : L ≃ₐ[K] L) (x : Point f L) : Point f L :=
  ⟨galoisIntegerEquiv L σ x.val, by
    have hx : ¬ IsUnit x.val := (nilpotent_iff_not_isUnit L x.val).mp x.2
    rw [nilpotent_iff_not_isUnit]
    exact fun hu => hx (by simpa using hu.map (galoisIntegerEquiv L σ).symm)⟩

/-- The Galois action is an action: `(σ * τ) · x = σ · (τ · x)`, since `(σ * τ) y = σ (τ y)`
on `L`. -/
theorem pointGaloisSMul_mul (σ τ : L ≃ₐ[K] L) (x : Point f L) :
    pointGaloisSMul f L (σ * τ) x = pointGaloisSMul f L σ (pointGaloisSMul f L τ x) :=
  Subtype.ext rfl

/-- **The Galois action is `𝒪[K]`-linear**: `σ ([a]_f(x)) = [a]_f(σ x)`.

This is the fact that was missing for Theorem 2(e). `[a]_f(x)` is an infinite sum whose
coefficients lie in `𝒪[K]` and are therefore fixed by `σ`; pushing `σ` through the sum is the
generic `FormalGroupHom.applyPoint_map`, whose hypothesis is the continuity of `σ` on `𝒪[L]`
(`continuous_galoisInteger`). -/
theorem pointGaloisSMul_smul (σ : L ≃ₐ[K] L) (a : 𝒪[K]) (x : Point f L) :
    pointGaloisSMul f L σ (a • x) = a • pointGaloisSMul f L σ x := by
  apply Subtype.ext
  exact ((SMul f f a).applyPoint_map (galoisIntegerAlgHom L σ) (continuous_galoisInteger L σ)
    x (pointGaloisSMul f L σ x) rfl).symm

@[simp]
theorem pointGaloisSMul_zero (σ : L ≃ₐ[K] L) : pointGaloisSMul f L σ (0 : Point f L) = 0 :=
  Subtype.ext (by
    show (galoisIntegerEquiv L σ) ((0 : Point f L).val) = ((0 : Point f L).val)
    simp)

/-- `σ` and `σ⁻¹` undo each other on points. -/
theorem pointGaloisSMul_symm_apply (σ : L ≃ₐ[K] L) (x : Point f L) :
    pointGaloisSMul f L σ (pointGaloisSMul f L σ.symm x) = x :=
  Subtype.ext (Subtype.ext (σ.apply_symm_apply ((x.val : 𝒪[L]) : L)))

@[simp]
theorem coe_pointGaloisSMul (σ : L ≃ₐ[K] L) (x : Point f L) :
    ((pointGaloisSMul f L σ x).val : L) = σ (x.val : L) := rfl

@[simp]
theorem pointGaloisSMul_one (x : Point f L) : pointGaloisSMul f L 1 x = x :=
  Subtype.ext rfl

end Extension

end

end FormalGroup.LubinTate
