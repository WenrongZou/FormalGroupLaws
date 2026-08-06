module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Valuation.Integral
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import FormalGroupLaws.ForMathlib.LocalFieldNormed

/-!
# The ring of integers of an extension of local fields is the integral closure of the base

Let `K ⊆ L` be nonarchimedean local fields with `L / K` finite, and let `𝒪[K]`, `𝒪[L]` be their
rings of integers. This file proves (sorry-free) that `𝒪[L]` is the **integral closure** of `𝒪[K]`
in `L`, hence integral over `𝒪[K]`, and — for a separable extension — a finite `𝒪[K]`-module.

* `ValuativeRel.mem_integer_of_isIntegral` — the *easy* inclusion `integralClosure 𝒪[K] L ⊆ 𝒪[L]`:
  an element of `L` integral over `𝒪[K]` has valuation `≤ 1`. Holds for any valued extension.
* `ValuativeRel.minpoly_coeff_mem_integer` — the arithmetic core: for `x ∈ 𝒪[L]`, `minpoly K x`
  has all coefficients in `𝒪[K]`.
* `ValuativeRel.isIntegral_of_mem_integer` — the *hard* inclusion `𝒪[L] ⊆ integralClosure 𝒪[K] L`.
* `ValuativeRel.instIsIntegralClosure_integer : IsIntegralClosure 𝒪[L] 𝒪[K] L`,
  `instIsIntegral_integer : Algebra.IsIntegral 𝒪[K] 𝒪[L]`, and (for separable `L/K`)
  `instFinite_integer : Module.Finite 𝒪[K] 𝒪[L]`.

## The proof of `minpoly_coeff_mem_integer` (uniqueness of the valuation extension)

Over a non-complete base the statement is false (a prime that splits in `L` gives an element with
valuation `≤ 1` at one place but `> 1` at another). Completeness enters through the **spectral
norm**: give `K` the `NormedField` induced from `L` along `algebraMap K L` (so `‖a‖_K = ‖a‖_L`),
making `‖·‖_L` a power-multiplicative `K`-algebra norm; by `spectralNorm_unique` over the complete
base, `‖·‖_L = spectralNorm K L`; then `x ∈ 𝒪[L] ⟹ ‖x‖_L ≤ 1 ⟹ spectralValue (minpoly K x) ≤ 1`,
and `spectralValue_le_one_iff` bounds the coefficients.

The `CompleteSpace` needed for `spectralNorm_unique` (for the induced norm on `K`) comes for free
from `LocalField.Basic`, because `algebraMap K L` is a **uniform embedding** of the ambient
valuative topologies — the induced uniformity equals the ambient one. That embedding
(`isUniformInducing_algebraMap`, via `comap_nhds_zero_algebraMap`) is proved from the valuation
extension `Valuation.IsEquiv.lt_iff_lt` matching the valuation balls (the ramification direction
uses a power of a uniformizer).

The `ValuativeRel`-native `NormedField` on a local field is set up in
`FormalGroupLaws.ForMathlib.LocalFieldNormed` (built from `valuation K`, never `Valued.v`). -/

@[expose] public section

set_option linter.unusedSectionVars false

open ValuativeRel

namespace ValuativeRel

variable {K L : Type*} [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsNonarchimedeanLocalField K]
  [Field L] [Algebra K L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
  [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
  [(valuation K).HasExtension (valuation L)]

/-- **Easy inclusion** `integralClosure 𝒪[K] L ⊆ 𝒪[L]`: an element of `L` integral over `𝒪[K]`
has valuation `≤ 1`, since `𝒪[L]` is integrally closed in `L` and contains `𝒪[K]`. -/
theorem mem_integer_of_isIntegral {x : L} (h : IsIntegral 𝒪[K] x) : x ∈ 𝒪[L] :=
  (Valuation.integer.integers (valuation L)).mem_of_integral h.tower_top

open Filter Topology in
/-- `algebraMap K L` pulls back the neighborhoods of `0` in `L` to those in `K` — the valuative
topology on `K` is the one induced from `L`. (Uses the extension `Valuation.IsEquiv` to match the
valuation balls; the ramification direction needs a small power of a uniformizer.) -/
theorem comap_nhds_zero_algebraMap :
    Filter.comap (algebraMap K L) (𝓝 (0 : L)) = 𝓝 (0 : K) := by
  have he : (valuation K).IsEquiv ((valuation L).comap (algebraMap K L)) :=
    (‹(valuation K).HasExtension (valuation L)›).val_isEquiv_comap
  have hlt : ∀ a z : K, valuation L (algebraMap K L a) < valuation L (algebraMap K L z)
      ↔ valuation K a < valuation K z := fun a z => (he.lt_iff_lt).symm
  have hbLc := (IsValuativeTopology.hasBasis_nhds_zero L).comap (algebraMap K L)
  have hbK := IsValuativeTopology.hasBasis_nhds_zero K
  apply le_antisymm
  · rw [hbLc.le_basis_iff hbK]
    intro γ _
    obtain ⟨z, hz⟩ := ValuativeRel.valuation_surjective (γ : ValueGroupWithZero K)
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz; exact γ.ne_zero hz.symm
    refine ⟨Units.mk0 (valuation L (algebraMap K L z)) (by
      simp only [ne_eq, map_eq_zero]; exact fun h => hz0 (by simpa using h)), trivial, ?_⟩
    intro a ha
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at ha ⊢
    rw [Units.val_mk0] at ha
    rw [← hz]; exact (hlt a z).mp ha
  · rw [hbK.le_basis_iff hbLc]
    intro δ _
    obtain ⟨γv, hγ0, hγ1⟩ := ValuativeRel.IsNontrivial.exists_lt_one (R := K)
    obtain ⟨p, hp⟩ := ValuativeRel.valuation_surjective γv
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp; exact (ne_of_lt hγ0) hp
    have hlt1 : valuation K p < 1 := by rw [hp]; exact hγ1
    have hp1 : valuation L (algebraMap K L p) < 1 := by
      have h := (he.lt_one_iff_lt_one).mp hlt1
      rwa [Valuation.comap_apply] at h
    obtain ⟨n, hn⟩ := exists_pow_lt₀ hp1 δ
    have hpn0 : p ^ n ≠ 0 := pow_ne_zero n hp0
    refine ⟨Units.mk0 (valuation K (p ^ n)) (by simp only [ne_eq, map_eq_zero]; exact hpn0),
      trivial, ?_⟩
    intro a ha
    simp only [Set.mem_setOf_eq, Units.val_mk0] at ha
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    calc valuation L (algebraMap K L a)
        < valuation L (algebraMap K L (p ^ n)) := (hlt a (p ^ n)).mpr ha
      _ = valuation L (algebraMap K L p) ^ n := by rw [map_pow, map_pow]
      _ < δ := hn

open Filter Topology in
/-- `algebraMap K L` is a uniform embedding (of the ambient valuative uniformities). -/
theorem isUniformInducing_algebraMap : IsUniformInducing (algebraMap K L) := by
  rw [isUniformInducing_iff_uniformSpace]
  refine UniformSpace.ext ?_
  show comap (Prod.map (algebraMap K L) (algebraMap K L)) (uniformity L) = uniformity K
  rw [uniformity_eq_comap_nhds_zero K, uniformity_eq_comap_nhds_zero L, Filter.comap_comap]
  rw [show ((fun p : L × L => p.2 - p.1) ∘ Prod.map (algebraMap K L) (algebraMap K L))
      = ((algebraMap K L) ∘ (fun p : K × K => p.2 - p.1)) from by ext p; simp [map_sub]]
  rw [← Filter.comap_comap, comap_nhds_zero_algebraMap]

/-- The image of `algebraMap K L` is complete (`K` is complete, uniformly embedded in `L`). -/
theorem isComplete_range_algebraMap : IsComplete (Set.range (algebraMap K L)) :=
  (completeSpace_iff_isComplete_range isUniformInducing_algebraMap).mp inferInstance

variable [FiniteDimensional K L]

/-- **Crux.** The minimal polynomial over `K` of an element `x ∈ 𝒪[L]` has all its coefficients in
`𝒪[K]`. Proof via the spectral norm: give `K` the norm induced from `L` along `algebraMap K L`
(`NormedField.induced`, so `‖a‖_K = ‖algebraMap K L a‖_L` and `L` becomes a normed `K`-algebra with
`‖·‖_L` a power-multiplicative `AlgebraNorm K L`); by `spectralNorm_unique` (over the complete base
`K`), `‖·‖_L = spectralNorm K L`; then `x ∈ 𝒪[L] ⟹ ‖x‖_L ≤ 1 ⟹ spectralValue (minpoly K x) ≤ 1`,
and `spectralValue_le_one_iff` gives `‖(minpoly K x).coeff i‖_K ≤ 1`, i.e. (transporting along the
valuation extension) `(minpoly K x).coeff i ∈ 𝒪[K]`.

The `CompleteSpace K` required by `spectralNorm_unique` (for the induced norm) is the ambient
local-field completeness: the induced uniformity on `K` equals the ambient valuative one because
`algebraMap K L` is a uniform embedding (`isUniformInducing_algebraMap`), so
`ntnf.toUniformSpace = ‹UniformSpace K›` and `CompleteSpace K` is the free `LocalField.Basic`
instance. The `NontriviallyNormedField` and `IsUltrametricDist` structures on the induced norm are
also discharged here. -/
theorem minpoly_coeff_mem_integer {x : L} (h : x ∈ 𝒪[L]) (i : ℕ) :
    (minpoly K x).coeff i ∈ 𝒪[K] := by
  letI normL : NormedField L := ValuativeRel.normedField
  -- the induced norm on `K`: `‖a‖_K = ‖algebraMap K L a‖_L`
  letI nfK : NormedField K := NormedField.induced K L (algebraMap K L) (algebraMap K L).injective
  have hnormK : ∀ a : K, ‖a‖ = ‖algebraMap K L a‖ := fun _ => rfl
  haveI : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun a b => by
      rw [hnormK, hnormK, hnormK, map_add]; exact (valuation L).norm_add_le _ _
  have hequiv := (‹(valuation K).HasExtension (valuation L)›).val_isEquiv_comap
  letI ntnf : NontriviallyNormedField K :=
    { nfK with
      non_trivial := by
        obtain ⟨γ, hγ0, hγ1⟩ := ValuativeRel.IsNontrivial.exists_lt_one (R := K)
        obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective γ
        refine ⟨x⁻¹, lt_of_not_ge fun hle => ?_⟩
        rw [hnormK] at hle
        have hv : valuation L (algebraMap K L x⁻¹) ≤ 1 := (norm_le_one_iff_val (K := L)).mp hle
        have hiff := hequiv x⁻¹ 1
        simp only [map_one, Valuation.comap_apply] at hiff
        have hvk : valuation K x⁻¹ ≤ 1 := hiff.mpr hv
        rw [map_inv₀, hx, inv_le_one₀ hγ0] at hvk
        exact absurd hvk (not_le.mpr hγ1) }
  haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  -- `‖·‖_L` as a power-multiplicative `K`-algebra norm (using the induced K-norm `‖a‖_K = ‖algMap a‖_L`)
  let f : AlgebraNorm K L :=
    { toFun := norm
      map_zero' := norm_zero
      add_le' := norm_add_le
      mul_le' := norm_mul_le
      smul' := fun a y => by
        have hc : ‖a‖ = ‖algebraMap K L a‖ := rfl
        rw [Algebra.smul_def, norm_mul, hc]
      neg' := norm_neg
      eq_zero_of_map_eq_zero' := fun y hy => norm_eq_zero.mp hy }
  have hf_pm : IsPowMul f := fun y n _ => by show ‖y ^ n‖ = ‖y‖ ^ n; exact norm_pow y n
  haveI : @CompleteSpace K ntnf.toUniformSpace := by
    have huni : ntnf.toUniformSpace = (inferInstance : UniformSpace K) :=
      isUniformInducing_algebraMap.comap_uniformSpace
    rw [huni]; infer_instance
  have huniq : f = spectralAlgNorm K L := spectralNorm_unique hf_pm
  have hEq : (f : L → ℝ) = spectralNorm K L := by rw [huniq]; rfl
  have hx1 : ‖x‖ ≤ 1 := (norm_le_one_iff_val (K := L)).mpr h
  have hspec1 : spectralNorm K L x ≤ 1 := by rw [← congrFun hEq x]; exact hx1
  have hcoeff : ‖(minpoly K x).coeff i‖ ≤ 1 := by
    have hmono : (minpoly K x).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
    rw [show spectralNorm K L x = spectralValue (minpoly K x) from rfl] at hspec1
    exact (spectralValue_le_one_iff hmono).mp hspec1 i
  have hL1 : valuation L (algebraMap K L ((minpoly K x).coeff i)) ≤ 1 :=
    (norm_le_one_iff_val (K := L) (x := algebraMap K L ((minpoly K x).coeff i))).mp hcoeff
  have hequiv := (‹(valuation K).HasExtension (valuation L)›).val_isEquiv_comap
  have hiff := hequiv ((minpoly K x).coeff i) 1
  simp only [map_one, Valuation.comap_apply] at hiff
  exact hiff.mpr hL1

/-- **Hard inclusion** `𝒪[L] ⊆ integralClosure 𝒪[K] L`: every element of `𝒪[L]` is integral over
`𝒪[K]`. Proved from `minpoly_coeff_mem_integer`: the minimal polynomial `minpoly K x` (monic, kills
`x`) has coefficients in `𝒪[K]`, so it lifts to a monic polynomial over `𝒪[K]` that still kills
`x`, witnessing integrality. -/
theorem isIntegral_of_mem_integer {x : L} (h : x ∈ 𝒪[L]) : IsIntegral 𝒪[K] x := by
  have hxK : IsIntegral K x := Algebra.IsIntegral.isIntegral (R := K) x
  have hcoeffs : (↑(minpoly K x).coeffs : Set K) ⊆ (𝒪[K] : Subring K) := by
    intro c hc
    rw [Finset.mem_coe, Polynomial.mem_coeffs_iff] at hc
    obtain ⟨i, -, rfl⟩ := hc
    exact minpoly_coeff_mem_integer h i
  refine ⟨(minpoly K x).toSubring 𝒪[K] hcoeffs, ?_, ?_⟩
  · rw [Polynomial.monic_toSubring]
    exact minpoly.monic hxK
  · have hmap : ((minpoly K x).toSubring 𝒪[K] hcoeffs).map (algebraMap 𝒪[K] K) = minpoly K x :=
      Polynomial.map_toSubring _ _ _
    rw [IsScalarTower.algebraMap_eq 𝒪[K] K L, ← Polynomial.eval₂_map, hmap]
    exact minpoly.aeval K x

/-- `𝒪[L]` is the **integral closure** of `𝒪[K]` in `L`. -/
instance instIsIntegralClosure_integer : IsIntegralClosure 𝒪[L] 𝒪[K] L where
  algebraMap_injective := FaithfulSMul.algebraMap_injective 𝒪[L] L
  isIntegral_iff {x} := ⟨fun h => ⟨⟨x, mem_integer_of_isIntegral h⟩, rfl⟩,
    by rintro ⟨y, rfl⟩; exact isIntegral_of_mem_integer y.2⟩

/-- `𝒪[L]` is **integral** over `𝒪[K]`. -/
instance instIsIntegral_integer : Algebra.IsIntegral 𝒪[K] 𝒪[L] :=
  IsIntegralClosure.isIntegral_algebra 𝒪[K] L

/-- For a finite separable extension `L / K`, `𝒪[L]` is a **finite** `𝒪[K]`-module. Derived from
the finiteness of the integral closure of the Noetherian integrally closed DVR `𝒪[K]`. -/
instance instFinite_integer [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Module.Finite 𝒪[K] 𝒪[L] :=
  IsIntegralClosure.finite (A := 𝒪[K]) (K := K) (L := L) (C := 𝒪[L])

end ValuativeRel
