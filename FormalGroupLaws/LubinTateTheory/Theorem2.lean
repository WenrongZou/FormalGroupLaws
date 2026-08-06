module

public import FormalGroupLaws.LubinTateTheory.Basic
public import FormalGroupLaws.ForMathlib.ValuationIntegersExtension
public import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

noncomputable section

open ValuativeRel MvPowerSeries Classical Finsupp

namespace FormalGroup.LubinTate

section

variable {K σ : Type*} [Field K] [ValuativeRel K]
  [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]

variable {π : (valuation K).Uniformizer} (f : 𝓕 π)

/-! ### Theorem 2 of Lubin–Tate 1965 over an extension `L / K`

The `𝒪[K]`-module structure `M_f(L) = F(𝓂[L])` (equations (12)(13)) is set up in
`FormalGroupLaws.LubinTateTheory.Basic`. Here we add the `Gal(L / K)`-action, the Lubin–Tate
torsion submodules, and the statement of **Theorem 2**, parts (a)–(f). Everything below is
scaffolding (`sorry`), to be completed against the reference. -/

section Extension

variable (L : Type*) [Field L] [Algebra K L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
  [IsNonarchimedeanLocalField L] [ValuativeExtension K L] [FiniteDimensional K L]

/-- A `K`-algebra automorphism `σ` of `L` maps `𝒪[L]` into itself: `x ∈ 𝒪[L]` is integral over
`𝒪[K]` (`instIsIntegral_integer`); `σ` fixes `𝒪[K]`, so `σ x` is integral over `𝒪[K]` too; and
`𝒪[L]`, being integrally closed in `L`, contains every such element. -/
theorem algEquiv_mem_integer (σ : L ≃ₐ[K] L) (x : 𝒪[L]) : σ (x : L) ∈ 𝒪[L] := by
  have h1 : IsIntegral 𝒪[K] (x : L) := by
    simpa using (Algebra.IsIntegral.isIntegral (R := 𝒪[K]) x).map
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
    simp only [Set.mem_setOf_eq, map_pow, Units.val_one] at hm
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

/-- In `𝒪[L]`, an element is a unit iff its valuation is `= 1`. -/
theorem isUnit_integer_iff (a : 𝒪[L]) : IsUnit a ↔ valuation L (a : L) = 1 := by
  constructor
  · intro hu
    simpa using Valuation.Integers.one_of_isUnit (Valuation.integer.integers (valuation L)) hu
  · intro hv
    exact Valuation.Integers.isUnit_of_one' (Valuation.integer.integers (valuation L))
      (by simpa using hv)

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

end FormalGroup.LubinTate
