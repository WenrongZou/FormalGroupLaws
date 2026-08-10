module

public import FormalGroupLaws.LubinTateTheory.Basic
public import FormalGroupLaws.ForMathlib.ValuationIntegersExtension
public import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

noncomputable section

open ValuativeRel MvPowerSeries Classical Finsupp

section GenericCyclic

variable {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

/-- Two generators of one and the same cyclic module, with a common annihilator `(p^m)` for a
non-unit `p` and `m ≥ 1`, differ by a unit: if `R∙x = R∙y` and `a • x = 0 ↔ p^m ∣ a`, then
`x = c • y` for some unit `c`. (Stated generically, away from `FormalGroup.Point`.) -/
theorem exists_isUnit_smul_eq {p : R} (hp : ¬ IsUnit p) {m : ℕ} (hm : 0 < m) {x y : M}
    (hxy : Submodule.span R {x} = Submodule.span R {y})
    (hx : ∀ a : R, a • x = 0 ↔ p ^ m ∣ a) :
    ∃ c : R, IsUnit c ∧ c • y = x := by
  obtain ⟨c, hc⟩ : ∃ c : R, c • y = x := by
    have hmem : x ∈ Submodule.span R {y} := by
      rw [← hxy]; exact Submodule.mem_span_singleton_self _
    exact Submodule.mem_span_singleton.mp hmem
  obtain ⟨c', hc'⟩ : ∃ c' : R, c' • x = y := by
    have hmem : y ∈ Submodule.span R {x} := by
      rw [hxy]; exact Submodule.mem_span_singleton_self _
    exact Submodule.mem_span_singleton.mp hmem
  have hfix : (c * c' - 1) • x = 0 := by
    rw [sub_smul, one_smul, mul_smul, hc', hc, sub_self]
  obtain ⟨t, ht⟩ : p ∣ c * c' - 1 := dvd_trans (dvd_pow_self _ hm.ne') ((hx _).mp hfix)
  have hccunit : IsUnit (c * c') := by
    have hrw : c * c' = 1 - (-(p * t)) := by rw [sub_neg_eq_add, ← ht]; ring
    rw [hrw]
    refine IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ ?_
    rw [← IsLocalRing.mem_maximalIdeal]
    exact neg_mem (Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).mpr hp))
  exact ⟨c, isUnit_of_mul_isUnit_left hccunit, hc⟩

end GenericCyclic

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
    exact Valuation.Integers.one_of_isUnit (Valuation.integer.integers (valuation L)) hu
  · intro hv
    exact Valuation.Integers.isUnit_of_one' (Valuation.integer.integers (valuation L)) hv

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

omit [FiniteDimensional K L] in
@[simp]
theorem mem_torsion_iff (m : ℕ) (x : Point f L) :
    x ∈ torsion f L m ↔ ((π : 𝒪[K]) ^ m) • x = 0 := Iff.rfl

omit [FiniteDimensional K L] in
theorem torsion_zero : torsion f L 0 = ⊥ := by
  ext x
  rw [mem_torsion_iff]
  simp

omit [FiniteDimensional K L] in
theorem torsion_mono : Monotone (torsion f L) := by
  intro m n hmn x hx
  rw [mem_torsion_iff] at hx ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add, mul_comm, mul_smul, hx]
  exact point_smul_zero f L _

omit [FiniteDimensional K L] in
theorem mem_torsionAll_iff (x : Point f L) :
    x ∈ torsionAll f L ↔ ∃ m, x ∈ torsion f L m :=
  Submodule.mem_iSup_of_directed _ (torsion_mono f L).directed_le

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

/-! ##### From (b) to (c)

Theorem 2(b) only gives, for each `m` separately, *some* isomorphism `Λ_{f,m} ≃ 𝒪[K]/π^m`, with no
compatibility between consecutive levels, so `Λ_f = ⋃ₘ Λ_{f,m}` is not literally a colimit of the
`𝒪[K]/π^m`. What (b) does give is that each `Λ_{f,m}` is cyclic with annihilator exactly `(π^m)`;
from that we build a *compatible* system of generators `λ_m` with `π · λ_{m+1} = λ_m`
(`exists_compatible_generators`), and then `x ↦ (π^m x) · λ_m` realises `K ⧸ 𝒪[K] ≃ Λ_f`. -/

omit [IsUniformAddGroup K] [FiniteDimensional K L] in
/-- Multiplying by a large enough power of `π` clears denominators in `K`. -/
theorem exists_pow_uniformizer_mul_mem (x : K) :
    ∃ (m : ℕ) (a : 𝒪[K]), (a : K) = ((π : 𝒪[K]) : K) ^ m * x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, 0, by simp⟩
  · have hvx : valuation K x ≠ 0 := by simpa using hx
    obtain ⟨m, hm⟩ := exists_pow_lt₀ π.2.val_lt_one (Units.mk0 (valuation K x) hvx)⁻¹
    refine ⟨m, ⟨((π : 𝒪[K]) : K) ^ m * x, ?_⟩, rfl⟩
    rw [Valuation.mem_integer_iff, map_mul, map_pow]
    calc valuation K ((π : 𝒪[K]) : K) ^ m * valuation K x
        ≤ (valuation K x)⁻¹ * valuation K x := by
          gcongr
          simpa using hm.le
      _ = 1 := inv_mul_cancel₀ hvx

/-- Consequence of Theorem 2(b): `Λ_{f,m}` is generated by a single element whose annihilator is
exactly the ideal `(π^m)`. -/
theorem exists_generator_torsion (m : ℕ) :
    ∃ lam : Point f L, torsion f L m = Submodule.span 𝒪[K] {lam} ∧
      ∀ a : 𝒪[K], a • lam = 0 ↔ (π : 𝒪[K]) ^ m ∣ a := by
  obtain ⟨e⟩ := theorem2_torsion_iso f L m
  set ν : torsion f L m := e.symm (Submodule.Quotient.mk 1) with hν
  have hsmul : ∀ a : 𝒪[K], e (a • ν) = Submodule.Quotient.mk a := by
    intro a
    rw [map_smul, hν, LinearEquiv.apply_symm_apply, ← Submodule.Quotient.mk_smul,
      smul_eq_mul, mul_one]
  refine ⟨(ν : Point f L), ?_, ?_⟩
  · have htop : (⊤ : Submodule 𝒪[K] (torsion f L m)) = Submodule.span 𝒪[K] {ν} := by
      refine le_antisymm (fun y _ => ?_) le_top
      obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (e y)
      have hy : y = b • ν := by
        apply e.injective
        rw [hsmul, hb]
      rw [hy]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hmap := congrArg (Submodule.map (torsion f L m).subtype) htop
    rw [Submodule.map_subtype_top, Submodule.map_span] at hmap
    simpa using hmap
  · intro a
    rw [show a • ((ν : Point f L)) = ((a • ν : torsion f L m) : Point f L) from rfl,
      Submodule.coe_eq_zero, ← e.map_eq_zero_iff, hsmul, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton]

omit [FiniteDimensional K L] in
/-- If `μ` generates `Λ_{f,m+1}` with annihilator exactly `(π^{m+1})`, then `π • μ` generates
`Λ_{f,m}` with annihilator exactly `(π^m)`. -/
theorem generator_torsion_succ {m : ℕ} {μ : Point f L}
    (hspan : torsion f L (m + 1) = Submodule.span 𝒪[K] {μ})
    (hann : ∀ a : 𝒪[K], a • μ = 0 ↔ (π : 𝒪[K]) ^ (m + 1) ∣ a) :
    torsion f L m = Submodule.span 𝒪[K] {(π : 𝒪[K]) • μ} ∧
      ∀ a : 𝒪[K], a • ((π : 𝒪[K]) • μ) = 0 ↔ (π : 𝒪[K]) ^ m ∣ a := by
  have hπ0 : (π : 𝒪[K]) ≠ 0 := by
    intro h
    exact π.ne_zero (congrArg (Subtype.val) h)
  have hann' : ∀ a : 𝒪[K], a • ((π : 𝒪[K]) • μ) = 0 ↔ (π : 𝒪[K]) ^ m ∣ a := by
    intro a
    rw [smul_smul, hann, pow_succ, mul_comm a (π : 𝒪[K]), mul_comm ((π : 𝒪[K]) ^ m) (π : 𝒪[K]),
      mul_dvd_mul_iff_left hπ0]
  refine ⟨le_antisymm (fun x hx => ?_) ?_, hann'⟩
  · rw [mem_torsion_iff] at hx
    have hx1 : x ∈ torsion f L (m + 1) := torsion_mono f L (Nat.le_succ m) hx
    rw [hspan, Submodule.mem_span_singleton] at hx1
    obtain ⟨a, rfl⟩ := hx1
    rw [smul_smul] at hx
    have hdvd := (hann _).mp hx
    obtain ⟨b, hb⟩ : (π : 𝒪[K]) ∣ a := by
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨c, mul_left_cancel₀ (pow_ne_zero m hπ0) ?_⟩
      rw [hc, pow_succ]
      ring
    rw [hb, Submodule.mem_span_singleton]
    exact ⟨b, by rw [smul_smul, mul_comm]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_torsion_iff]
    exact (hann' _).mpr dvd_rfl

/-- A compatible system of generators `λ_m` of the torsion modules `Λ_{f,m}`, with
`π · λ_{m+1} = λ_m`. This is what upgrades the level-by-level Theorem 2(b) into a statement about
`Λ_f = ⋃ₘ Λ_{f,m}`. -/
theorem exists_compatible_generators :
    ∃ lam : ℕ → Point f L,
      (∀ m, torsion f L m = Submodule.span 𝒪[K] {lam m}) ∧
      (∀ m (a : 𝒪[K]), a • lam m = 0 ↔ (π : 𝒪[K]) ^ m ∣ a) ∧
      (∀ m, (π : 𝒪[K]) • lam (m + 1) = lam m) := by
  classical
  set Q : ℕ → Point f L → Prop := fun m x =>
    torsion f L m = Submodule.span 𝒪[K] {x} ∧ ∀ a : 𝒪[K], a • x = 0 ↔ (π : 𝒪[K]) ^ m ∣ a
    with hQdef
  have hQ0 : Q 0 0 :=
    ⟨by rw [torsion_zero]; simp, fun a => by rw [point_smul_zero]; simp⟩
  have step : ∀ (m : ℕ) (x : Point f L), Q m x → ∃ y, Q (m + 1) y ∧ (π : 𝒪[K]) • y = x := by
    intro m x hx
    obtain ⟨μ, hμspan, hμann⟩ := exists_generator_torsion f L (m + 1)
    obtain ⟨hspan', hann'⟩ := generator_torsion_succ f L hμspan hμann
    -- `x` and `π • μ` both generate `Λ_{f,m}`, hence differ by a unit of `𝒪[K]`.
    have hunit : ∃ c : 𝒪[K], IsUnit c ∧ c • ((π : 𝒪[K]) • μ) = x := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have e1 : Submodule.span 𝒪[K] {x} = ⊥ := by rw [← hx.1, torsion_zero]
        have e2 : Submodule.span 𝒪[K] {(π : 𝒪[K]) • μ} = ⊥ := by rw [← hspan', torsion_zero]
        have h1 : x = 0 := by simpa using e1
        have h2 : (π : 𝒪[K]) • μ = 0 := by simpa using e2
        exact ⟨1, isUnit_one, by rw [h1, h2, point_smul_zero]⟩
      · refine exists_isUnit_smul_eq (M := Point f L) π.2.not_isUnit hm ?_ ?_
        · exact hx.1.symm.trans hspan'
        · exact hx.2
    obtain ⟨c, hcunit, hc⟩ := hunit
    refine ⟨c • μ, ⟨?_, ?_⟩, ?_⟩
    · rw [hμspan, Submodule.span_singleton_smul_eq hcunit]
    · intro a
      rw [smul_smul, hμann, hcunit.dvd_mul_right]
    · rw [smul_smul, mul_comm, ← smul_smul, hc]
  choose g hg1 hg2 using step
  set u : ∀ m, {x : Point f L // Q m x} := fun m =>
    Nat.rec (motive := fun m => {x : Point f L // Q m x}) ⟨0, hQ0⟩
      (fun n ih => ⟨g n ih.1 ih.2, hg1 n ih.1 ih.2⟩) m with hu
  exact ⟨fun m => (u m).1, fun m => (u m).2.1, fun m a => (u m).2.2 a,
    fun m => hg2 m (u m).1 (u m).2⟩

/-- **Theorem 2(c)**: the full torsion `Λ_f ≅ k/A = K/𝒪[K]` as `𝒪[K]`-modules.

Proof: pick a compatible system of generators `λ_m` of `Λ_{f,m}` (`exists_compatible_generators`,
which is where Theorem 2(b) enters). Then `Ψ : K →ₗ[𝒪[K]] M_f(L)`, `Ψ x = (π^m x) · λ_m` for any
`m` with `π^m x ∈ 𝒪[K]`, is a well-defined `𝒪[K]`-linear map with `ker Ψ = 𝒪[K]` and
`range Ψ = Λ_f`, so `K ⧸ 𝒪[K] ≃ Λ_f`. -/
theorem theorem2_torsionAll_iso :
    Nonempty (torsionAll f L ≃ₗ[𝒪[K]] K ⧸ LinearMap.range (Algebra.linearMap 𝒪[K] K)) := by
  obtain ⟨lam, hspan, hann, hcompat⟩ := exists_compatible_generators f L
  have hπK : ((π : 𝒪[K]) : K) ≠ 0 := π.ne_zero
  have halg : ∀ r : 𝒪[K], (Algebra.linearMap 𝒪[K] K) r = (r : K) := fun _ => rfl
  have halg' : ∀ r : 𝒪[K], algebraMap 𝒪[K] K r = (r : K) := fun _ => rfl
  have hlam0 : lam 0 = 0 := by
    have h : Submodule.span 𝒪[K] {lam 0} = ⊥ := by rw [← hspan 0, torsion_zero]
    simpa using h
  have hpow : ∀ m k : ℕ, ((π : 𝒪[K]) ^ k) • lam (m + k) = lam m := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      have hidx : m + (k + 1) = (m + k) + 1 := rfl
      rw [pow_succ, mul_smul, hidx, hcompat, ih]
  choose d b hb using fun x : K => exists_pow_uniformizer_mul_mem (π := π) x
  -- `b x • lam (d x)` does not depend on the chosen denominator-clearing exponent.
  have key : ∀ (m : ℕ) (c : 𝒪[K]) (x : K), (c : K) = ((π : 𝒪[K]) : K) ^ m * x →
      b x • lam (d x) = c • lam m := by
    intro m c x hcx
    rcases le_total m (d x) with h | h
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      have hbc : b x = c * (π : 𝒪[K]) ^ k := by
        apply Subtype.ext
        push_cast
        rw [hb x, hcx, hk]
        ring
      rw [hbc, hk, mul_smul, hpow]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      have hcb : c = b x * (π : 𝒪[K]) ^ k := by
        apply Subtype.ext
        push_cast
        rw [hcx, hb x, hk]
        ring
      rw [hcb, hk, mul_smul, hpow]
  have hadd : ∀ x y : K, b (x + y) • lam (d (x + y)) = b x • lam (d x) + b y • lam (d y) := by
    intro x y
    have h1 : (((π : 𝒪[K]) ^ (d y) * b x + (π : 𝒪[K]) ^ (d x) * b y : 𝒪[K]) : K)
        = ((π : 𝒪[K]) : K) ^ (d x + d y) * (x + y) := by
      push_cast [hb x, hb y]
      ring
    have e1 : (((π : 𝒪[K]) ^ (d y) * b x) • lam (d x + d y)) = b x • lam (d x) := by
      rw [mul_comm, mul_smul, hpow]
    have e2 : (((π : 𝒪[K]) ^ (d x) * b y) • lam (d x + d y)) = b y • lam (d y) := by
      rw [mul_comm, mul_smul, Nat.add_comm (d x) (d y), hpow]
    rw [key _ _ _ h1, add_smul, e1, e2]
  have hsmulmap : ∀ (r : 𝒪[K]) (x : K), b (r • x) • lam (d (r • x)) = r • (b x • lam (d x)) := by
    intro r x
    have h1 : ((r * b x : 𝒪[K]) : K) = ((π : 𝒪[K]) : K) ^ (d x) * (r • x) := by
      rw [Algebra.smul_def, halg']
      push_cast [hb x]
      ring
    rw [key _ _ _ h1, mul_smul]
  set Ψ : K →ₗ[𝒪[K]] Point f L :=
    { toFun := fun x => b x • lam (d x)
      map_add' := hadd
      map_smul' := hsmulmap } with hΨ
  have hΨapply : ∀ x : K, Ψ x = b x • lam (d x) := fun _ => rfl
  have hker : LinearMap.ker Ψ = LinearMap.range (Algebra.linearMap 𝒪[K] K) := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, hΨapply]
    constructor
    · intro h
      obtain ⟨t, ht⟩ := (hann (d x) (b x)).mp h
      refine ⟨t, ?_⟩
      have h2 : ((π : 𝒪[K]) : K) ^ (d x) * (t : K) = ((π : 𝒪[K]) : K) ^ (d x) * x := by
        rw [← hb x, ht]
        push_cast
        ring
      rw [halg]
      exact mul_left_cancel₀ (pow_ne_zero _ hπK) h2
    · rintro ⟨t, rfl⟩
      have h1 : ((t : 𝒪[K]) : K) = ((π : 𝒪[K]) : K) ^ 0 * (Algebra.linearMap 𝒪[K] K t) := by
        rw [halg]
        simp
      rw [key 0 t _ h1, hlam0, point_smul_zero]
  have hrange : LinearMap.range Ψ = torsionAll f L := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [mem_torsionAll_iff]
      refine ⟨d x, ?_⟩
      rw [hΨapply, hspan (d x)]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · intro z hz
      rw [mem_torsionAll_iff] at hz
      obtain ⟨m, hm⟩ := hz
      rw [hspan m, Submodule.mem_span_singleton] at hm
      obtain ⟨c, rfl⟩ := hm
      refine ⟨(c : K) / ((π : 𝒪[K]) : K) ^ m, ?_⟩
      rw [hΨapply]
      exact key m c _ (by field_simp)
  have e1 : (K ⧸ LinearMap.range (Algebra.linearMap 𝒪[K] K)) ≃ₗ[𝒪[K]] (K ⧸ LinearMap.ker Ψ) :=
    Submodule.quotEquivOfEq _ _ hker.symm
  have e2 : (K ⧸ LinearMap.ker Ψ) ≃ₗ[𝒪[K]] LinearMap.range Ψ := Ψ.quotKerEquivRange
  have e3 : (LinearMap.range Ψ : Submodule 𝒪[K] (Point f L)) ≃ₗ[𝒪[K]] torsionAll f L :=
    LinearEquiv.ofEq _ _ hrange
  exact ⟨(e1.trans (e2.trans e3)).symm⟩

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
