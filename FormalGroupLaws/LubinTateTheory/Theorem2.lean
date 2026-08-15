module

public import FormalGroupLaws.LubinTateTheory.Basic
public import FormalGroupLaws.ForMathlib.ValuationIntegersExtension
public import Mathlib.RingTheory.Valuation.Integral

public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Norm.Basic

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

variable (π) in
/-- The **standard Lubin–Tate series** `f(X) = πX + X^q`, the concrete *polynomial* member of
`𝓕 π` used throughout the reference — it is what makes `f^{(n)}(X)/f^{(n-1)}(X)` a polynomial, and
hence the Eisenstein argument of Theorem 2.2.7 possible. A general `f : 𝓕 π` is only a power
series. Its existence also shows `𝓕 π` is nonempty, so the theory is not vacuous. -/
def standardSeries : 𝓕 π where
  toPowerSeries := PowerSeries.C π.val * PowerSeries.X + PowerSeries.X ^ (Fintype.card 𝓀[K])
  trunc_two := by
    have hq : 2 ≤ Fintype.card 𝓀[K] := Fintype.one_lt_card
    ext n
    rw [PowerSeries.coeff_trunc]
    by_cases hn : n < 2
    · rw [if_pos hn, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        if_neg (by omega), _root_.add_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      rcases n with _ | _ | n
      · simp
      · simp
      · omega
    · rw [if_neg hn, Polynomial.coeff_C_mul, Polynomial.coeff_X, if_neg (by omega), mul_zero]
  mod_pi := by
    rw [SModEq.sub_mem]
    have hsub : PowerSeries.C π.val * PowerSeries.X + PowerSeries.X ^ (Fintype.card 𝓀[K])
        - PowerSeries.X ^ (Fintype.card 𝓀[K]) = PowerSeries.C π.val * PowerSeries.X := by ring
    rw [hsub]
    exact Ideal.mul_mem_right _ _
      (Ideal.mem_map_of_mem _ π.valuation_gt_one.not_isUnit)

instance : Nonempty (𝓕 π) := ⟨standardSeries π⟩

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

/-- The set of coordinates in `L` of the torsion points `Λ_f`. -/
def torsionCoords : Set L := {y : L | ∃ x ∈ torsionAll f L, (x.val : L) = y}

/-- **`L` is the Lubin–Tate field `L_π = k(Λ_f)`**: it is generated over `K` by the coordinates of
the torsion points.

Without this, `L` is merely *some* finite extension of `K`, and the reciprocity statements of
Theorem 2(d)–(f) are false: for `L = K` the Galois group is trivial while `A^×` is not, so
`galoisUnit` cannot be bijective. Every statement below that compares Galois elements through
their action on `Λ_f` needs `L` to be generated by that torsion. -/
class IsLubinTateField : Prop where
  /-- The torsion coordinates generate `L` over `K`. -/
  adjoin_torsionCoords_eq_top : Algebra.adjoin K (torsionCoords f L) = ⊤

@[simp]
theorem coe_pointGaloisSMul (σ : L ≃ₐ[K] L) (x : Point f L) :
    ((pointGaloisSMul f L σ x).val : L) = σ (x.val : L) := rfl

/-- **Faithfulness of the Galois action on `Λ_f`.** Two automorphisms acting identically on the
torsion agree on a generating set of `L`, hence are equal. This is the hypothesis that had to be
assumed before `IsLubinTateField` was available. -/
theorem eq_of_pointGaloisSMul_eq [IsLubinTateField f L] {σ τ : L ≃ₐ[K] L}
    (h : ∀ x ∈ torsionAll f L, pointGaloisSMul f L σ x = pointGaloisSMul f L τ x) : σ = τ := by
  have hAlg : (σ : L →ₐ[K] L) = (τ : L →ₐ[K] L) :=
    AlgHom.ext_of_adjoin_eq_top (IsLubinTateField.adjoin_torsionCoords_eq_top (f := f) (L := L))
      (by rintro y ⟨x, hx, rfl⟩; exact congrArg (fun p : Point f L => (p.val : L)) (h x hx))
  exact AlgEquiv.ext fun y => AlgHom.congr_fun hAlg y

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

/-! #### Theorem 2(d), (e): the Galois action as a unit

Following the pattern of the constructive lemma: rather than assert `∃!`, we take the *existence*
half as the input, name the resulting unit `galoisUnit σ`, and then **prove** that anything with
the same property equals it. The `∃!` form is recovered as a corollary. -/

/-- **Theorem 2(d)**, existence half: `σ ∈ Gal(L/K)` acts on the torsion `Λ_f` as some unit
`u ∈ A^×`, i.e. `τ·λ = [u]_f(λ) = u · λ` for all `λ ∈ Λ_f`. -/
theorem exists_galoisUnit (σ : L ≃ₐ[K] L) :
    ∃ u : (𝒪[K])ˣ, ∀ x ∈ torsionAll f L, pointGaloisSMul f L σ x = (u : 𝒪[K]) • x := sorry

/-- **The unit by which `σ` acts on `Λ_f`**, named rather than left inside an existential. -/
noncomputable def galoisUnit (σ : L ≃ₐ[K] L) : (𝒪[K])ˣ := (exists_galoisUnit f L σ).choose

theorem galoisUnit_spec (σ : L ≃ₐ[K] L) :
    ∀ x ∈ torsionAll f L, pointGaloisSMul f L σ x = (galoisUnit f L σ : 𝒪[K]) • x :=
  (exists_galoisUnit f L σ).choose_spec

omit [FiniteDimensional K L] in
/-- `𝒪[K]` is `π`-adically separated: only `0` is divisible by every power of `π`. This is the
Krull intersection theorem `⨅ₘ 𝓂[K]^m = ⊥` for the Noetherian local ring `𝒪[K]`. -/
theorem eq_zero_of_forall_pow_dvd {c : 𝒪[K]} (h : ∀ m : ℕ, (π : 𝒪[K]) ^ m ∣ c) : c = 0 := by
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing (𝓂[K] : Ideal 𝒪[K])
    (IsLocalRing.maximalIdeal.isMaximal 𝒪[K]).ne_top
  have hmem : c ∈ ⨅ m : ℕ, (𝓂[K] : Ideal 𝒪[K]) ^ m :=
    Submodule.mem_iInf _ |>.mpr fun m => by
      rw [maximalIdeal_eq_span π, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact h m
  rw [hbot] at hmem
  rwa [Ideal.mem_bot] at hmem

/-- **The `𝒪[K]`-action on `Λ_f` is faithful**: two scalars agreeing on all torsion are equal.
Each `Λ_{f,m}` has a generator annihilated exactly by `(π^m)`, so a scalar difference killing all
of `Λ_f` is divisible by every `π^m`, hence zero. -/
theorem eq_of_smul_torsion_eq {a b : 𝒪[K]}
    (h : ∀ x ∈ torsionAll f L, a • x = b • x) : a = b := by
  refine sub_eq_zero.mp (eq_zero_of_forall_pow_dvd (π := π) fun m => ?_)
  obtain ⟨lam, hspan, hann⟩ := exists_generator_torsion f L m
  have hmem : lam ∈ torsionAll f L :=
    Submodule.mem_iSup_of_mem m (by rw [hspan]; exact Submodule.mem_span_singleton_self _)
  exact (hann _).mp (by rw [sub_smul, h lam hmem, sub_self])

/-- **Theorem 2(d)**, uniqueness half — *proved*, not assumed: any unit acting on `Λ_f` the way
`σ` does is `galoisUnit σ`. -/
theorem eq_galoisUnit (σ : L ≃ₐ[K] L) (u : (𝒪[K])ˣ)
    (hu : ∀ x ∈ torsionAll f L, pointGaloisSMul f L σ x = (u : 𝒪[K]) • x) :
    u = galoisUnit f L σ :=
  Units.ext (eq_of_smul_torsion_eq f L fun x hx => by
    rw [← hu x hx, galoisUnit_spec f L σ x hx])

/-- **Theorem 2(d)** in its `∃!` form, as a corollary of the construction. -/
theorem theorem2_galois_isScalar (σ : L ≃ₐ[K] L) :
    ∃! u : (𝒪[K])ˣ, ∀ x ∈ torsionAll f L, pointGaloisSMul f L σ x = (u : 𝒪[K]) • x :=
  ⟨galoisUnit f L σ, galoisUnit_spec f L σ, eq_galoisUnit f L σ⟩

@[simp]
theorem pointGaloisSMul_one (x : Point f L) : pointGaloisSMul f L 1 x = x :=
  Subtype.ext rfl

/-- `galoisUnit` sends the identity to `1` — from the uniqueness half. -/
theorem galoisUnit_one : galoisUnit f L (1 : L ≃ₐ[K] L) = 1 :=
  (eq_galoisUnit f L 1 1 fun x _ => by simp).symm

/-! #### Theorem 2(e)

Phrased as two properties of the *already constructed* map `galoisUnit` of (d), rather than as the
bare existence of some isomorphism: an existential `Nonempty ((L ≃ₐ[K] L) ≃* (𝒪[K])ˣ)` is useless
downstream, since it gives no way to know the isomorphism is the reciprocity one. `galoisUnit_one`
above is already proved; these two are the actual content. -/

/-- **Theorem 2(e)**, multiplicativity: `τ ↦ u` is a group homomorphism. -/
theorem galoisUnit_mul (σ τ : L ≃ₐ[K] L) :
    galoisUnit f L (σ * τ) = galoisUnit f L σ * galoisUnit f L τ := sorry

/-- **Theorem 2(e)**, injectivity — *proved* from `IsLubinTateField`: `σ` is determined by the
unit it acts as, because `L` is generated by the torsion. -/
theorem galoisUnit_injective [IsLubinTateField f L] : Function.Injective (galoisUnit f L) :=
  fun σ τ h => eq_of_pointGaloisSMul_eq f L fun x hx => by
    rw [galoisUnit_spec f L σ x hx, galoisUnit_spec f L τ x hx, h]

/-- **Theorem 2(e)**, surjectivity: every unit of `A` is realised by an automorphism. This is the
substantive half of the reference's Theorem 2.2.7 — it goes through the Eisenstein polynomial
`f^{(n-1)}(X)^{q-1} + π` of degree `q^n - q^{n-1}`, which forces `|Gal(K_{π,n}/K)| ≥ (q-1)q^{n-1}`,
matched against `|U_K/U_K^{(n)}| = (q-1)q^{n-1}`. That argument needs the tower `K_{π,n}` indexed
by `n` and the *polynomial* series `standardSeries`, so it is not available in the present
single-extension setting. -/
theorem galoisUnit_surjective [IsLubinTateField f L] :
    Function.Surjective (galoisUnit f L) := sorry

/-- **Theorem 2(e)**: `τ ↦ u` is a bijection `Gal(L_π/K) ≅ A^×`. -/
theorem galoisUnit_bijective [IsLubinTateField f L] : Function.Bijective (galoisUnit f L) :=
  ⟨galoisUnit_injective f L, galoisUnit_surjective f L⟩

/-- `τ ↦ u` as a group homomorphism. -/
noncomputable def galoisUnitHom : (L ≃ₐ[K] L) →* (𝒪[K])ˣ where
  toFun := galoisUnit f L
  map_one' := galoisUnit_one f L
  map_mul' := galoisUnit_mul f L

/-- **Theorem 2(e)**: the reciprocity isomorphism `Gal(L_π/K) ≅ A^×`, built from `galoisUnit`. -/
noncomputable def galoisUnitEquiv [IsLubinTateField f L] : (L ≃ₐ[K] L) ≃* (𝒪[K])ˣ :=
  MulEquiv.ofBijective (galoisUnitHom f L) (galoisUnit_bijective f L)

@[simp]
theorem galoisUnitEquiv_apply [IsLubinTateField f L] (σ : L ≃ₐ[K] L) :
    galoisUnitEquiv f L σ = galoisUnit f L σ := rfl

/-! #### Theorem 2(f): `π` is a norm

Corollary 2.2.8 of the reference: *let `α ∈ Λ_{f,n}` be a primitive element; then
`f^{(n)}(X)/f^{(n-1)}(X)` is monic with constant coefficient `π`, and the norm of `-α` is `π`.*

The last clause is a general fact about power bases, proved below as
`norm_neg_gen_eq_coeff_zero_minpoly`, and the witness `-α` is named rather than left inside the
existential. What the reference supplies and this development does not is the *first* clause:
that `L` is `K_{π,n} = K(α)` for a primitive `α` whose minimal polynomial is the Eisenstein
polynomial `f^{(n-1)}(X)^{q-1} + π`. Here `L` is an arbitrary finite extension of `K`, so that
input has to be assumed — as a `PowerBasis K L` together with the value of its constant
coefficient. (Note also that the reference works with `f(X) = X^q + πX`, a *polynomial*, so that
`f^{(n)}/f^{(n-1)}` makes sense; for a general `f : 𝓕 π` it is only a power series.) -/

omit [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension K L] in
/-- **The norm of `-α` is the constant coefficient of its minimal polynomial**, when `α` generates
`L` over `K`. This is the closing step of Corollary 2.2.8: the two signs `(-1)^{[L:K]}` coming from
`norm (-1)` and from `norm α = (-1)^{[L:K]} · minpoly(0)` cancel. -/
theorem norm_neg_gen_eq_coeff_zero_minpoly (pb : PowerBasis K L) :
    Algebra.norm K (-pb.gen) = (minpoly K pb.gen).coeff 0 := by
  have hneg : (-pb.gen) = algebraMap K L (-1) * pb.gen := by simp
  rw [hneg, map_mul, Algebra.norm_algebraMap, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb, pb.finrank,
    ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- **The witness for Theorem 2(f)**: `-α`, for `α` a primitive element of `Λ_{f,n}`. -/
def piNormWitness (pb : PowerBasis K L) : L := -pb.gen

omit [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension K L] in
/-- **Theorem 2(f)**, verified for the explicit witness: if `α` generates `L` over `K` and its
minimal polynomial has constant coefficient `π` — which is what primitivity in `Λ_{f,n}` gives,
via the Eisenstein polynomial `f^{(n-1)}(X)^{q-1} + π` — then `N_{L/K}(-α) = π`. -/
theorem norm_piNormWitness (pb : PowerBasis K L)
    (hpb : (minpoly K pb.gen).coeff 0 = ((π : 𝒪[K]) : K)) :
    Algebra.norm K (piNormWitness L pb) = ((π : 𝒪[K]) : K) := by
  rw [piNormWitness, norm_neg_gen_eq_coeff_zero_minpoly, hpb]

/-- **Theorem 2(f)**: `π` is a norm from `L_{π,n}/k`. -/
theorem theorem2_pi_isNorm (pb : PowerBasis K L)
    (hpb : (minpoly K pb.gen).coeff 0 = ((π : 𝒪[K]) : K)) :
    ∃ y : L, Algebra.norm K y = ((π : 𝒪[K]) : K) :=
  ⟨piNormWitness L pb, norm_piNormWitness L pb hpb⟩

end Extension

end

end FormalGroup.LubinTate
