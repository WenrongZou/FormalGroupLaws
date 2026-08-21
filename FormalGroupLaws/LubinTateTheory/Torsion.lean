module

public import FormalGroupLaws.LubinTateTheory.GaloisAction

/-!
# The Lubin–Tate torsion `Λ_{f,m}` and the Lubin–Tate field

`Λ_{f,m}` is the `π^m`-torsion of the `𝒪[K]`-module `M_f(L)`, and `Λ_f = ⋃ₘ Λ_{f,m}`. The
hypothesis that `L` is generated over `K` by the coordinates of the torsion points — that is, that
`L` is the Lubin–Tate field `L_π = k(Λ_f)` — is recorded as the class `IsLubinTateField`; without
it the reciprocity statements of Theorem 2(d)–(f) are false (for `L = K` the Galois group is
trivial while `A^×` is not).

The one substantive result here is `eq_of_pointGaloisSMul_eq`: the Galois action on `Λ_f` is
faithful, because `Λ_f` generates `L`.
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

/-- `Λ_{f,m}`: the `π^m`-torsion `𝒪[K]`-submodule of `M_f(L)` (Lubin–Tate torsion of level `m`),
i.e. `{x | [π^m]_f(x) = 0}`. -/
def torsion (m : ℕ) : Submodule 𝒪[K] (Point f L) :=
  LinearMap.ker (LinearMap.lsmul 𝒪[K] (Point f L) (π ^ m))

/-- `Λ_f = ⋃ₘ Λ_{f,m}`: all Lubin–Tate torsion points. -/
def torsionAll : Submodule 𝒪[K] (Point f L) := ⨆ m, torsion f L m

/-- The set of coordinates in `L` of the torsion points `Λ_f`. -/
def torsionCoords : Set L := {y : L | ∃ x ∈ torsionAll f L, (x.val : L) = y}

/-- **`L` is the Lubin–Tate field of level `n`**, `L = K_{π,n} = K(Λ_{f,n})`: it is generated over
`K` by the coordinates of its torsion points, and the torsion it contains is exactly `Λ_{f,n}`.

All three clauses are needed, and the *level* is what makes the statement consistent with `L / K`
being **finite**: a fixed finite extension contains only finitely many levels of torsion, so
"contains all of `Λ_f`" is impossible (see the warning on `theorem2_torsion_iso`). Without the
first clause the reciprocity statements of Theorem 2(d)–(f) are false — for `L = K` the Galois
group is trivial while the unit group is not. -/
class IsLubinTateField (n : ℕ) : Prop where
  /-- The torsion coordinates generate `L` over `K`. -/
  adjoin_torsionCoords_eq_top : Algebra.adjoin K (torsionCoords f L) = ⊤
  /-- `L` contains exactly the `π^n`-torsion. -/
  torsionAll_eq : torsionAll f L = torsion f L n
  /-- The level is **exact**: `L` really has a torsion point of level `n`, i.e. the torsion does
  not already stop below `n`. Without this the level could be taken uselessly large, and the
  level-`m` torsion would be smaller than `𝒪[K]/π^m` for `m` close to `n`. -/
  torsion_lt : ∀ m < n, torsion f L m ≠ torsion f L n

/-- **Faithfulness of the Galois action on `Λ_f`.** Two automorphisms acting identically on the
torsion agree on a generating set of `L`, hence are equal. -/
theorem eq_of_pointGaloisSMul_eq {n : ℕ} [IsLubinTateField f L n] {σ τ : L ≃ₐ[K] L}
    (h : ∀ x ∈ torsionAll f L, pointGaloisSMul f L σ x = pointGaloisSMul f L τ x) : σ = τ := by
  have hAlg : (σ : L →ₐ[K] L) = (τ : L →ₐ[K] L) :=
    AlgHom.ext_of_adjoin_eq_top
      (IsLubinTateField.adjoin_torsionCoords_eq_top (f := f) (L := L) (n := n))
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

variable {f L} in
omit [FiniteDimensional K L] in
/-- Above the level, the torsion no longer grows. -/
theorem torsion_eq_of_level_le {n : ℕ} [IsLubinTateField f L n] {m : ℕ} (hm : n ≤ m) :
    torsion f L m = torsion f L n := by
  refine le_antisymm (fun x hx => ?_) (torsion_mono f L hm)
  have : x ∈ torsionAll f L := Submodule.mem_iSup_of_mem m hx
  rwa [IsLubinTateField.torsionAll_eq (n := n)] at this

variable {f L} in
omit [FiniteDimensional K L] in
/-- Membership in `Λ_f` is membership at the level. -/
theorem mem_torsionAll_iff_mem_torsion_level {n : ℕ} [IsLubinTateField f L n] {x : Point f L} :
    x ∈ torsionAll f L ↔ x ∈ torsion f L n := by
  rw [IsLubinTateField.torsionAll_eq (f := f) (L := L) (n := n)]

/-- **The Galois action preserves each torsion level**: `[π^m]_f(σ·x) = σ·([π^m]_f(x))` by
`𝒪[K]`-linearity (`pointGaloisSMul_smul`), so `σ` maps `Λ_{f,m}` into itself. -/
theorem pointGaloisSMul_mem_torsion (σ : L ≃ₐ[K] L) {m : ℕ} {x : Point f L}
    (hx : x ∈ torsion f L m) : pointGaloisSMul f L σ x ∈ torsion f L m := by
  rw [mem_torsion_iff] at hx ⊢
  rw [← pointGaloisSMul_smul, hx, pointGaloisSMul_zero]

/-- The Galois action preserves `Λ_f`. -/
theorem pointGaloisSMul_mem_torsionAll (σ : L ≃ₐ[K] L) {x : Point f L}
    (hx : x ∈ torsionAll f L) : pointGaloisSMul f L σ x ∈ torsionAll f L := by
  rw [mem_torsionAll_iff] at hx ⊢
  obtain ⟨m, hm⟩ := hx
  exact ⟨m, pointGaloisSMul_mem_torsion f L σ hm⟩

end Extension

end

end FormalGroup.LubinTate
