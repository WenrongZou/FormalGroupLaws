module

public import FormalGroupLaws.LubinTateTheory.GaloisAction
public import FormalGroupLaws.LubinTateTheory.Eisenstein

/-!
# The Lubin–Tate torsion, the transfer between series, and the field `K_{π,n}`

`Λ_{f,m}` is the `π^m`-torsion of the `𝒪[K]`-module `M_f(L)`, and `Λ_f = ⋃ₘ Λ_{f,m}`; the
Galois action preserves each level (`pointGaloisSMul_mem_torsion`), by `𝒪[K]`-linearity.

Any two series `f, g ∈ 𝓕 π` have canonically isomorphic Lubin–Tate modules: `[1]_{f,g}` applied
to points (`transferPoint`) is a bijection commuting with the `𝒪[K]`-action
(`transferPoint_smul`) and the Galois action (`transferPoint_galois`), preserving levels. Their
torsion *sets* differ, but they generate the **same field**: `K(Λ_{f,n}) = K(Λ_{g,n})`
(`torsionField_eq`), so that field depends only on `π` and `n` and deserves the name
`K_{π,n}` (`lubinTateField`) — as in the reference.

The hypothesis that `L` *is* `K_{π,n}` is the class `IsLubinTateField`; without it the
reciprocity statements of Theorem 2(d)–(f) are false (for `L = K` the Galois group is trivial
while the unit group is not), and the level is what keeps them consistent with `L / K` finite.
-/

@[expose] public section

noncomputable section

open ValuativeRel

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option warn.classDefReducibility false

namespace FormalGroup.LubinTate

section Torsion

open MvPowerSeries Classical Finsupp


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
end Torsion

section Transfer

open MvPowerSeries


set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {K : Type*} [Field K] [ValuativeRel K]
  [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]
variable {π : (valuation K).Uniformizer} (f g : 𝓕 π)
variable (L : Type*) [Field L] [Algebra K L] [ValuativeRel L] [UniformSpace L]
  [IsUniformAddGroup L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
  [FiniteDimensional K L]

noncomputable section

/-- **The transfer map** `M_g(L) → M_f(L)`: the formal-group homomorphism `[1]_{f,g}` applied to
points. It is the canonical isomorphism between the Lubin–Tate modules of any two series in
`𝓕 π`. -/
def transferPoint : Point g L → Point f L := (SMul f g 1).applyPoint

/-- Generic composition: applying `[b]_{g,h}` then `[a]_{f,g}` is applying `[a*b]_{f,h}`. -/
theorem applyPoint_applyPoint (h : 𝓕 π) (a b : 𝒪[K]) (x : Point h L) :
    (SMul f g a).applyPoint ((SMul g h b).applyPoint x)
      = (SMul f h (a * b)).applyPoint x := by
  apply Subtype.ext
  letI : UniformSpace 𝒪[K] := ⊥
  have hb : MvPowerSeries.HasEval (fun _ : Unit ↦ x.val) :=
    (formalGroup h).hasEval_point_single x
  have hsb : MvPowerSeries.HasSubst (fun _ : Unit ↦ (SMul g h b).toPowerSeries) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ ↦ (SMul g h b).zero_constantCoeff)
  rw [(SMul f h (a * b)).applyPoint_val_eq_eval₂ x,
    ← SMul_tower (f := f) (g := g) (h := h) (a := a) (b := b), PowerSeries.subst_def,
    MvPowerSeries.eval₂_subst hsb hb,
    (SMul f g a).applyPoint_val_eq_eval₂ ((SMul g h b).applyPoint x)]
  congr 1
  funext _
  exact (SMul g h b).applyPoint_val_eq_eval₂ x

/-- `[1]_{f,f}` acts as the identity on points. -/
theorem applyPoint_one (x : Point f L) : (SMul f f 1).applyPoint x = x := by
  apply Subtype.ext
  letI : UniformSpace 𝒪[K] := ⊥
  rw [(SMul f f 1).applyPoint_val_eq_eval₂ x, SMul_one]
  simp [PowerSeries.X, MvPowerSeries.eval₂_X]

/-- The transfer maps are mutually inverse. -/
theorem transferPoint_transferPoint (x : Point f L) :
    transferPoint f g L (transferPoint g f L x) = x := by
  rw [transferPoint, transferPoint, applyPoint_applyPoint, one_mul, applyPoint_one]

/-- The transfer commutes with the `𝒪[K]`-scalar actions. -/
theorem transferPoint_smul (a : 𝒪[K]) (x : Point g L) :
    transferPoint f g L (a • x) = a • transferPoint f g L x := by
  show (SMul f g 1).applyPoint ((SMul g g a).applyPoint x)
    = (SMul f f a).applyPoint ((SMul f g 1).applyPoint x)
  rw [applyPoint_applyPoint, applyPoint_applyPoint, one_mul, mul_one]

/-- The transfer commutes with the Galois action. -/
theorem transferPoint_galois (σ : L ≃ₐ[K] L) (x : Point g L) :
    transferPoint f g L (pointGaloisSMul g L σ x)
      = pointGaloisSMul f L σ (transferPoint f g L x) := by
  apply Subtype.ext
  exact (SMul f g 1).applyPoint_map (galoisIntegerAlgHom L σ) (continuous_galoisInteger L σ)
    x _ rfl

/-- The transfer preserves each torsion level. -/
theorem transferPoint_mem_torsion {m : ℕ} {x : Point g L} (hx : x ∈ torsion g L m) :
    transferPoint f g L x ∈ torsion f L m := by
  rw [mem_torsion_iff] at hx ⊢
  rw [← transferPoint_smul, hx]
  show (SMul f g 1).applyPoint (0 : Point g L) = 0
  letI : UniformSpace 𝒪[K] := ⊥
  exact (SMul f g 1).applyPoint_zero

/-- The transfer preserves the full torsion. -/
theorem transferPoint_mem_torsionAll {x : Point g L} (hx : x ∈ torsionAll g L) :
    transferPoint f g L x ∈ torsionAll f L := by
  rw [mem_torsionAll_iff] at hx ⊢
  obtain ⟨m, hm⟩ := hx
  exact ⟨m, transferPoint_mem_torsion f g L hm⟩

end
end Transfer

section LubinTateField

open IntermediateField


set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] [ValuativeRel K]
  [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]
variable {π : (valuation K).Uniformizer}
variable (f g : 𝓕 π)
variable (L : Type*) [Field L] [Algebra K L] [ValuativeRel L] [UniformSpace L]
  [IsUniformAddGroup L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
  [FiniteDimensional K L]

/-! ### The field generated by the level-`n` torsion -/

/-- The coordinates in `L` of the `π^n`-torsion points of `F_f`. -/
def torsionCoordsAt (n : ℕ) : Set L :=
  {y : L | ∃ x ∈ torsion f L n, ((x.val : 𝒪[L]) : L) = y}

/-- `K(Λ_{f,n})`, the subfield of `L` generated by the level-`n` torsion of `F_f`. -/
def torsionField (n : ℕ) : IntermediateField K L :=
  IntermediateField.adjoin K (torsionCoordsAt f L n)

variable {f L} in
theorem mem_torsionCoordsAt {n : ℕ} {x : Point f L} (hx : x ∈ torsion f L n) :
    ((x.val : 𝒪[L]) : L) ∈ torsionCoordsAt f L n := ⟨x, hx, rfl⟩

variable {f L} in
/-- A torsion point's coordinate lies in the field it generates. -/
theorem mem_torsionField_of_mem_torsion {n : ℕ} {x : Point f L} (hx : x ∈ torsion f L n) :
    ((x.val : 𝒪[L]) : L) ∈ torsionField f L n :=
  IntermediateField.subset_adjoin _ _ (mem_torsionCoordsAt hx)

/-- The tower `K(Λ_{f,m}) ≤ K(Λ_{f,n})` for `m ≤ n`. -/
theorem torsionField_mono {m n : ℕ} (hmn : m ≤ n) : torsionField f L m ≤ torsionField f L n := by
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  exact mem_torsionField_of_mem_torsion (torsion_mono f L hmn hx)

/-! ### Independence of the series `f`

The transfer `[1]_{f,g}` moves a torsion point of `F_g` to one of `F_f` of the same level, and its
coordinate is a convergent series in the original coordinate with `𝒪[K]`-coefficients, hence lies
in the field generated by it. -/

/-- One inclusion of the independence: `K(Λ_{f,n}) ≤ K(Λ_{g,n})`. -/
theorem torsionField_le (n : ℕ) : torsionField f L n ≤ torsionField g L n := by
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  -- `x` is the transfer of `z := [1]_{g,f}(x)`, a level-`n` torsion point of `F_g`
  set z : Point g L := transferPoint g f L x with hz
  have hzmem : z ∈ torsion g L n := transferPoint_mem_torsion g f L hx
  have hxz : transferPoint f g L z = x := transferPoint_transferPoint f g L x
  have hmem : ((x.val : 𝒪[L]) : L) ∈ K⟮((z.val : 𝒪[L]) : L)⟯ := by
    have h := applyPoint_val_mem_adjoin (K := K) (L := L) (φ := SMul f g 1) (x := z)
    rwa [show (SMul f g 1).applyPoint z = x from hxz] at h
  -- and `K⟮z.val⟯ ≤ K(Λ_{g,n})`
  have hle : (K⟮((z.val : 𝒪[L]) : L)⟯ : IntermediateField K L) ≤ torsionField g L n :=
    IntermediateField.adjoin_simple_le_iff.mpr (mem_torsionField_of_mem_torsion hzmem)
  exact hle hmem

/-- **The field generated by the level-`n` torsion does not depend on `f ∈ 𝓕 π`.** -/
theorem torsionField_eq (n : ℕ) : torsionField f L n = torsionField g L n :=
  le_antisymm (torsionField_le f g L n) (torsionField_le g f L n)

/-! ### `K_{π,n}` -/

variable (π) in
/-- **The Lubin–Tate field `K_{π,n} ≤ L`**: the subfield generated over `K` by the `π^n`-torsion.
Defined through the standard series; `lubinTateField_eq` shows any `f ∈ 𝓕 π` gives the same
field, so the notation `K_{π,n}` of the reference is justified. -/
def lubinTateField (n : ℕ) : IntermediateField K L :=
  torsionField (standardSeries π) L n

variable (π) in
@[simp]
theorem lubinTateField_eq (n : ℕ) : lubinTateField π L n = torsionField f L n :=
  torsionField_eq _ _ L n

variable (π) in
theorem lubinTateField_mono {m n : ℕ} (hmn : m ≤ n) :
    lubinTateField π L m ≤ lubinTateField π L n :=
  torsionField_mono _ L hmn

variable (π) in
/-- A torsion point of *any* `f ∈ 𝓕 π` has its coordinate in `K_{π,n}`. -/
theorem mem_lubinTateField_of_mem_torsion {n : ℕ} {x : Point f L} (hx : x ∈ torsion f L n) :
    ((x.val : 𝒪[L]) : L) ∈ lubinTateField π L n := by
  rw [lubinTateField_eq π f L n]
  exact mem_torsionField_of_mem_torsion hx
end LubinTateField

end FormalGroup.LubinTate

end
