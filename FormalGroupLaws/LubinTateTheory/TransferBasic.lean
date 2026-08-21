module

public import FormalGroupLaws.LubinTateTheory.Torsion

/-!
# The transfer between two Lubin–Tate series

Any two series `f, g ∈ 𝓕 π` have canonically isomorphic Lubin–Tate modules: the formal-group
homomorphism `[1]_{f,g}` applied to points (`transferPoint`) is a bijection commuting with the
`𝒪[K]`-scalar action (`transferPoint_smul`, via Theorem 1's `[a]∘[b] = [ab]`) and with the Galois
action (`transferPoint_galois`, via `applyPoint_map`), and preserving each torsion level.

This file has no dependence on Theorem 2, so the transfer is available already when proving 2(b);
the parts of the transfer that talk about `IsLubinTateField` live in
`FormalGroupLaws.LubinTateTheory.Transfer`.
-/

@[expose] public section

noncomputable section

open ValuativeRel MvPowerSeries

namespace FormalGroup.LubinTate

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

end FormalGroup.LubinTate
