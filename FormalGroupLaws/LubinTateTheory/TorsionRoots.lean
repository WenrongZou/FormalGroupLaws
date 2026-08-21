module

public import FormalGroupLaws.LubinTateTheory.Eisenstein
public import FormalGroupLaws.LubinTateTheory.Torsion

/-!
# The Lubin–Tate torsion as the root set of `f^{(n)}`, and the degree of a primitive point

For the standard (polynomial) series `f(X) = πX + X^q`, the `π^n`-torsion of `M_f(L)` is exactly
the set of roots of the iterate `f^{(n)}` lying in `𝓂[L]` (`mem_torsion_iff_aeval_eq_zero`).

A **primitive** point of level `n+1` — one in `Λ_{f,n+1}` but not in `Λ_{f,n}` — is therefore a
root of the Eisenstein factor `g_n = f^{(n)}^{q-1} + π` (`aeval_gPoly_eq_zero_of_primitive`),
whose irreducibility (`irreducible_map_gPoly`) makes it the minimal polynomial of that point
(`minpoly_eq_map_gPoly`). Hence

`[K(λ) : K] = (q-1)q^n`  (`finrank_adjoin_primitive`)  and  `(q-1)q^n ≤ [L:K]`.

This is the degree bound that, matched against `|U_K/U_K^{(n+1)}| = (q-1)q^n`, forces the
reciprocity map of Theorem 2(e) to be onto.
-/

@[expose] public section

open ValuativeRel Polynomial IntermediateField

set_option linter.unusedSectionVars false

namespace FormalGroup.LubinTate

variable {K : Type*} [Field K] [ValuativeRel K]
  [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]

noncomputable section

variable (π : (valuation K).Uniformizer)
variable (L : Type*) [Field L] [Algebra K L] [ValuativeRel L] [UniformSpace L]
  [IsUniformAddGroup L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
  [FiniteDimensional K L]

/-- The `π^n`-multiple of a point is the polynomial `f^{(n)}` evaluated at it. -/
theorem coe_pow_smul_eq_aeval (n : ℕ) (x : Point (standardSeries π) L) :
    (((((π : 𝒪[K]) ^ n) • x : Point (standardSeries π) L).val : 𝒪[L]))
      = Polynomial.aeval (x.val : 𝒪[L]) (iterPoly π n) := by
  let _ : UniformSpace 𝒪[K] := ⊥
  show ((SMul (standardSeries π) (standardSeries π) ((π : 𝒪[K]) ^ n)).applyPoint x).val = _
  rw [(SMul (standardSeries π) (standardSeries π) ((π : 𝒪[K]) ^ n)).applyPoint_val_eq_eval₂ x,
    smul_pow_uniformizer_eq_iterPoly]
  show PowerSeries.eval₂ (algebraMap 𝒪[K] 𝒪[L]) (x.val) ((iterPoly π n : Polynomial 𝒪[K]) :
    PowerSeries 𝒪[K]) = _
  rw [PowerSeries.eval₂_coe, Polynomial.aeval_def]

/-- **The `π^n`-torsion of `M_f(L)` is the root set of `f^{(n)}` in `𝓂[L]`.** -/
theorem mem_torsion_iff_aeval_eq_zero (n : ℕ) (x : Point (standardSeries π) L) :
    x ∈ torsion (standardSeries π) L n ↔ Polynomial.aeval (x.val : 𝒪[L]) (iterPoly π n) = 0 := by
  rw [mem_torsion_iff, ← coe_pow_smul_eq_aeval]
  exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩

/-- **A primitive point of level `n+1` is a root of the Eisenstein factor `g_n`**: it is killed by
`f^{(n+1)} = f^{(n)} · g_n` but not by `f^{(n)}`, and `𝒪[L]` is a domain. -/
theorem aeval_gPoly_eq_zero_of_primitive {n : ℕ} {x : Point (standardSeries π) L}
    (hx : x ∈ torsion (standardSeries π) L (n + 1))
    (hx' : x ∉ torsion (standardSeries π) L n) :
    Polynomial.aeval (x.val : 𝒪[L]) (gPoly π n) = 0 := by
  rw [mem_torsion_iff_aeval_eq_zero, iterPoly_succ_eq_mul, map_mul] at hx
  rw [mem_torsion_iff_aeval_eq_zero] at hx'
  exact (mul_eq_zero.mp hx).resolve_left hx'

/-! ### The minimal polynomial of a primitive torsion point, and the degree bound -/

theorem aeval_map_gPoly_eq_zero {n : ℕ} {x : Point (standardSeries π) L}
    (hx : x ∈ torsion (standardSeries π) L (n + 1))
    (hx' : x ∉ torsion (standardSeries π) L n) :
    Polynomial.aeval ((x.val : 𝒪[L]) : L) ((gPoly π n).map (algebraMap 𝒪[K] K)) = 0 := by
  rw [Polynomial.aeval_map_algebraMap]
  rw [show ((x.val : 𝒪[L]) : L) = algebraMap 𝒪[L] L x.val from rfl,
    Polynomial.aeval_algebraMap_apply, aeval_gPoly_eq_zero_of_primitive π L hx hx', map_zero]

theorem minpoly_eq_map_gPoly {n : ℕ} {x : Point (standardSeries π) L}
    (hx : x ∈ torsion (standardSeries π) L (n + 1))
    (hx' : x ∉ torsion (standardSeries π) L n) :
    minpoly K ((x.val : 𝒪[L]) : L) = (gPoly π n).map (algebraMap 𝒪[K] K) :=
  (minpoly.eq_of_irreducible_of_monic (irreducible_map_gPoly π n)
    (aeval_map_gPoly_eq_zero π L hx hx') ((monic_gPoly π n).map _)).symm

theorem finrank_adjoin_primitive {n : ℕ} {x : Point (standardSeries π) L}
    (hx : x ∈ torsion (standardSeries π) L (n + 1))
    (hx' : x ∉ torsion (standardSeries π) L n) :
    Module.finrank K K⟮((x.val : 𝒪[L]) : L)⟯
      = (Fintype.card 𝓀[K] - 1) * Fintype.card 𝓀[K] ^ n := by
  rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite K _),
    minpoly_eq_map_gPoly π L hx hx', (monic_gPoly π n).natDegree_map, natDegree_gPoly]

/-- **The degree bound**: a primitive point of level `n+1` in `L` forces `(q-1)q^n ≤ [L:K]`. -/
theorem card_le_finrank {n : ℕ} {x : Point (standardSeries π) L}
    (hx : x ∈ torsion (standardSeries π) L (n + 1))
    (hx' : x ∉ torsion (standardSeries π) L n) :
    (Fintype.card 𝓀[K] - 1) * Fintype.card 𝓀[K] ^ n ≤ Module.finrank K L := by
  rw [← finrank_adjoin_primitive π L hx hx']
  exact Module.finrank_bot_le_finrank_of_isScalarTower K K⟮((x.val : 𝒪[L]) : L)⟯ L


end

end FormalGroup.LubinTate
