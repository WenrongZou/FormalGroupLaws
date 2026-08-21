module

public import FormalGroupLaws.LubinTateTheory.GaloisUnit
public import FormalGroupLaws.LubinTateTheory.TorsionRoots
public import FormalGroupLaws.LubinTateTheory.TorsionCount
public import FormalGroupLaws.LubinTateTheory.AdjoinTorsion

/-!
# The Eisenstein realisation theorem (Theorem 2.2.7) for the standard series

Steps 5–6 of the surjectivity half of Theorem 2(e), for `f = standardSeries π` — **proved**, with
Theorem 2(b) (`theorem2_torsion_iso`) as the only remaining input:

* `autOfRoot` — general field theory: an automorphism of `L` sending a field generator `y` to any
  other root `z` of its minimal polynomial;
* `isUnit_of_isUnit_mk` — a unit modulo `π^{n+1}` is a unit of `𝒪[K]`;
* `exists_algEquiv_smul_torsion_std` — over `L = K_{π,n+1}` every unit `u` of `𝒪[K]/π^{n+1}` is
  realised on the torsion by some `σ ∈ Gal(L/K)`.

The proof of the last: take a primitive point `x` of level `n+1` (`exists_primitiveTorsion` — the
count `(q-1)q^n > 0`); then `μ = u • x` is again primitive, `x` generates the torsion module
(`torsionAll_eq_span_of_primitive`) and the field (`adjoin_val_eq_top`, using that
finite-dimensional subspaces are closed), and `μ` is another root of `x`'s minimal polynomial —
the Eisenstein factor `g_n` (`minpoly_eq_map_gPoly`). So `autOfRoot` produces `σ` with
`σ x = μ = u • x`, and `𝒪[K]`-linearity spreads this over the whole torsion
(`pointGaloisSMul_eq_smul_of_generator`).
-/

@[expose] public section

noncomputable section

open ValuativeRel IntermediateField

namespace FormalGroup.LubinTate

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] [ValuativeRel K]
  [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]

section FieldTheory

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- The automorphism of `L` sending a field generator `y` to another root `z` of its minimal
polynomial. -/
noncomputable def autOfRoot (y z : L) (htop : K⟮y⟯ = ⊤)
    (hroot : Polynomial.aeval z (minpoly K y) = 0) : L ≃ₐ[K] L :=
  let pb := IntermediateField.adjoin.powerBasis (IsIntegral.of_finite K y)
  let lift : K⟮y⟯ →ₐ[K] L := pb.lift z (by
    rwa [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen])
  let e : L ≃ₐ[K] K⟮y⟯ := ((IntermediateField.equivOfEq htop).trans
    IntermediateField.topEquiv).symm
  AlgEquiv.ofBijective (lift.comp e.toAlgHom) (AlgHom.bijective _)

theorem autOfRoot_apply (y z : L) (htop : K⟮y⟯ = ⊤)
    (hroot : Polynomial.aeval z (minpoly K y) = 0) :
    autOfRoot y z htop hroot y = z := by
  simp only [autOfRoot, AlgEquiv.coe_ofBijective, AlgHom.coe_comp, Function.comp_apply,
    AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe]
  convert PowerBasis.lift_gen (IntermediateField.adjoin.powerBasis (IsIntegral.of_finite K y))
    z ?_ using 2
  · apply Subtype.ext
    simp [IntermediateField.adjoin.powerBasis_gen]
  · rwa [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]

end FieldTheory

variable (π : (valuation K).Uniformizer)

/-- A unit modulo `π^{n+1}` is a unit of `𝒪[K]`. -/
theorem isUnit_of_isUnit_mk {u : 𝒪[K]} {n : ℕ}
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span {(π : 𝒪[K]) ^ (n + 1)}) u)) : IsUnit u := by
  by_contra hcu
  have hmem : u ∈ (𝓂[K] : Ideal 𝒪[K]) := (IsLocalRing.mem_maximalIdeal u).mpr hcu
  rw [maximalIdeal_eq_span π, Ideal.mem_span_singleton] at hmem
  obtain ⟨t, rfl⟩ := hmem
  rw [map_mul] at hu
  have hπu : IsUnit (Ideal.Quotient.mk (Ideal.span {(π : 𝒪[K]) ^ (n + 1)}) (π : 𝒪[K])) :=
    isUnit_of_mul_isUnit_left hu
  obtain ⟨v, hv⟩ := hπu.exists_right_inv
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {(π : 𝒪[K]) ^ (n + 1)})),
    Ideal.Quotient.eq, Ideal.mem_span_singleton] at hv
  obtain ⟨c, hc⟩ := hv
  -- π * w - 1 = π^{n+1} c, so 1 = π * (w - π^n c): π is a unit, contradiction
  refine π.2.not_isUnit (IsUnit.of_mul_eq_one (w - (π : 𝒪[K]) ^ n * c) ?_)
  have h1 : (π : 𝒪[K]) * (w - (π : 𝒪[K]) ^ n * c)
      = ((π : 𝒪[K]) * w - 1) - (π : 𝒪[K]) ^ (n + 1) * c + 1 := by ring
  rw [h1, hc]
  ring

variable (L : Type*) [Field L] [Algebra K L] [ValuativeRel L] [UniformSpace L]
  [IsUniformAddGroup L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
  [FiniteDimensional K L]

/-- **The Eisenstein realisation theorem for the standard series** (the substantive content of the
reference's Theorem 2.2.7): over `L = K_{π,n+1}`, every unit of `𝒪[K]/π^{n+1}` is realised on the
torsion by a `K`-automorphism of `L`. -/
theorem exists_algEquiv_smul_torsion_std (n : ℕ)
    [IsLubinTateField (standardSeries π) L (n + 1)] (u : 𝒪[K])
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span {(π : 𝒪[K]) ^ (n + 1)}) u)) :
    ∃ σ : L ≃ₐ[K] L, ∀ x ∈ torsionAll (standardSeries π) L,
      pointGaloisSMul (standardSeries π) L σ x = u • x := by
  classical
  set f := standardSeries π with hf
  -- a primitive point of level n+1
  obtain ⟨x, hxmem⟩ := exists_primitiveTorsion f L (n := n + 1) (m := n) (le_refl (n + 1))
  obtain ⟨hx, hx'⟩ := hxmem
  rw [SetLike.mem_coe] at hx
  have hx'' : x ∉ torsion f L n := fun h => hx' (SetLike.mem_coe.mpr h)
  -- u is a unit of 𝒪[K]
  have huu : IsUnit u := isUnit_of_isUnit_mk π hu
  -- μ = u • x is another primitive point
  set μ : Point f L := u • x with hμdef
  have hμ : μ ∈ torsion f L (n + 1) := Submodule.smul_mem _ _ hx
  have hμ' : μ ∉ torsion f L n := by
    intro hcon
    rw [mem_torsion_iff, hμdef, smul_smul] at hcon
    have hdvd := (smul_primitive_eq_zero_iff f L n hx hx'' _).mp hcon
    obtain ⟨c, hc⟩ := hdvd
    have hπ0 : ((π : 𝒪[K]) ^ n) ≠ 0 :=
      pow_ne_zero _ (fun h => π.ne_zero (congrArg Subtype.val h))
    have hcancel : u = (π : 𝒪[K]) * c := by
      have h2 : (π : 𝒪[K]) ^ n * u = (π : 𝒪[K]) ^ n * ((π : 𝒪[K]) * c) := by
        rw [hc]; ring
      exact mul_left_cancel₀ hπ0 h2
    have : ¬ IsUnit u := by
      rw [hcancel]
      intro hunit
      exact π.2.not_isUnit (isUnit_of_mul_isUnit_left hunit)
    exact this huu
  -- x generates the torsion and its coordinate generates the field
  have hgen : torsionAll f L = Submodule.span 𝒪[K] {x} :=
    torsionAll_eq_span_of_primitive f L n hx hx''
  have htop : K⟮((x.val : 𝒪[L]) : L)⟯ = ⊤ := adjoin_val_eq_top f L (n := n + 1) hgen
  -- μ's coordinate is a root of x's minimal polynomial (both are g_n)
  have hroot : Polynomial.aeval ((μ.val : 𝒪[L]) : L) (minpoly K ((x.val : 𝒪[L]) : L)) = 0 := by
    rw [minpoly_eq_map_gPoly π L hx hx'']
    exact aeval_map_gPoly_eq_zero π L hμ hμ'
  -- the automorphism
  set σ : L ≃ₐ[K] L := autOfRoot _ _ htop hroot with hσdef
  have hσy : σ ((x.val : 𝒪[L]) : L) = ((μ.val : 𝒪[L]) : L) := autOfRoot_apply _ _ htop hroot
  -- σ sends x to μ as points
  have hσx : pointGaloisSMul f L σ x = μ := by
    apply Subtype.ext
    apply Subtype.ext
    rw [coe_pointGaloisSMul]
    exact hσy
  exact ⟨σ, fun z hz =>
    pointGaloisSMul_eq_smul_of_generator f L σ u hgen (hσx.trans hμdef) hz⟩

end FormalGroup.LubinTate

end
