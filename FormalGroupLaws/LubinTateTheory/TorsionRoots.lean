module

public import FormalGroupLaws.LubinTateTheory.Eisenstein
public import Mathlib.RingTheory.Ideal.Quotient.Index
public import FormalGroupLaws.LubinTateTheory.Torsion

/-!
# Torsion points as roots, and how many there are

Three linked counts, all for the levels the field actually contains.

* **In `𝒪[K]`** (`Counting`): `|𝒪[K]/𝓂[K]^n| = q^n` (`card_quotient_pow`), by the dévissage
  `𝓂^i/𝓂^{i+1} ≅ 𝓀[K]` (multiplication by `π^i`).
* **Torsion = roots** (`Roots`): for the standard series, `Λ_{f,m}` is exactly the root set of the
  polynomial `f^{(m)}` inside `𝓂[L]` (`mem_torsion_iff_aeval_eq_zero`). A *primitive* point of
  level `n+1` is therefore a root of the Eisenstein factor `g_n`, which is then its minimal
  polynomial (`minpoly_eq_map_gPoly`), giving `[K(λ):K] = (q-1)q^n ≤ [L:K]`
  (`finrank_adjoin_primitive`, `card_le_finrank`).
* **The root bound** (`Card`): distinct torsion points are distinct roots of a degree-`q^m`
  polynomial, so `|Λ_{f,m}| ≤ q^m` (`card_torsion_le`) — for a general `f` by transferring along
  `[1]_{f,g}`. This is the "no more torsion than there should be" half of Theorem 2(b).
-/

@[expose] public section

noncomputable section

open ValuativeRel

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option warn.classDefReducibility false

namespace FormalGroup.LubinTate

section Counting


variable {K : Type*} [Field K] [ValuativeRel K]
  [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]

set_option linter.unusedSectionVars false

variable (π : (valuation K).Uniformizer)

instance instFinite_quotient_pow (n : ℕ) : Finite (𝒪[K] ⧸ (𝓂[K] : Ideal 𝒪[K]) ^ n) :=
  haveI : Finite (𝒪[K] ⧸ (𝓂[K] : Ideal 𝒪[K])) := inferInstanceAs (Finite 𝓀[K])
  Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n

theorem card_quotient_maximalIdeal :
    Nat.card (𝒪[K] ⧸ (𝓂[K] : Ideal 𝒪[K])) = Fintype.card 𝓀[K] :=
  (Nat.card_eq_fintype_card (α := 𝓀[K])).symm ▸ rfl

def quotientEquivQuotientAddSubgroup {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (p : Submodule R M) : (M ⧸ p) ≃ (M ⧸ p.toAddSubgroup) :=
  Quotient.congrRight fun a b => by
    rw [Submodule.quotientRel_def, QuotientAddGroup.leftRel_apply]
    rw [neg_add_eq_sub]
    exact ⟨fun h => by simpa [neg_sub] using neg_mem h, fun h => by simpa [neg_sub] using neg_mem h⟩

/-- Multiplication by `π^n`, landing in `𝒪[K] ⧸ 𝓂[K]^{n+1}`. -/
noncomputable def mulPowMkQ (n : ℕ) :
    𝒪[K] →ₗ[𝒪[K]] (𝒪[K] ⧸ (𝓂[K] : Ideal 𝒪[K]) ^ (n + 1)) :=
  (Submodule.mkQ _).comp (LinearMap.lsmul 𝒪[K] 𝒪[K] ((π : 𝒪[K]) ^ n))

theorem maximalIdeal_pow_eq_span (n : ℕ) :
    ((𝓂[K] : Ideal 𝒪[K]) ^ n) = Ideal.span {(π : 𝒪[K]) ^ n} := by
  rw [maximalIdeal_eq_span π, Ideal.span_singleton_pow]

theorem ker_mulPowMkQ (n : ℕ) :
    LinearMap.ker (mulPowMkQ π n) = (𝓂[K] : Ideal 𝒪[K]) := by
  have hπ0 : ((π : 𝒪[K]) ^ n) ≠ 0 := pow_ne_zero _ (fun h => π.ne_zero (congrArg Subtype.val h))
  ext r
  simp only [LinearMap.mem_ker, mulPowMkQ, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.lsmul_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rw [maximalIdeal_pow_eq_span π, Ideal.mem_span_singleton, maximalIdeal_eq_span π,
    Ideal.mem_span_singleton, smul_eq_mul]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, mul_left_cancel₀ hπ0 ?_⟩
    rw [hc, pow_succ]
    ring
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [pow_succ]; ring⟩

theorem range_mulPowMkQ (n : ℕ) :
    LinearMap.range (mulPowMkQ π n)
      = Submodule.map (Submodule.mkQ ((𝓂[K] : Ideal 𝒪[K]) ^ (n + 1)))
          ((𝓂[K] : Ideal 𝒪[K]) ^ n) := by
  ext y
  simp only [LinearMap.mem_range, Submodule.mem_map, mulPowMkQ, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.lsmul_apply, Submodule.mkQ_apply]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨(π : 𝒪[K]) ^ n * r, by
      rw [maximalIdeal_pow_eq_span π, Ideal.mem_span_singleton]
      exact ⟨r, rfl⟩, by rw [smul_eq_mul]⟩
  · rintro ⟨z, hz, rfl⟩
    rw [maximalIdeal_pow_eq_span π, Ideal.mem_span_singleton] at hz
    obtain ⟨c, rfl⟩ := hz
    exact ⟨c, by rw [smul_eq_mul]⟩

/-- **`|𝒪[K]/𝓂[K]^n| = q^n`.** Induction on `n`, splitting `𝒪/𝓂^{n+1}` along the subgroup
`𝓂^n/𝓂^{n+1} ≅ 𝒪/𝓂` (the image of multiplication by `π^n`). -/
theorem card_quotient_pow (n : ℕ) :
    Nat.card (𝒪[K] ⧸ (𝓂[K] : Ideal 𝒪[K]) ^ n) = Fintype.card 𝓀[K] ^ n := by
  obtain ⟨ϖ⟩ : Nonempty ((valuation K).Uniformizer) := inferInstance
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, pow_zero]
    exact Nat.card_unique
  | succ n ih =>
    set H := LinearMap.range (mulPowMkQ ϖ n) with hH
    have hcard_sub : Nat.card H.toAddSubgroup = Nat.card (𝒪[K] ⧸ (𝓂[K] : Ideal 𝒪[K])) := by
      have e := (mulPowMkQ ϖ n).quotKerEquivRange
      rw [ker_mulPowMkQ ϖ n] at e
      exact (Nat.card_congr e.toEquiv).symm
    have hquot : Nat.card ((𝒪[K] ⧸ (𝓂[K] : Ideal 𝒪[K]) ^ (n + 1)) ⧸ H)
        = Nat.card (𝒪[K] ⧸ (𝓂[K] : Ideal 𝒪[K]) ^ n) := by
      have e := Submodule.quotientQuotientEquivQuotient ((𝓂[K] : Ideal 𝒪[K]) ^ (n + 1))
        ((𝓂[K] : Ideal 𝒪[K]) ^ n) (Ideal.pow_le_pow_right (Nat.le_succ n))
      rw [← range_mulPowMkQ ϖ n] at e
      exact Nat.card_congr e.toEquiv
    have hLag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H.toAddSubgroup
    rw [Nat.card_congr (quotientEquivQuotientAddSubgroup H).symm, hquot, ih, hcard_sub,
      card_quotient_maximalIdeal] at hLag
    rw [hLag, ← pow_succ]
end Counting

section Roots

open Polynomial IntermediateField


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
end Roots

section Card

open Polynomial


set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] [ValuativeRel K]
  [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]
variable (π : (valuation K).Uniformizer)
variable (L : Type*) [Field L] [Algebra K L] [ValuativeRel L] [UniformSpace L]
  [IsUniformAddGroup L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
  [FiniteDimensional K L]

/-- The coordinate of a `π^m`-torsion point is a root of `f^{(m)}` in `L`. -/
theorem isRoot_of_mem_torsion {m : ℕ} {x : Point (standardSeries π) L}
    (hx : x ∈ torsion (standardSeries π) L m) :
    ((iterPoly π m).map (algebraMap 𝒪[K] L)).IsRoot ((x.val : 𝒪[L]) : L) := by
  rw [mem_torsion_iff_aeval_eq_zero] at hx
  rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def,
    show ((x.val : 𝒪[L]) : L) = algebraMap 𝒪[L] L x.val from rfl,
    Polynomial.aeval_algebraMap_apply, hx, map_zero]

open scoped Classical in
/-- The map sending a `π^m`-torsion point to its coordinate, landing in the root set of `f^{(m)}`.
It is injective, which both bounds the number of torsion points and shows there are finitely
many. -/
theorem injective_torsionRoot (m : ℕ) :
    Function.Injective (fun x : torsion (standardSeries π) L m =>
      (⟨((x.val.val : 𝒪[L]) : L), by
        rw [Multiset.mem_toFinset,
          mem_roots ((monic_iterPoly π m).map (algebraMap 𝒪[K] L)).ne_zero]
        exact isRoot_of_mem_torsion π L x.2⟩ :
          ((iterPoly π m).map (algebraMap 𝒪[K] L)).roots.toFinset)) := by
  intro a b hab
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  simpa using congrArg Subtype.val hab

open scoped Classical in
/-- There are only finitely many torsion points of a given level. -/
theorem finite_torsion_std (m : ℕ) : Finite (torsion (standardSeries π) L m) :=
  Finite.of_injective _ (injective_torsionRoot π L m)

/-- **At most `q^m` torsion points of level `m`**: they are distinct roots of `f^{(m)}`, a monic
polynomial of degree `q^m`. -/
theorem card_torsion_le_std (m : ℕ) :
    Nat.card (torsion (standardSeries π) L m) ≤ Fintype.card 𝓀[K] ^ m := by
  classical
  haveI := finite_torsion_std π L m
  set p : Polynomial L := (iterPoly π m).map (algebraMap 𝒪[K] L) with hp
  have hmonic : p.Monic := (monic_iterPoly π m).map _
  have hdeg : p.natDegree = Fintype.card 𝓀[K] ^ m := by
    rw [hp, (monic_iterPoly π m).natDegree_map, natDegree_iterPoly]
  calc Nat.card (torsion (standardSeries π) L m)
      ≤ Nat.card p.roots.toFinset :=
        Nat.card_le_card_of_injective _ (injective_torsionRoot π L m)
    _ = p.roots.toFinset.card := Nat.card_eq_finsetCard _
    _ ≤ Multiset.card p.roots := p.roots.toFinset_card_le
    _ ≤ p.natDegree := card_roots' p
    _ = Fintype.card 𝓀[K] ^ m := hdeg

/-- The transfer of a torsion point to the standard series, as an injection. -/
theorem injective_transferTorsion (f : 𝓕 π) (m : ℕ) :
    Function.Injective (fun x : torsion f L m =>
      (⟨transferPoint (standardSeries π) f L x.1,
        transferPoint_mem_torsion (standardSeries π) f L x.2⟩ :
          torsion (standardSeries π) L m)) := by
  intro a b hab
  apply Subtype.ext
  have h := congrArg Subtype.val hab
  simpa only [transferPoint_transferPoint] using
    congrArg (transferPoint f (standardSeries π) L) h

/-- Finitely many torsion points of a given level, for any `f : 𝓕 π`. -/
theorem finite_torsion (f : 𝓕 π) (m : ℕ) : Finite (torsion f L m) :=
  haveI := finite_torsion_std π L m
  Finite.of_injective _ (injective_transferTorsion π L f m)

/-- **At most `q^m` torsion points of level `m`, for any `f : 𝓕 π`** — transfer the standard-series
bound along the canonical isomorphism `[1]_{f,g}`. -/
theorem card_torsion_le (f : 𝓕 π) (m : ℕ) :
    Nat.card (torsion f L m) ≤ Fintype.card 𝓀[K] ^ m := by
  haveI := finite_torsion_std π L m
  exact (Nat.card_le_card_of_injective _ (injective_transferTorsion π L f m)).trans
    (card_torsion_le_std π L m)
end Card

end FormalGroup.LubinTate

end
