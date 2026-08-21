module

public import FormalGroupLaws.LubinTateTheory.StandardSeries
public import Mathlib.RingTheory.Ideal.Quotient.Index

/-!
# Counting in `𝒪[K] / 𝓂[K]^n`

The residue counts behind the surjectivity half of Theorem 2(e):

* `card_quotient_pow` : `|𝒪[K]/𝓂[K]^n| = q^n`, where `q = |𝓀[K]|`.

The proof is the standard dévissage: `𝓂^n/𝓂^{n+1} ≅ 𝒪[K]/𝓂[K]` via multiplication by `π^n`
(`mulPowMkQ`, `ker_mulPowMkQ`, `range_mulPowMkQ`), so each step of the filtration multiplies the
cardinality by `q`. Finiteness of the quotients is `Ideal.finite_quotient_pow`.

Together with Theorem 2(b) this gives `|Λ_{f,m}| = q^m`, hence `(q-1)q^n` primitive points of
level `n+1` — the number that must be matched against the degree `(q-1)q^n` of the Eisenstein
polynomial (`FormalGroupLaws.LubinTateTheory.TorsionRoots`).
-/

@[expose] public section

open ValuativeRel

namespace FormalGroup.LubinTate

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

end FormalGroup.LubinTate
