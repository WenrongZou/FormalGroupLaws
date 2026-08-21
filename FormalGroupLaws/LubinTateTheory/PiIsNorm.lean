module

public import FormalGroupLaws.LubinTateTheory.Basic
public import Mathlib.RingTheory.Norm.Basic

/-!
# Theorem 2(f): `π` is a norm from `L_{π,n}`

Corollary 2.2.8 of the reference: for `α ∈ Λ_{f,n}` primitive, `f^{(n)}(X)/f^{(n-1)}(X)` is monic
with constant coefficient `π`, and `N_{L/K}(-α) = π`.

The last clause is a general fact about power bases (`norm_neg_gen_eq_coeff_zero_minpoly`), proved
here, and the witness `-α` is named (`piNormWitness`) rather than left inside an existential. What
this development cannot supply is the *first* clause — that `L` is `K_{π,n} = K(α)` for a primitive
`α` whose minimal polynomial is the Eisenstein polynomial `f^{(n-1)}(X)^{q-1} + π` — so it is taken
as a hypothesis: a `PowerBasis K L` together with the value of its constant coefficient. (Note
also that the reference works with `f(X) = X^q + πX`, a *polynomial*, so that `f^{(n)}/f^{(n-1)}`
makes sense at all; for a general `f : 𝓕 π` it is only a power series.)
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

omit [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]
  [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension K L] [FiniteDimensional K L] in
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

omit [IsUniformAddGroup K] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
  [IsNonarchimedeanLocalField L] [ValuativeExtension K L] [FiniteDimensional K L] in
/-- **Theorem 2(f)**, verified for the explicit witness: if `α` generates `L` over `K` and its
minimal polynomial has constant coefficient `π` — which is what primitivity in `Λ_{f,n}` gives,
via the Eisenstein polynomial `f^{(n-1)}(X)^{q-1} + π` — then `N_{L/K}(-α) = π`. -/
theorem norm_piNormWitness (pb : PowerBasis K L)
    (hpb : (minpoly K pb.gen).coeff 0 = ((π : 𝒪[K]) : K)) :
    Algebra.norm K (piNormWitness L pb) = ((π : 𝒪[K]) : K) := by
  rw [piNormWitness, norm_neg_gen_eq_coeff_zero_minpoly, hpb]

omit [IsUniformAddGroup K] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
  [IsNonarchimedeanLocalField L] [ValuativeExtension K L] [FiniteDimensional K L] in
/-- **Theorem 2(f)**: `π` is a norm from `L_{π,n}/k`. -/
theorem theorem2_pi_isNorm (pb : PowerBasis K L)
    (hpb : (minpoly K pb.gen).coeff 0 = ((π : 𝒪[K]) : K)) :
    ∃ y : L, Algebra.norm K y = ((π : 𝒪[K]) : K) :=
  ⟨piNormWitness L pb, norm_piNormWitness L pb hpb⟩

end Extension

end

end FormalGroup.LubinTate
