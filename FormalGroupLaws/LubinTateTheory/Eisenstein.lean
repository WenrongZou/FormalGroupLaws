module

public import FormalGroupLaws.LubinTateTheory.StandardSeries
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Valuation.Integral

/-!
# The Eisenstein polynomial of the Lubin–Tate tower

For the *polynomial* Lubin–Tate series `f(X) = πX + X^q` (`stdPoly`, the polynomial avatar of
`standardSeries`), this file builds the iterates `f^{(n)}` (`iterPoly`) and factors them:

`f^{(n+1)}(X) = f^{(n)}(X) · g_n(X)`,  `g_n(X) = π + f^{(n)}(X)^{q-1}`  (`iterPoly_succ_eq_mul`)

and proves that `g_n` is **Eisenstein at `𝓂[K]`**, hence irreducible over `𝒪[K]` and over `K`
(`isEisensteinAt_gPoly`, `irreducible_gPoly`, `irreducible_map_gPoly`). Its degree is
`(q-1)q^n` (`natDegree_gPoly`).

This is step 2–3 of the proof of Theorem 2(e) surjectivity (`exists_algEquiv_smul_torsion`): a
primitive `π^{n+1}`-torsion point is a root of `g_n`, so it generates an extension of degree
exactly `(q-1)q^n = |U_K/U_K^{(n+1)}|`, which is what forces `Gal(K_{π,n+1}/K) ≅ (𝒪[K]/π^{n+1})ˣ`
to be *onto*.

The arithmetic input is the mod-`𝓂[K]` reduction `f^{(n)} ≡ X^{q^n}` (`map_iterPoly`), which makes
every non-leading coefficient of `g_n` divisible by `π`, together with `g_n(0) = π ∉ 𝓂[K]^2`
(`coeff_zero_gPoly`, `uniformizer_notMem_sq`).
-/

@[expose] public section

open ValuativeRel Polynomial

set_option linter.unusedSectionVars false

namespace FormalGroup.LubinTate

variable {K : Type*} [Field K] [ValuativeRel K]
  [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]

noncomputable section
set_option linter.unusedSectionVars false

variable (π : (valuation K).Uniformizer)

def stdPoly : Polynomial 𝒪[K] :=
  Polynomial.C (π : 𝒪[K]) * Polynomial.X + Polynomial.X ^ (Fintype.card 𝓀[K])

def iterPoly : ℕ → Polynomial 𝒪[K]
  | 0 => Polynomial.X
  | n + 1 => (stdPoly π).comp (iterPoly n)

@[simp] theorem iterPoly_zero : iterPoly π 0 = Polynomial.X := rfl

theorem iterPoly_succ (n : ℕ) :
    iterPoly π (n + 1)
      = Polynomial.C (π : 𝒪[K]) * iterPoly π n + (iterPoly π n) ^ (Fintype.card 𝓀[K]) := by
  simp [iterPoly, stdPoly]

theorem one_lt_q : 1 < Fintype.card 𝓀[K] := Fintype.one_lt_card

theorem degree_C_mul_X_lt : (Polynomial.C (π : 𝒪[K]) * Polynomial.X).degree
    < (Polynomial.X ^ (Fintype.card 𝓀[K]) : Polynomial 𝒪[K]).degree := by
  have h1 : (Polynomial.C (π : 𝒪[K]) * Polynomial.X).degree ≤ 1 := by
    refine (degree_mul_le _ _).trans ?_
    have : (Polynomial.C (π : 𝒪[K])).degree ≤ 0 := degree_C_le
    calc (Polynomial.C (π : 𝒪[K])).degree + (Polynomial.X : Polynomial 𝒪[K]).degree
        ≤ 0 + (Polynomial.X : Polynomial 𝒪[K]).degree := by gcongr
      _ ≤ 1 := by simp [degree_X]
  refine lt_of_le_of_lt h1 ?_
  rw [degree_X_pow]
  exact_mod_cast one_lt_q

theorem monic_stdPoly : (stdPoly π).Monic :=
  (monic_X_pow _).add_of_right (degree_C_mul_X_lt π)

theorem natDegree_stdPoly : (stdPoly π).natDegree = Fintype.card 𝓀[K] := by
  rw [stdPoly, natDegree_add_eq_right_of_degree_lt (degree_C_mul_X_lt π), natDegree_X_pow]

theorem natDegree_iterPoly (n : ℕ) : (iterPoly π n).natDegree = (Fintype.card 𝓀[K]) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterPoly, natDegree_comp, ih, natDegree_stdPoly, pow_succ']

theorem monic_iterPoly (n : ℕ) : (iterPoly π n).Monic := by
  induction n with
  | zero => simp [monic_X]
  | succ n ih =>
    refine (monic_stdPoly π).comp ih ?_
    rw [natDegree_iterPoly]
    positivity

theorem coeff_zero_iterPoly (n : ℕ) : (iterPoly π n).coeff 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hq0 : Fintype.card 𝓀[K] ≠ 0 := by have := one_lt_q (K := K); omega
    rw [iterPoly_succ, coeff_add, coeff_C_mul, ih, mul_zero, coeff_zero_eq_eval_zero, eval_pow,
      ← coeff_zero_eq_eval_zero, ih, zero_pow hq0, _root_.add_zero]

theorem uniformizer_mem_maximalIdeal : (π : 𝒪[K]) ∈ (𝓂[K] : Ideal 𝒪[K]) :=
  (IsLocalRing.mem_maximalIdeal _).mpr π.2.not_isUnit

theorem map_iterPoly (n : ℕ) :
    (iterPoly π n).map (Ideal.Quotient.mk (𝓂[K] : Ideal 𝒪[K]))
      = Polynomial.X ^ (Fintype.card 𝓀[K] ^ n) := by
  have hπ : (Ideal.Quotient.mk (𝓂[K] : Ideal 𝒪[K])) (π : 𝒪[K]) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (uniformizer_mem_maximalIdeal π)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterPoly_succ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hπ,
      Polynomial.map_pow, ih, map_zero, zero_mul, _root_.zero_add, ← pow_mul, ← pow_succ]

/-- `g_{n+1}(X) = π + f^{(n)}(X)^{q-1}`, the Eisenstein factor of `f^{(n+1)}/f^{(n)}`. -/
def gPoly (n : ℕ) : Polynomial 𝒪[K] :=
  Polynomial.C (π : 𝒪[K]) + (iterPoly π n) ^ (Fintype.card 𝓀[K] - 1)

theorem iterPoly_succ_eq_mul (n : ℕ) : iterPoly π (n + 1) = iterPoly π n * gPoly π n := by
  have hq : 1 ≤ Fintype.card 𝓀[K] := (one_lt_q (K := K)).le
  rw [iterPoly_succ, gPoly, mul_add, mul_comm (iterPoly π n) (Polynomial.C (π : 𝒪[K])),
    ← pow_succ']
  congr 2
  omega

theorem natDegree_pow_iterPoly (n : ℕ) :
    ((iterPoly π n) ^ (Fintype.card 𝓀[K] - 1)).natDegree
      = (Fintype.card 𝓀[K] - 1) * Fintype.card 𝓀[K] ^ n := by
  rw [(monic_iterPoly π n).natDegree_pow, natDegree_iterPoly]

theorem natDegree_pow_iterPoly_pos (n : ℕ) :
    0 < ((iterPoly π n) ^ (Fintype.card 𝓀[K] - 1)).natDegree := by
  rw [natDegree_pow_iterPoly]
  have hq := one_lt_q (K := K)
  exact Nat.mul_pos (by omega) (pow_pos (by omega) n)

theorem degree_C_lt_pow_iterPoly (n : ℕ) :
    (Polynomial.C (π : 𝒪[K])).degree < ((iterPoly π n) ^ (Fintype.card 𝓀[K] - 1)).degree := by
  refine lt_of_le_of_lt degree_C_le ?_
  rw [degree_eq_natDegree ((monic_iterPoly π n).pow _).ne_zero]
  exact_mod_cast natDegree_pow_iterPoly_pos π n

theorem monic_gPoly (n : ℕ) : (gPoly π n).Monic :=
  ((monic_iterPoly π n).pow _).add_of_right (degree_C_lt_pow_iterPoly π n)

theorem natDegree_gPoly (n : ℕ) :
    (gPoly π n).natDegree = (Fintype.card 𝓀[K] - 1) * Fintype.card 𝓀[K] ^ n := by
  rw [gPoly, natDegree_add_eq_right_of_degree_lt (degree_C_lt_pow_iterPoly π n),
    natDegree_pow_iterPoly]

theorem map_gPoly (n : ℕ) :
    (gPoly π n).map (Ideal.Quotient.mk (𝓂[K] : Ideal 𝒪[K]))
      = Polynomial.X ^ ((Fintype.card 𝓀[K] - 1) * Fintype.card 𝓀[K] ^ n) := by
  have hπ : (Ideal.Quotient.mk (𝓂[K] : Ideal 𝒪[K])) (π : 𝒪[K]) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (uniformizer_mem_maximalIdeal π)
  rw [gPoly, Polynomial.map_add, Polynomial.map_C, hπ, Polynomial.map_pow, map_iterPoly, map_zero,
    _root_.zero_add, ← pow_mul, mul_comm]

theorem coeff_zero_gPoly (n : ℕ) : (gPoly π n).coeff 0 = (π : 𝒪[K]) := by
  have hq := one_lt_q (K := K)
  rw [gPoly, coeff_add, coeff_C_zero, coeff_zero_eq_eval_zero, eval_pow,
    ← coeff_zero_eq_eval_zero, coeff_zero_iterPoly, zero_pow (by omega), _root_.add_zero]

theorem uniformizer_notMem_sq : (π : 𝒪[K]) ∉ (𝓂[K] : Ideal 𝒪[K]) ^ 2 := by
  intro hmem
  rw [maximalIdeal_eq_span π, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  have hπ0 : (π : 𝒪[K]) ≠ 0 := by
    intro h
    exact π.ne_zero (congrArg Subtype.val h)
  have h1 : (π : 𝒪[K]) * 1 = (π : 𝒪[K]) * ((π : 𝒪[K]) * t) :=
    calc (π : 𝒪[K]) * 1 = (π : 𝒪[K]) := mul_one _
      _ = (π : 𝒪[K]) ^ 2 * t := ht
      _ = (π : 𝒪[K]) * ((π : 𝒪[K]) * t) := by ring
  exact π.2.not_isUnit (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hπ0 h1).symm)

theorem isEisensteinAt_gPoly (n : ℕ) :
    (gPoly π n).IsEisensteinAt (𝓂[K] : Ideal 𝒪[K]) where
  leading := by
    rw [(monic_gPoly π n).leadingCoeff]
    exact fun h => (IsLocalRing.maximalIdeal.isMaximal 𝒪[K]).ne_top ((Ideal.eq_top_iff_one _).mpr h)
  mem {i} hi := by
    have h := congrArg (fun p => Polynomial.coeff p i) (map_gPoly π n)
    simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow] at h
    rw [natDegree_gPoly] at hi
    rw [if_neg (by omega)] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  notMem := by
    rw [coeff_zero_gPoly]
    exact uniformizer_notMem_sq π

theorem irreducible_gPoly (n : ℕ) : Irreducible (gPoly π n) :=
  (isEisensteinAt_gPoly π n).irreducible
    (IsLocalRing.maximalIdeal.isMaximal 𝒪[K]).isPrime
    (monic_gPoly π n).isPrimitive
    (by
      rw [natDegree_gPoly]
      have hq := one_lt_q (K := K)
      exact Nat.mul_pos (by omega) (pow_pos (by omega) n))

/-- `𝒪[K]` is integrally closed in `K` (it is a valuation ring). Not found by instance search
because `𝒪[K]` is not syntactically `(valuation K).integer`. -/
instance instIsIntegrallyClosed_integer : IsIntegrallyClosed 𝒪[K] :=
  (Valuation.integer.integers (valuation K)).isIntegrallyClosed

/-- **The Eisenstein factor is irreducible over `K`**, so it is the minimal polynomial of any of
its roots. -/
theorem irreducible_map_gPoly (n : ℕ) :
    Irreducible ((gPoly π n).map (algebraMap 𝒪[K] K)) :=
  ((monic_gPoly π n).irreducible_iff_irreducible_map_fraction_map).mp (irreducible_gPoly π n)

/-! ### The bridge to the power-series world

`[π^n]_f` for the *standard* series `f` is exactly the iterate `f^{(n)}`, as a power series. This
is what lets the Eisenstein analysis above speak about Lubin–Tate torsion. -/

/-- Coercing a composition of polynomials is substitution of power series. -/
theorem coe_polynomial_comp {R : Type*} [CommRing R] (p q : Polynomial R) (hq : q.coeff 0 = 0) :
    ((p.comp q : Polynomial R) : PowerSeries R)
      = PowerSeries.subst (q : PowerSeries R) (p : PowerSeries R) := by
  have hsub : PowerSeries.HasSubst (q : PowerSeries R) := by
    refine PowerSeries.HasSubst.of_constantCoeff_zero' ?_
    simpa using hq
  rw [PowerSeries.subst_coe hsub, Polynomial.comp_eq_aeval]
  exact (Polynomial.aeval_algHom_apply (Polynomial.coeToPowerSeries.algHom R) q p).symm

/-- `stdPoly` is the polynomial avatar of `standardSeries`. -/
theorem coe_stdPoly : ((stdPoly π : Polynomial 𝒪[K]) : PowerSeries 𝒪[K])
    = (standardSeries π).toPowerSeries := by
  simp [stdPoly, standardSeries]

/-- **`[π^n]_f = f^{(n)}`** for the standard series: Theorem 1's `SMul_pi` (11) and `SMul_tower`
(9), read through the polynomial iterate. -/
theorem smul_pow_uniformizer_eq_iterPoly (n : ℕ) :
    (SMul (standardSeries π) (standardSeries π) ((π : 𝒪[K]) ^ n)).toPowerSeries
      = ((iterPoly π n : Polynomial 𝒪[K]) : PowerSeries 𝒪[K]) := by
  induction n with
  | zero => simpa using SMul_one (standardSeries π)
  | succ n ih =>
    have hstep := SMul_tower (f := standardSeries π) (g := standardSeries π)
      (h := standardSeries π) (a := (π : 𝒪[K])) (b := (π : 𝒪[K]) ^ n)
    rw [iterPoly, coe_polynomial_comp _ _ (coeff_zero_iterPoly π n), coe_stdPoly, ← ih,
      pow_succ', ← SMul_pi (standardSeries π)]
    exact hstep.symm

end

end FormalGroup.LubinTate
