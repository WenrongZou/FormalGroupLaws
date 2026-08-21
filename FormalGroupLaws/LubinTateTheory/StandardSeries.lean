module

public import FormalGroupLaws.LubinTateTheory.Basic

/-!
# The standard Lubin–Tate series `f(X) = πX + X^q`

The concrete *polynomial* member of `𝓕 π` used throughout Lubin–Tate 1965. A general `f : 𝓕 π` is
only a power series; the standard one is what makes `f^{(n)}(X)/f^{(n-1)}(X)` a polynomial, and
hence the Eisenstein argument behind Theorem 2(e) possible. Its existence also shows that `𝓕 π` is
nonempty, so the theory is not vacuous.
-/

@[expose] public section

noncomputable section

open ValuativeRel MvPowerSeries Classical Finsupp

namespace FormalGroup.LubinTate

section

variable {K : Type*} [Field K] [ValuativeRel K]
  [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]

variable {π : (valuation K).Uniformizer}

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

end

end FormalGroup.LubinTate
