module

public import Mathlib.Data.Nat.Choose.Lucas

@[expose] public section

/-!
# Binomial coefficients and prime powers

The contents of this file have been upstreamed to mathlib
(`Mathlib.Data.Nat.Choose.Lucas`, namespace `Choose`), which now provides:

* `Choose.eq_pow_multiplicity_of_choose_modEq_zero` / `..._nat`: if `p` is prime, `0 < n`, and
  `p ∣ n.choose i` for all `i ∈ Finset.Icc 1 (n - 1)`, then `n` is a power of `p`.
* `Choose.minFac_dvd_gcd_choose_of_isPrimePow`, `Choose.gcd_choose_eq_minFac_of_isPrimePow`,
  `Choose.gcd_choose_eq_one_of_not_isPrimePow`: the gcd of the middle binomial coefficients
  `n.choose i`, `1 ≤ i ≤ n - 1`, is `n.minFac` for a prime power `n` and `1` otherwise.

This file is kept as a re-export so that downstream modules can keep importing it.
-/
