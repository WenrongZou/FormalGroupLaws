module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.ValuativeRel
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology

/-!
# `ℚ_[p]` as a nonarchimedean local field (via `ValuativeRel`)

Mathlib already equips `ℚ_[p]` with a `ValuativeRel` structure, induced by `Padic.mulValuation`
(see `Mathlib/NumberTheory/Padics/ValuativeRel.lean`), together with the `Compatible`,
`IsNontrivial` and `IsRankLeOne` instances. What is still missing is the comparison with the
`p`-adic metric topology; this file supplies it.

## Main results

* `Padic.norm_lt_zpow_iff_mulValuation_lt_exp` — the dictionary `‖x‖ < p ^ m ↔ v x < exp m`
  between the `p`-adic norm and `Padic.mulValuation`.
* `instance : IsValuativeTopology ℚ_[p]` — the `p`-adic metric topology is the valuative topology.
* `instance : IsNonarchimedeanLocalField ℚ_[p]` — assembles the above with the (already available)
  `LocallyCompactSpace ℚ_[p]`.
-/

public section

open Metric Filter Valuation MonoidWithZeroHom MonoidWithZeroHom.ValueGroup₀ WithZero

namespace Padic

variable {p : ℕ} [Fact p.Prime]

/-- The dictionary between the `p`-adic norm and `Padic.mulValuation`: the metric ball of radius
`p ^ m` is the valuation ball of radius `exp m`. -/
lemma norm_lt_zpow_iff_mulValuation_lt_exp (x : ℚ_[p]) (m : ℤ) :
    ‖x‖ < (p : ℝ) ^ m ↔ mulValuation x < exp m := by
  have hpp : p.Prime := Fact.out
  have h1p : (1 : ℝ) < p := mod_cast hpp.one_lt
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using zpow_pos (by positivity) m
  · have hv : mulValuation x = exp (-x.valuation) := by simp [mulValuation_toFun, hx]
    rw [norm_eq_zpow_neg_valuation hx, zpow_lt_zpow_iff_right₀ h1p, hv, exp_lt_exp]

/-- Comparing `p`-adic norms is the same as comparing `Padic.mulValuation`s. -/
lemma norm_lt_norm_iff_mulValuation_lt {x y : ℚ_[p]} (hy : y ≠ 0) :
    ‖x‖ < ‖y‖ ↔ mulValuation x < mulValuation y := by
  have hvy : mulValuation (p := p) y ≠ 0 := by simp [mulValuation_toFun, hy]
  rw [norm_eq_zpow_log_mulValuation hy, norm_lt_zpow_iff_mulValuation_lt_exp, exp_log hvy]

instance : IsValuativeTopology ℚ_[p] := by
  have hpp : p.Prime := Fact.out
  refine IsValuativeTopology.of_zero (fun s => ?_)
  -- Bridge the abstract `ValueGroupWithZero`-indexed neighbourhood basis to `mulValuation`.
  have key := ((mulValuation (p := p)).exists_setOfPred_restrict_le_iff 0 s).symm
  simp only [sub_zero] at key
  rw [Metric.mem_nhds_iff, key]
  constructor
  · -- A metric ball `‖·‖ < ε` contains a valuation ball `‖·‖ < ‖p ^ n‖` for large `n`.
    intro ⟨ε, hε, hball⟩
    have hp1 : (p : ℝ)⁻¹ < 1 := by
      rw [inv_lt_one₀ (mod_cast hpp.pos)]
      exact_mod_cast hpp.one_lt
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp1
    set a : ℚ_[p] := (p : ℚ_[p]) ^ n with ha
    have ha0 : a ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Nat.cast_ne_zero (R := ℚ_[p])).mpr hpp.pos.ne')
    have hnorma : ‖a‖ < ε := by
      rw [ha, norm_p_pow,
        show ((p : ℝ) ^ (-(n : ℤ))) = ((p : ℝ)⁻¹) ^ n by rw [zpow_neg, zpow_natCast, inv_pow]]
      exact hn
    have hrne : mulValuation.restrict a ≠ 0 := by
      refine fun h => ha0 ?_
      have : mulValuation a = 0 := by rw [← embedding_restrict mulValuation a, h, map_zero]
      simpa [mulValuation_toFun] using this
    refine ⟨Units.mk0 (mulValuation.restrict a) hrne, fun z hz => hball ?_⟩
    simp only [Set.mem_ofPred_eq, Units.val_mk0] at hz
    rw [restrict_lt_iff_lt_embedding] at hz
    rw [mem_ball_zero_iff]
    have hlt : mulValuation z < mulValuation a := by
      rw [← embedding_restrict mulValuation a]; exact hz
    exact ((norm_lt_norm_iff_mulValuation_lt ha0).mpr hlt).trans hnorma
  · -- Conversely, a valuation ball `v · < γ` is the metric ball of radius `p ^ log γ`.
    rintro ⟨γ, hγ⟩
    have hne : embedding γ.val ≠ 0 := by simp only [ne_eq, map_eq_zero]; exact γ.ne_zero
    refine ⟨(p : ℝ) ^ (log (embedding γ.val)), zpow_pos (by exact_mod_cast hpp.pos) _,
      fun z hz => hγ ?_⟩
    rw [mem_ball_zero_iff, norm_lt_zpow_iff_mulValuation_lt_exp, exp_log hne] at hz
    simpa only [Set.mem_ofPred_eq, restrict_lt_iff_lt_embedding] using hz

/-- `ℚ_[p]` is a nonarchimedean local field. -/
instance : IsNonarchimedeanLocalField ℚ_[p] where

instance : LocallyCompactSpace ℚ_[p] := by exact WeaklyLocallyCompactSpace.locallyCompactSpace

end Padic
