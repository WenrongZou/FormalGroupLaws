module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology

/-!
# `ℚ_[p]` as a nonarchimedean local field (via `ValuativeRel`)

The field of `p`-adic numbers `ℚ_[p]` is already a complete, locally compact, nontrivially
normed field with an ultrametric norm. This file records the `ValuativeRel` structure induced by
that norm and shows it makes `ℚ_[p]` an `IsNonarchimedeanLocalField`.

## Main definitions / instances

* `Padic.normValuation : Valuation ℚ_[p] ℝ≥0` — the `ℝ≥0`-valued valuation `x ↦ ‖x‖₊`, whose
  triangle inequality is the ultrametric inequality (`IsUltrametricDist`).
* `instance : ValuativeRel ℚ_[p]` — the valuative relation `x ≤ᵥ y ↔ ‖x‖ ≤ ‖y‖`, obtained from
  `normValuation` via `ValuativeRel.ofValuation`; `normValuation` is `Compatible` with it.
* `instance : ValuativeRel.IsNontrivial ℚ_[p]` — witnessed by `p` (`0 < ‖p‖ < 1`).
* `instance : IsValuativeTopology ℚ_[p]` — the `p`-adic metric topology is the valuative topology.
* `instance : IsNonarchimedeanLocalField ℚ_[p]` — assembles the above with the (already available)
  `LocallyCompactSpace ℚ_[p]`.

Everything is built directly from the norm; the `Valued`/`Valued.v` API is never used.
-/

open scoped NNReal
open Metric Filter Valuation MonoidWithZeroHom MonoidWithZeroHom.ValueGroup₀

namespace Padic

variable {p : ℕ} [Fact p.Prime]

/-- The valuation on `ℚ_[p]` given by the `p`-adic absolute value, valued in `ℝ≥0`. Its
subadditivity is the ultrametric (strong triangle) inequality. -/
noncomputable def normValuation : Valuation ℚ_[p] ℝ≥0 where
  toFun x := ‖x‖₊
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by simp [nnnorm_mul]
  map_add_le_max' x y := IsUltrametricDist.nnnorm_add_le_max x y

@[simp] lemma normValuation_apply (x : ℚ_[p]) : normValuation x = ‖x‖₊ := rfl

/-- The valuative relation on `ℚ_[p]`: `x ≤ᵥ y ↔ ‖x‖ ≤ ‖y‖`. -/
noncomputable instance : ValuativeRel ℚ_[p] := ValuativeRel.ofValuation normValuation

instance instCompat : (normValuation (p := p)).Compatible :=
  Valuation.Compatible.ofValuation normValuation

instance : ValuativeRel.IsNontrivial ℚ_[p] := by
  have hpp : p.Prime := Fact.out
  rw [ValuativeRel.isNontrivial_iff_isNontrivial (normValuation (p := p))]
  refine ⟨(p : ℚ_[p]), ?_, ?_⟩
  · simp only [normValuation_apply, ne_eq, nnnorm_eq_zero]
    exact_mod_cast (Nat.cast_ne_zero (R := ℚ_[p])).mpr hpp.pos.ne'
  · have h1 : ‖(p : ℚ_[p])‖₊ < 1 := by
      rw [← NNReal.coe_lt_coe]; simpa using norm_p_lt_one (p := p)
    simpa only [normValuation_apply] using h1.ne

instance : IsValuativeTopology ℚ_[p] := by
  have hpp : p.Prime := Fact.out
  refine IsValuativeTopology.of_zero (fun s => ?_)
  -- Bridge the abstract `ValueGroupWithZero`-indexed neighbourhood basis to `normValuation`.
  have key := ((normValuation (p := p)).exists_setOf_restrict_le_iff 0 s).symm
  simp only [sub_zero] at key
  rw [Metric.mem_nhds_iff, key]
  constructor
  · -- A metric ball `‖·‖ < ε` contains a valuation ball `‖·‖ < ‖p ^ n‖` for large `n`.
    rintro ⟨ε, hε, hball⟩
    have hp1 : (p : ℝ)⁻¹ < 1 := by
      rw [inv_lt_one₀ (by exact_mod_cast hpp.pos)]; exact_mod_cast hpp.one_lt
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp1
    set a : ℚ_[p] := (p : ℚ_[p]) ^ n with ha
    have ha0 : a ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Nat.cast_ne_zero (R := ℚ_[p])).mpr hpp.pos.ne')
    have hnorma : ‖a‖ < ε := by
      rw [ha, norm_p_pow,
        show ((p : ℝ) ^ (-(n : ℤ))) = ((p : ℝ)⁻¹) ^ n by rw [zpow_neg, zpow_natCast, inv_pow]]
      exact hn
    have hrne : normValuation.restrict a ≠ 0 := by
      refine fun h => ha0 ?_
      have : normValuation a = 0 := by rw [← embedding_restrict normValuation a, h, map_zero]
      simpa [normValuation_apply] using this
    refine ⟨Units.mk0 (normValuation.restrict a) hrne, fun z hz => hball ?_⟩
    simp only [Set.mem_setOf_eq, Units.val_mk0] at hz
    rw [restrict_lt_iff_lt_embedding] at hz
    rw [mem_ball_zero_iff]
    have hlt : normValuation z < normValuation a := by
      rw [← embedding_restrict normValuation a]; exact hz
    have : ‖z‖₊ < ‖a‖₊ := by simpa [normValuation_apply] using hlt
    calc ‖z‖ < ‖a‖ := by exact_mod_cast this
      _ < ε := hnorma
  · -- Conversely, a valuation ball `‖·‖ < γ` is the metric ball of radius `γ`.
    rintro ⟨γ, hγ⟩
    refine ⟨((embedding γ.val : ℝ≥0) : ℝ), ?_, fun z hz => hγ ?_⟩
    · have hne : embedding γ.val ≠ 0 := by simp only [ne_eq, map_eq_zero]; exact γ.ne_zero
      exact_mod_cast hne.bot_lt
    · rw [mem_ball_zero_iff] at hz
      simp only [Set.mem_setOf_eq]
      rw [restrict_lt_iff_lt_embedding]
      have : ‖z‖₊ < embedding γ.val := by rw [← NNReal.coe_lt_coe]; exact_mod_cast hz
      simpa [normValuation_apply] using this

/-- `ℚ_[p]` is a nonarchimedean local field. -/
instance : IsNonarchimedeanLocalField ℚ_[p] where

end Padic
