module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# Normed structure on a nonarchimedean local field (via `ValuativeRel`)

A nonarchimedean local field `K` carries a rank-one valuation, so `valuation K` has a
`Valuation.RankOne` instance (already a mathlib instance for
`[ValuativeRel.IsNontrivial K] [ValuativeRel.IsRankLeOne K]`, both of which a local field has), and
hence a rank-one norm `(valuation K).norm x = RankOne.hom ((valuation K).restrict x)`.

This file endows `K` with the corresponding `NormedField` instance (`instNormedField`), built
**directly from `valuation K` (never `Valued.v`)** — the `ValuativeRel`-native analogue of
`Valued.toNormedField`. Its uniformity is the ambient `IsValuativeTopology` one, so it is not a
topology diamond. `norm_le_one_iff_val` records that the closed unit ball is the ring of integers.

This is a step towards the bridge `valuation ↔ spectralNorm` used to prove uniqueness of the
valuation extension. -/

@[expose] public section

open ValuativeRel

namespace ValuativeRel

variable {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsNonarchimedeanLocalField K]

open scoped NNReal
open Filter Set Topology

/-- The `NormedField` structure on a nonarchimedean local field `K`, built directly from
`valuation K` (the rank-one norm `(valuation K).norm`), **without `Valued.v`**. Its uniformity is
the ambient one (`IsValuativeTopology`), so this is not a topology diamond. This is the
`ValuativeRel`-native analogue of `Valued.toNormedField`.

Provided as a `def` (not a global instance) so that it does not clash with other `NormedField`
structures one might put on `K` (e.g. the one induced from an extension `L / K` via
`NormedField.induced`); activate it with `letI`/`attribute [local instance]` where needed. -/
@[reducible]
noncomputable def normedField : NormedField K :=
  { (inferInstance : Field K) with
    norm := (valuation K).norm
    dist := fun x y => (valuation K).norm (x - y)
    dist_self := fun x => by
      rw [sub_self, Valuation.norm_def, map_zero]
      exact_mod_cast map_zero (Valuation.RankOne.hom (valuation K))
    dist_comm := fun x y => by simp only [Valuation.norm]; rw [← neg_sub, Valuation.map_neg]
    dist_triangle := fun x y z => by
      simp only [← sub_add_sub_cancel x y z]
      exact le_trans ((valuation K).norm_add_le _ _)
        (max_le_add_of_nonneg ((valuation K).norm_nonneg _) ((valuation K).norm_nonneg _))
    eq_of_dist_eq_zero := fun hxy => eq_of_sub_eq_zero ((valuation K).norm_eq_zero hxy)
    dist_eq := fun x y => by
      simp only [Valuation.norm]
      rw [← (valuation K).restrict.map_neg, neg_sub, sub_eq_add_neg, add_comm]
    norm_mul := fun x y => by
      rw [Valuation.norm_def, Valuation.norm_def, Valuation.norm_def, map_mul]
      exact_mod_cast map_mul (Valuation.RankOne.hom (valuation K)) ((valuation K).restrict x)
        ((valuation K).restrict y)
    toUniformSpace := inferInstance
    uniformity_dist := by
      haveI : Nonempty { ε : ℝ // ε > 0 } := nonempty_Ioi_subtype
      ext U
      rw [hasBasis_iff.mp ((valuation K).hasBasis_uniformity), iInf_subtype',
        mem_iInf_of_directed]
      · simp only [true_and, mem_principal, Subtype.exists, gt_iff_lt, exists_prop]
        refine ⟨fun ⟨ε, hε⟩ => ?_, fun ⟨r, hr_pos, hr⟩ => ?_⟩
        · set δ : ℝ≥0 := Valuation.RankOne.hom (valuation K) ε with hδ
          have hδ_pos : 0 < δ := by
            rw [hδ, ← map_zero (Valuation.RankOne.hom (valuation K))]
            exact Valuation.RankOne.strictMono (valuation K) (Units.zero_lt ε)
          use δ, hδ_pos
          apply subset_trans _ hε
          intro x hx
          simp only [mem_setOf_eq, Valuation.norm, hδ, NNReal.coe_lt_coe] at hx
          rw [mem_setOf, ← neg_sub, Valuation.map_neg]
          exact (Valuation.RankOne.strictMono (valuation K)).lt_iff_lt.mp hx
        · obtain ⟨u, hu⟩ := Real.exists_lt_of_strictMono
            (Valuation.RankOne.strictMono (valuation K)) hr_pos
          use u
          apply subset_trans _ hr
          intro x hx
          simp only [Valuation.norm, mem_setOf_eq]
          apply lt_trans _ hu
          rw [NNReal.coe_lt_coe, ← neg_sub, Valuation.map_neg]
          exact (Valuation.RankOne.strictMono (valuation K)).lt_iff_lt.mpr hx
      · simp only [Directed]
        intro x y
        use min x y
        simp only [le_principal_iff, mem_principal, setOf_subset_setOf, Prod.forall]
        exact ⟨fun a b hab => lt_of_lt_of_le hab (min_le_left _ _), fun a b hab =>
            lt_of_lt_of_le hab (min_le_right _ _)⟩ }

attribute [local instance] normedField

/-- The closed unit ball of the norm on a nonarchimedean local field is its ring of integers:
`‖x‖ ≤ 1 ↔ valuation K x ≤ 1` (equivalently `↔ x ∈ 𝒪[K]`). -/
theorem norm_le_one_iff_val {x : K} : ‖x‖ ≤ 1 ↔ valuation K x ≤ 1 := by
  show (valuation K).norm x ≤ 1 ↔ _
  rw [Valuation.norm_def, ← NNReal.coe_one, NNReal.coe_le_coe,
    ← map_one (Valuation.RankOne.hom (valuation K)),
    (Valuation.RankOne.strictMono (valuation K)).le_iff_le]
  exact (valuation K).restrict_le_one_iff

end ValuativeRel
