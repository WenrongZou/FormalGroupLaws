module

public import FormalGroupLaws.LubinTateTheory.Counting
public import FormalGroupLaws.LubinTateTheory.TorsionStructure

/-!
# Counting the Lubin–Tate torsion

From Theorem 2(b) (`theorem2_torsion_iso`) and `card_quotient_pow`:

* `card_torsion` : `|Λ_{f,m}| = q^m`;
* `ncard_primitiveTorsion` : there are `(q-1)q^n` **primitive** points of level `n+1`
  (those in `Λ_{f,n+1}` but not in `Λ_{f,n}`) — the same number as the degree of the Eisenstein
  polynomial `g_n` (`natDegree_gPoly`) and as `|U_K/U_K^{(n+1)}|`;
* `exists_primitiveTorsion` : primitive points exist.

Everything is indexed by the level `n` of `IsLubinTateField f L n`: only the levels `m ≤ n` that
`L` actually contains are counted. (Dropping that bound is exactly what made the earlier version
of Theorem 2(b) inconsistent with `[L:K] < ∞`.)
-/

@[expose] public section

open ValuativeRel

namespace FormalGroup.LubinTate

variable {K : Type*} [Field K] [ValuativeRel K]
  [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]

set_option linter.unusedSectionVars false

variable {π : (valuation K).Uniformizer} (f : 𝓕 π)
variable (L : Type*) [Field L] [Algebra K L] [ValuativeRel L] [UniformSpace L]
  [IsUniformAddGroup L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
  [FiniteDimensional K L]

variable {n : ℕ} [IsLubinTateField f L n]

/-- **`|Λ_{f,m}| = q^m`** for every level `m` that `L` actually contains, from Theorem 2(b) and
`card_quotient_pow`. -/
theorem card_torsion {m : ℕ} (hm : m ≤ n) :
    Nat.card (torsion f L m) = Fintype.card 𝓀[K] ^ m := by
  obtain ⟨e⟩ := theorem2_torsion_iso f L hm
  rw [Nat.card_congr e.toEquiv, ← maximalIdeal_pow_eq_span π m, card_quotient_pow]

theorem finite_torsion {m : ℕ} (hm : m ≤ n) : Finite (torsion f L m) := by
  have h := card_torsion f L hm
  have hq : 0 < Fintype.card 𝓀[K] ^ m :=
    pow_pos (by have := Fintype.one_lt_card (α := 𝓀[K]); omega) m
  exact Nat.finite_of_card_ne_zero (by omega)

/-- The **primitive** points of level `m+1`: in `Λ_{f,m+1}` but not in `Λ_{f,m}`. -/
def primitiveTorsion (m : ℕ) : Set (Point f L) :=
  (torsion f L (m + 1) : Set (Point f L)) \ (torsion f L m : Set (Point f L))

/-- **There are `(q-1)q^m` primitive points of level `m+1`** — the same number as the degree of
the Eisenstein polynomial `g_m`, and as `|U_K/U_K^{(m+1)}|`. -/
theorem ncard_primitiveTorsion {m : ℕ} (hm : m + 1 ≤ n) :
    (primitiveTorsion f L m).ncard = (Fintype.card 𝓀[K] - 1) * Fintype.card 𝓀[K] ^ m := by
  have hsub : (torsion f L m : Set (Point f L)) ⊆ (torsion f L (m + 1) : Set (Point f L)) :=
    torsion_mono f L (Nat.le_succ m)
  have hfin : (torsion f L m : Set (Point f L)).Finite :=
    Set.finite_coe_iff.mp (finite_torsion f L (le_trans (Nat.le_succ m) hm))
  have hcard : ∀ k, k ≤ n → (torsion f L k : Set (Point f L)).ncard = Fintype.card 𝓀[K] ^ k := by
    intro k hk
    rw [← Nat.card_coe_set_eq]
    exact card_torsion f L hk
  rw [primitiveTorsion, Set.ncard_sdiff hsub hfin, hcard _ hm,
    hcard _ (le_trans (Nat.le_succ m) hm), pow_succ, Nat.sub_mul, one_mul, mul_comm]

/-- A primitive point of level `m+1` exists. -/
theorem exists_primitiveTorsion {m : ℕ} (hm : m + 1 ≤ n) : ∃ x, x ∈ primitiveTorsion f L m := by
  have hq := Fintype.one_lt_card (α := 𝓀[K])
  have hpos : 0 < (primitiveTorsion f L m).ncard := by
    rw [ncard_primitiveTorsion f L hm]
    exact Nat.mul_pos (by omega) (pow_pos (by omega) m)
  exact Set.nonempty_of_ncard_ne_zero hpos.ne'

end FormalGroup.LubinTate
