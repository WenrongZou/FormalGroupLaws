module

public import FormalGroupLaws.LubinTateTheory.TorsionCard
public import FormalGroupLaws.LubinTateTheory.Counting

/-!
# Theorem 2(b): `Λ_{f,m} ≅ A/π^m`

**Proved**, for every level `m ≤ n` that the Lubin–Tate field `L = K_{π,n}` contains.

The two halves:

* *at least* `𝒪[K]/π^m`: the exactness clause of `IsLubinTateField` supplies a torsion point of
  exact level `n` (`exists_exact_level_point`), hence of every level `m ≤ n` after multiplying by
  `π^{n-m}` (`exists_exact_level_point_le`); such a point has annihilator exactly `(π^m)`
  (`smul_eq_zero_iff_of_exact_level`: in the DVR `𝒪[K]` the annihilator ideal is `(π^k)` for some
  `k`, and the two level conditions squeeze `k = m`), so `a ↦ a • x` embeds `𝒪[K]/π^m`;
* *at most* `q^m` elements, since distinct torsion points are distinct roots of `f^{(m)}`
  (`card_torsion_le`).

As `|𝒪[K]/π^m| = q^m` (`card_quotient_pow`), the embedding is onto.
-/

@[expose] public section

noncomputable section

open ValuativeRel

namespace FormalGroup.LubinTate

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] [ValuativeRel K]
  [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]
variable {π : (valuation K).Uniformizer} (f : 𝓕 π)
variable (L : Type*) [Field L] [Algebra K L] [ValuativeRel L] [UniformSpace L]
  [IsUniformAddGroup L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
  [FiniteDimensional K L]

variable (π) in
theorem irreducible_uniformizer : Irreducible (π : 𝒪[K]) := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
  exact maximalIdeal_eq_span π

/-- **The annihilator of a torsion point of exact level `m` is exactly `(π^m)`.** In the DVR
`𝒪[K]` the annihilator is `(π^k)` for some `k`; it contains `π^m` and not `π^{m-1}`. -/
theorem smul_eq_zero_iff_of_exact_level {m : ℕ} {x : Point f L} (hx : x ∈ torsion f L m)
    (hx' : ∀ j < m, x ∉ torsion f L j) (a : 𝒪[K]) :
    a • x = 0 ↔ (π : 𝒪[K]) ^ m ∣ a := by
  -- the annihilator ideal of `x`
  set I : Ideal 𝒪[K] :=
    { carrier := {a : 𝒪[K] | a • x = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at *
        rw [add_smul, ha, hb]
        exact _root_.add_zero (0 : Point f L)
      zero_mem' := by simp only [Set.mem_setOf_eq]; rw [zero_smul]
      smul_mem' := fun c {a} ha => by
        simp only [Set.mem_setOf_eq] at *
        rw [smul_eq_mul, mul_smul, ha, point_smul_zero] } with hI
  have hmemI : ∀ b : 𝒪[K], b ∈ I ↔ b • x = 0 := fun b => Iff.rfl
  have hπm : (π : 𝒪[K]) ^ m ∈ I := (hmemI _).mpr ((mem_torsion_iff f L m x).mp hx)
  suffices hspan : I = Ideal.span {(π : 𝒪[K]) ^ m} by
    rw [← hmemI, hspan, Ideal.mem_span_singleton]
  -- I is a nonzero ideal of a DVR, hence `(π^k)`
  have hIne : I ≠ ⊥ := by
    intro hbot
    have hπ0 : ((π : 𝒪[K]) ^ m) ≠ 0 :=
      pow_ne_zero _ (fun h => π.ne_zero (congrArg Subtype.val h))
    rw [hbot, Ideal.mem_bot] at hπm
    exact hπ0 hπm
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hIne
    (irreducible_uniformizer π)
  -- k ≤ m since π^m ∈ I
  have hπ0 : ((π : 𝒪[K]) ^ m) ≠ 0 :=
    pow_ne_zero _ (fun h => π.ne_zero (congrArg Subtype.val h))
  have hkm : k ≤ m := by
    by_contra hlt
    push_neg at hlt
    rw [hk, Ideal.mem_span_singleton] at hπm
    obtain ⟨c, hc⟩ := hπm
    have hsplit : (π : 𝒪[K]) ^ k = (π : 𝒪[K]) ^ m * (π : 𝒪[K]) ^ (k - m) := by
      rw [← pow_add]
      congr 1
      omega
    have hone : (π : 𝒪[K]) ^ m * 1 = (π : 𝒪[K]) ^ m * ((π : 𝒪[K]) ^ (k - m) * c) := by
      rw [mul_one, ← mul_assoc, ← hsplit]
      exact hc
    have h1 := mul_left_cancel₀ hπ0 hone
    have hk1 : k - m = (k - m - 1) + 1 := by omega
    refine π.2.not_isUnit (IsUnit.of_mul_eq_one ((π : 𝒪[K]) ^ (k - m - 1) * c) ?_)
    calc (π : 𝒪[K]) * ((π : 𝒪[K]) ^ (k - m - 1) * c)
        = (π : 𝒪[K]) ^ ((k - m - 1) + 1) * c := by rw [pow_succ']; ring
      _ = (π : 𝒪[K]) ^ (k - m) * c := by rw [← hk1]
      _ = 1 := h1.symm
  -- and m ≤ k, else x would lie in a lower torsion level
  have hmk : m ≤ k := by
    by_contra hlt
    push_neg at hlt
    refine hx' k hlt ?_
    rw [mem_torsion_iff]
    refine (hmemI _).mp ?_
    rw [hk, Ideal.mem_span_singleton]
  rw [hk, le_antisymm hkm hmk]

variable {n : ℕ} [IsLubinTateField f L n]

/-- From the exactness of the level: a torsion point of **exact** level `n`. -/
theorem exists_exact_level_point :
    ∃ x ∈ torsion f L n, ∀ j < n, x ∉ torsion f L j := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨0, Submodule.zero_mem _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  · have hne := IsLubinTateField.torsion_lt (f := f) (L := L) (n := n) (n - 1) (by omega)
    have hle : torsion f L (n - 1) ≤ torsion f L n := torsion_mono f L (by omega)
    obtain ⟨x, hxmem, hxnot⟩ : ∃ x ∈ torsion f L n, x ∉ torsion f L (n - 1) := by
      by_contra hcon
      push_neg at hcon
      exact hne (le_antisymm hle (fun z hz => hcon z hz))
    refine ⟨x, hxmem, fun j hj hxj => hxnot ?_⟩
    exact torsion_mono f L (by omega) hxj

/-- **A torsion point of exact level `m`, for every `m ≤ n`**: push the level-`n` point down by
`π^{n-m}`. -/
theorem exists_exact_level_point_le {m : ℕ} (hm : m ≤ n) :
    ∃ x ∈ torsion f L m, ∀ j < m, x ∉ torsion f L j := by
  obtain ⟨y, hy, hy'⟩ := exists_exact_level_point f L (n := n)
  refine ⟨((π : 𝒪[K]) ^ (n - m)) • y, ?_, ?_⟩
  · rw [mem_torsion_iff, smul_smul, ← pow_add, show m + (n - m) = n by omega]
    exact (mem_torsion_iff f L n y).mp hy
  · intro j hj hmem
    rw [mem_torsion_iff, smul_smul, ← pow_add] at hmem
    refine hy' (j + (n - m)) (by omega) ?_
    rw [mem_torsion_iff]
    exact hmem

/-- **Theorem 2(b)**: `Λ_{f,m} ≅ 𝒪[K]/π^m` for every level `m ≤ n` — *proved*.

A torsion point `x` of exact level `m` has annihilator exactly `(π^m)`
(`smul_eq_zero_iff_of_exact_level`), so `a ↦ a • x` induces an injection
`𝒪[K]/π^m ↪ Λ_{f,m}`. Both sides have `q^m` elements — the source by `card_quotient_pow`, the
target by the root bound `card_torsion_le` — so the injection is onto. -/
theorem theorem2_torsion_iso {m : ℕ} (hm : m ≤ n) :
    Nonempty (torsion f L m ≃ₗ[𝒪[K]] 𝒪[K] ⧸ Ideal.span {(π : 𝒪[K]) ^ m}) := by
  classical
  haveI := finite_torsion π L f m
  obtain ⟨x, hx, hx'⟩ := exists_exact_level_point_le f L hm
  set φ : 𝒪[K] →ₗ[𝒪[K]] torsion f L m :=
    LinearMap.toSpanSingleton 𝒪[K] (torsion f L m) ⟨x, hx⟩ with hφ
  have hker : LinearMap.ker φ = Ideal.span {(π : 𝒪[K]) ^ m} := by
    ext a
    rw [LinearMap.mem_ker, hφ, LinearMap.toSpanSingleton_apply, ← Submodule.coe_eq_zero,
      Submodule.coe_smul]
    show a • x = 0 ↔ _
    rw [smul_eq_zero_iff_of_exact_level f L hx hx' a, Ideal.mem_span_singleton]
  have e1 : (𝒪[K] ⧸ Ideal.span {(π : 𝒪[K]) ^ m}) ≃ₗ[𝒪[K]] LinearMap.range φ := by
    rw [← hker]
    exact φ.quotKerEquivRange
  have hcard_src : Nat.card (𝒪[K] ⧸ Ideal.span {(π : 𝒪[K]) ^ m}) = Fintype.card 𝓀[K] ^ m := by
    rw [← maximalIdeal_pow_eq_span π m, card_quotient_pow]
  have hcard_range : Nat.card (LinearMap.range φ) = Fintype.card 𝓀[K] ^ m := by
    rw [← Nat.card_congr e1.toEquiv, hcard_src]
  -- the injection is onto: source and target both have `q^m` elements
  have htop : LinearMap.range φ = ⊤ := by
    have hsub : ((LinearMap.range φ : Submodule 𝒪[K] (torsion f L m)) : Set (torsion f L m))
        ⊆ Set.univ := Set.subset_univ _
    have hle : (Set.univ : Set (torsion f L m)).ncard
        ≤ ((LinearMap.range φ : Submodule 𝒪[K] (torsion f L m)) : Set (torsion f L m)).ncard := by
      rw [Set.ncard_univ, ← Nat.card_coe_set_eq]
      calc Nat.card (torsion f L m) ≤ Fintype.card 𝓀[K] ^ m := card_torsion_le π L f m
        _ = Nat.card (LinearMap.range φ) := hcard_range.symm
    have heq := Set.eq_of_subset_of_ncard_le hsub hle Set.finite_univ
    rw [Submodule.eq_top_iff']
    intro y
    rw [← SetLike.mem_coe, heq]
    trivial
  exact ⟨((LinearEquiv.ofTop _ htop).symm.trans e1.symm)⟩

end FormalGroup.LubinTate

end
