module

public import FormalGroupLaws.LubinTateTheory.TorsionRoots
public import FormalGroupLaws.LubinTateTheory.TransferBasic

/-!
# At most `q^m` torsion points of level `m`

`Λ_{f,m}` injects into the root set of the polynomial `f^{(m)}` (for the standard series) — a monic
polynomial of degree `q^m` — so it has at most `q^m` elements (`card_torsion_le`). Transferring
along `[1]_{f,g}` gives the same bound for an arbitrary `f : 𝓕 π`.

This is the "no more torsion than there should be" half of Theorem 2(b); combined with a torsion
point of *exact* level `m` it pins `Λ_{f,m}` down to `𝒪[K]/π^m`
(`FormalGroupLaws.LubinTateTheory.TorsionStructure`).
-/

@[expose] public section

noncomputable section

open ValuativeRel Polynomial

namespace FormalGroup.LubinTate

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] [ValuativeRel K]
  [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]
variable (π : (valuation K).Uniformizer)
variable (L : Type*) [Field L] [Algebra K L] [ValuativeRel L] [UniformSpace L]
  [IsUniformAddGroup L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
  [FiniteDimensional K L]

/-- The coordinate of a `π^m`-torsion point is a root of `f^{(m)}` in `L`. -/
theorem isRoot_of_mem_torsion {m : ℕ} {x : Point (standardSeries π) L}
    (hx : x ∈ torsion (standardSeries π) L m) :
    ((iterPoly π m).map (algebraMap 𝒪[K] L)).IsRoot ((x.val : 𝒪[L]) : L) := by
  rw [mem_torsion_iff_aeval_eq_zero] at hx
  rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def,
    show ((x.val : 𝒪[L]) : L) = algebraMap 𝒪[L] L x.val from rfl,
    Polynomial.aeval_algebraMap_apply, hx, map_zero]

open scoped Classical in
/-- The map sending a `π^m`-torsion point to its coordinate, landing in the root set of `f^{(m)}`.
It is injective, which both bounds the number of torsion points and shows there are finitely
many. -/
theorem injective_torsionRoot (m : ℕ) :
    Function.Injective (fun x : torsion (standardSeries π) L m =>
      (⟨((x.val.val : 𝒪[L]) : L), by
        rw [Multiset.mem_toFinset,
          mem_roots ((monic_iterPoly π m).map (algebraMap 𝒪[K] L)).ne_zero]
        exact isRoot_of_mem_torsion π L x.2⟩ :
          ((iterPoly π m).map (algebraMap 𝒪[K] L)).roots.toFinset)) := by
  intro a b hab
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  simpa using congrArg Subtype.val hab

open scoped Classical in
/-- There are only finitely many torsion points of a given level. -/
theorem finite_torsion_std (m : ℕ) : Finite (torsion (standardSeries π) L m) :=
  Finite.of_injective _ (injective_torsionRoot π L m)

/-- **At most `q^m` torsion points of level `m`**: they are distinct roots of `f^{(m)}`, a monic
polynomial of degree `q^m`. -/
theorem card_torsion_le_std (m : ℕ) :
    Nat.card (torsion (standardSeries π) L m) ≤ Fintype.card 𝓀[K] ^ m := by
  classical
  haveI := finite_torsion_std π L m
  set p : Polynomial L := (iterPoly π m).map (algebraMap 𝒪[K] L) with hp
  have hmonic : p.Monic := (monic_iterPoly π m).map _
  have hdeg : p.natDegree = Fintype.card 𝓀[K] ^ m := by
    rw [hp, (monic_iterPoly π m).natDegree_map, natDegree_iterPoly]
  calc Nat.card (torsion (standardSeries π) L m)
      ≤ Nat.card p.roots.toFinset :=
        Nat.card_le_card_of_injective _ (injective_torsionRoot π L m)
    _ = p.roots.toFinset.card := Nat.card_eq_finsetCard _
    _ ≤ Multiset.card p.roots := p.roots.toFinset_card_le
    _ ≤ p.natDegree := card_roots' p
    _ = Fintype.card 𝓀[K] ^ m := hdeg

/-- The transfer of a torsion point to the standard series, as an injection. -/
theorem injective_transferTorsion (f : 𝓕 π) (m : ℕ) :
    Function.Injective (fun x : torsion f L m =>
      (⟨transferPoint (standardSeries π) f L x.1,
        transferPoint_mem_torsion (standardSeries π) f L x.2⟩ :
          torsion (standardSeries π) L m)) := by
  intro a b hab
  apply Subtype.ext
  have h := congrArg Subtype.val hab
  simpa only [transferPoint_transferPoint] using
    congrArg (transferPoint f (standardSeries π) L) h

/-- Finitely many torsion points of a given level, for any `f : 𝓕 π`. -/
theorem finite_torsion (f : 𝓕 π) (m : ℕ) : Finite (torsion f L m) :=
  haveI := finite_torsion_std π L m
  Finite.of_injective _ (injective_transferTorsion π L f m)

/-- **At most `q^m` torsion points of level `m`, for any `f : 𝓕 π`** — transfer the standard-series
bound along the canonical isomorphism `[1]_{f,g}`. -/
theorem card_torsion_le (f : 𝓕 π) (m : ℕ) :
    Nat.card (torsion f L m) ≤ Fintype.card 𝓀[K] ^ m := by
  haveI := finite_torsion_std π L m
  exact (Nat.card_le_card_of_injective _ (injective_transferTorsion π L f m)).trans
    (card_torsion_le_std π L m)

end FormalGroup.LubinTate

end
