module

public import FormalGroupLaws.LubinTateTheory.Eisenstein
public import FormalGroupLaws.LubinTateTheory.GaloisAction
public import FormalGroupLaws.LubinTateTheory.TorsionStructure
public import FormalGroupLaws.LubinTateTheory.GaloisUnit

/-!
# Theorem 2 of Lubin–Tate 1965 over an extension `L / K`

This module assembles the parts (a)–(f) of Theorem 2; it contains no declarations of its own, so
that `import FormalGroupLaws.LubinTateTheory.Theorem2` still gives the whole development.

The `𝒪[K]`-module structure `M_f(L) = F(𝓂[L])` (equations (12)(13)) is set up in
`FormalGroupLaws.LubinTateTheory.Basic`. On top of it:

| file | contents |
| ---- | -------- |
| `ConstructiveLem` | the series set `𝓕 π` and the constructive lemma |
| `Basic` | **Theorem 1** (eqns 6–11), `Point f L`, and the `𝒪[K]`-module structure (12)(13) |
| `Eisenstein` | the polynomial `f(X) = πX + X^q`, its iterates `f^{(n)}`, the Eisenstein factors |
| `GaloisAction` | `Gal(L/K)` on `M_f(L)`: continuity, `𝒪[K]`-linearity, closedness of subspaces |
| `Torsion` | `Λ_{f,m}`, the transfer `[1]_{f,g}`, the field `K_{π,n}`, the class `IsLubinTateField` |
| `TorsionRoots` | torsion = roots of `f^{(m)}`; the counts `\|𝒪/𝓂^n\| = q^n` and `\|Λ_{f,m}\| ≤ q^m` |
| `TorsionStructure` | **2(a)** divisibility, **2(b)** `Λ_{f,m} ≅ A/π^m`, **2(c)** `Λ_f ≅ A/π^n` |
| `GaloisUnit` | **2(d)** `σ` acts as a unit, **2(e)** `Gal ≅ U_K/U_K^{(n)}`, **2(f)** `π` is a norm |

Caveat on the domain: in the paper parts (a), (c), (e) live over the separable closure `k_s`
(resp. `L_π = k(Λ_f)`); here they are phrased over the Lubin–Tate field of a **fixed level**,
`L = K_{π,n}` (the class `IsLubinTateField f L n`), since the general `FormalGroup.Point`
construction needs a complete base and `k_s` is not complete. That is not merely a convenience:
over a fixed finite `L` the all-levels form of (b) is false, and the level-`n` form is the correct
finite-level statement (`Λ_f = Λ_{f,n} ≅ A/π^n`, `Gal ≅ (A/π^n)ˣ`). Passing to `L_π` and the
inverse limit `G_π` needs the tower, which this development does not model.

## Remaining `sorry`s

**None.** All of Theorem 2 is proved: `#print axioms` on `theorem2_torsion_iso`,
`theorem2_torsionAll_iso`, `galoisUnitEquiv`, `theorem2_pi_isNorm`,
`torsion_divisible_of_exact_level` shows only `propext`, `Classical.choice`, `Quot.sound`.

Part (a) is stated in the two forms that are true over a finite `L` (see `Divisible.lean`): the
literal `Function.Surjective (a • ·)` of the paper holds over the separable closure, not over a
fixed finite extension.
-/

@[expose] public section

end
