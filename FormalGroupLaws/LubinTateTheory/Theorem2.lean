module

public import FormalGroupLaws.LubinTateTheory.StandardSeries
public import FormalGroupLaws.LubinTateTheory.GaloisAction
public import FormalGroupLaws.LubinTateTheory.Torsion
public import FormalGroupLaws.LubinTateTheory.TorsionStructure
public import FormalGroupLaws.LubinTateTheory.GaloisUnit
public import FormalGroupLaws.LubinTateTheory.Transfer
public import FormalGroupLaws.LubinTateTheory.PiIsNorm

/-!
# Theorem 2 of Lubin–Tate 1965 over an extension `L / K`

This module assembles the parts (a)–(f) of Theorem 2; it contains no declarations of its own, so
that `import FormalGroupLaws.LubinTateTheory.Theorem2` still gives the whole development.

The `𝒪[K]`-module structure `M_f(L) = F(𝓂[L])` (equations (12)(13)) is set up in
`FormalGroupLaws.LubinTateTheory.Basic`. On top of it:

| file | contents |
| ---- | -------- |
| `StandardSeries` | the polynomial `f(X) = πX + X^q`, a concrete member of `𝓕 π` |
| `GaloisAction` | `Gal(L/K)` acting on `𝒪[L]` and on `M_f(L)`; continuity and `𝒪[K]`-linearity |
| `Torsion` | `Λ_{f,m}`, `Λ_f`, the class `IsLubinTateField f L n`, faithfulness of the action |
| `Counting` / `TorsionCount` | `|𝒪[K]/𝓂^n| = q^n`, `|Λ_{f,m}| = q^m`, `(q-1)q^m` primitive points |
| `Eisenstein` / `TorsionRoots` | `f^{(n)}`, the Eisenstein factor `g_n`, its irreducibility, `[K(λ):K] = (q-1)q^n` |
| `TorsionCard` / `TorsionIso` | `\|Λ_{f,m}\| ≤ q^m` (root bound), and **2(b)** `Λ_{f,m} ≅ A/π^m` for `m ≤ n` |
| `TorsionStructure` | **2(a)** divisibility (the one remaining `sorry`), **2(c)** `Λ_f ≅ A/π^n` |
| `GaloisUnit` | **2(d)** `σ` acts as a unit, **2(e)** `Gal(K_{π,n}/K) ≅ (A/π^n)ˣ = U_K/U_K^{(n)}` |
| `PiIsNorm` | **2(f)** `π` is a norm from `L_{π,n}` |

Caveat on the domain: in the paper parts (a), (c), (e) live over the separable closure `k_s`
(resp. `L_π = k(Λ_f)`); here they are phrased over the Lubin–Tate field of a **fixed level**,
`L = K_{π,n}` (the class `IsLubinTateField f L n`), since the general `FormalGroup.Point`
construction needs a complete base and `k_s` is not complete. That is not merely a convenience:
over a fixed finite `L` the all-levels form of (b) is false, and the level-`n` form is the correct
finite-level statement (`Λ_f = Λ_{f,n} ≅ A/π^n`, `Gal ≅ (A/π^n)ˣ`). Passing to `L_π` and the
inverse limit `G_π` needs the tower, which this development does not model.

## Remaining `sorry`s

Only **`theorem2_divisible`** (part (a)) is still a `sorry`, and nothing else in the development
uses it. Parts **(b), (c), (d), (e), (f) are proved outright** — `#print axioms` on
`theorem2_torsion_iso`, `theorem2_torsionAll_iso`, `galoisUnitEquiv` and `theorem2_pi_isNorm`
shows only `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

end
