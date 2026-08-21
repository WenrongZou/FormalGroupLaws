# Lubin–Tate theory

Formalization of Lubin–Tate, *Formal Complex Multiplication in Local Fields*
(Annals of Math **81** (1965), 380–387).

## Paper ↔ project dictionary

| Paper | Project |
|-------|---------|
| `A = 𝒪_k`, ring of integers | `𝒪[K]` |
| `k`, nonarchimedean local field | `K` (`[IsNonarchimedeanLocalField K]`) |
| `π`, a prime (uniformizer) | `π : (valuation K).Uniformizer` |
| `q`, residue field size | `Fintype.card 𝓀[K]` |
| `𝓕_π`, the Lubin–Tate series set (eqn 1) | `LubinTate.𝓕 π` |
| `F_f`, the formal group (eqn 4) | `formalGroup f : FormalGroup 𝒪[K]` |
| `[a]_{f,g}` (eqn 5) | `SMul f g a : FormalGroupHom (F g) (F f)`, notation `[a]_ f g` |
| `[a]_f = [a]_{f,f}` | `SMul f f a` |
| `M_f(L)`, points over an extension | `Point f L := (formalGroup f).Point 𝒪[L]` |
| `Λ_{f,m}`, `π^m`-torsion | `torsion f L m` |
| `Λ_f`, all torsion | `torsionAll f L` |

## File structure

* `ConstructiveLem.lean` — the series set `𝓕 π`, basic coefficient lemmas.
* `Basic.lean` — **Theorem 1** (eqns 6–11): `formalGroup`, `SMul`, `SMul_add`/`SMul_tower`/`SMul_pi`
  /`SMul_one`/`SMul_zero`, commutativity/associativity. Plus the extension setup over `L`
  (`section Extension`): `instHasExtensionValuation` (giving `Algebra 𝒪[K] 𝒪[L]`), `Point f L`,
  the `𝒪[K]`-scalar action `pointSMul` and the **`Module 𝒪[K] (Point f L)`** instance
  (eqns 12 + 13) — fully proved.
* `StandardSeries.lean` — the polynomial `f(X) = πX + X^q`, a concrete member of `𝓕 π`
  (`standardSeries`), hence `Nonempty (𝓕 π)`.
* `GaloisAction.lean` — `Gal(L/K)` acting on `𝒪[L]` (`galoisIntegerEquiv`) and on `M_f(L)`
  (`pointGaloisSMul`), its continuity (`continuous_algEquiv`) and its `𝒪[K]`-**linearity**
  (`pointGaloisSMul_smul`) — all sorry-free.
* `Torsion.lean` — `torsion`/`torsionAll` (`Λ_{f,m}`, `Λ_f`), the class `IsLubinTateField f L n`
  (`L = K_{π,n} = K(Λ_{f,n})`, torsion exactly to level `n`), and faithfulness of the Galois action
  (`eq_of_pointGaloisSMul_eq`).
* `Eisenstein.lean` — the polynomial iterates `f^{(n)}` of `f = πX + X^q`, the factor
  `g_n = f^{(n)}^{q-1} + π`, its Eisenstein property and irreducibility over `𝒪[K]` and `K`; plus
  `[π^n]_f = f^{(n)}` as power series. Sorry-free.
* `TorsionRoots.lean` — `Λ_{f,n}` = root set of `f^{(n)}`; a primitive point has minimal polynomial
  `g_{n-1}`, hence `[K(λ):K] = (q-1)q^{n-1} ≤ [L:K]`. Sorry-free.
* `Counting.lean` / `TorsionCard.lean` / `TorsionCount.lean` — `|𝒪[K]/𝓂^n| = q^n`, the root bound
  `|Λ_{f,m}| ≤ q^m`, then `|Λ_{f,m}| = q^m` and `(q-1)q^m` primitive points of level `m+1`.
* `TorsionIso.lean` — **Theorem 2(b)**, `Λ_{f,m} ≅ 𝒪[K]/π^m` for `m ≤ n`: proved from a torsion
  point of exact level (supplied by `IsLubinTateField`'s exactness clause) plus the root bound.
* `TransferBasic.lean` / `Transfer.lean` — the canonical isomorphism `[1]_{f,g}` of Lubin–Tate
  modules, and **Theorem 2(e)** surjectivity for a general `f`.
* `TorsionStructure.lean` — **Theorem 2(a)** (`theorem2_divisible`, `sorry`), **2(b)**
  (`theorem2_torsion_iso`, now **proved** in `TorsionIso.lean`, for the levels `m ≤ n`) and
  **2(c)** in its finite-level form
  `Λ_f = Λ_{f,n} ≅ 𝒪[K]/π^n`, proved from (b), with the generator `torsionGenTop`.
* `GaloisUnit.lean` — **Theorem 2(d)**, fully proved from 2(b): the unit is *constructed*
  (`galoisScalar` → `galoisUnit`, landing in `(𝒪[K]/π^n)ˣ = U_K/U_K^{(n)}`) with `eq_galoisUnit`,
  `theorem2_galois_isScalar` as corollaries; and **2(e)** (`galoisUnit_one/_mul/_injective` proved, `galoisUnit_surjective` derived
  from `exists_algEquiv_smul_torsion`, `sorry`; `galoisUnitHom`, `galoisUnitEquiv`).
* `PiIsNorm.lean` — **Theorem 2(f)** (`piNormWitness`, `norm_piNormWitness`,
  `theorem2_pi_isNorm`), proved from an assumed power basis.
* `Theorem2.lean` — assembly module: re-exports the six files above, no declarations of its own.
* `Reciprocity.lean` — §2 of the paper: **Lemma 2** (`lemma2`), the reciprocity map `r_π`
  (`IsReciprocityMap`, `exists_reciprocityMap`, `reciprocity_eqn14/15`) and **Theorem 3**
  (`theorem3_independent_of_pi`). All statements, `sorry` proofs. `T` (max unramified ext),
  Frobenius, and the compositum Galois group are modelled abstractly
  (`(L ≃ₐ[K] L) × (T ≃ₐ[K] T)`).
* `../ForMathlib/ValuationIntegersExtension.lean` — general, **sorry-free** proof that `𝒪[L]` is the
  integral closure of `𝒪[K]` in `L` (finite extension of local fields), via the spectral norm;
  intended for a mathlib PR. Built on `../ForMathlib/LocalFieldNormed.lean` (the `ValuativeRel`-native
  `NormedField` on a local field, no `Valued.v`).

## Proved

* **Theorem 1** (eqns 6–11) — the formal `𝒪`-module structure `a ↦ [a]_f`.
* **Equations (12)(13)** — `M_f(L)` is an `𝒪[K]`-module (`Basic.instModulePoint`), with
  `x + y = F_f(x, y)` and `a · x = [a]_f(x)`.
* **The Galois action** `pointGaloisSMul σ x` on `M_f(L)` (`Theorem2.lean`): `σ : L ≃ₐ[K] L`
  restricts to a ring automorphism of `𝒪[L]` (using that `𝒪[L]` is integral over `𝒪[K]`, so `σ`
  preserves it), and this automorphism preserves topological nilpotency because it preserves
  non-units (`nilpotent_iff_not_isUnit`). No `sorry` in this chain.
* **`𝒪[L]` is the integral closure of `𝒪[K]` in `L`**, integral and (for separable `L/K`)
  module-finite over `𝒪[K]` (`ForMathlib/ValuationIntegersExtension.lean`) — **fully proved,
  sorry-free**, via the spectral norm (`spectralNorm_unique` + `spectralValue_le_one_iff`), with the
  completeness input supplied by `algebraMap K L` being a uniform embedding of the valuative
  topologies.

## Remaining `sorry`s

1. **Theorem 2 (a)–(f)** statements (`theorem2_*`) — proofs `sorry`.
2. **Lemma 2, `r_π`, Theorem 3** statements (`Reciprocity.lean`) — proofs `sorry`; also the abstract
   modelling of `T`/`B̂`/the compositum could be made faithful.

## Known modelling caveat

Theorem 2 of the paper lives over the separable closure `k_s` (and the towers `L_{π,m}`,
`L_π = k(Λ_f)`), which is not complete, so the general `FormalGroup.Point` (which needs a complete
space) does not directly model `M_f(k_s)`. The statements here are phrased over a single extension
`L / K` taken large enough; a faithful treatment of `k_s` / the inverse-limit `G_π` needs further
infrastructure.
