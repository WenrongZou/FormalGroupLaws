module

public import FormalGroupLaws.LubinTateTheory.Theorem2

@[expose] public section

noncomputable section

open ValuativeRel MvPowerSeries Classical Finsupp

namespace FormalGroup.LubinTate

section

variable {K : Type*} [Field K] [ValuativeRel K]
  [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]

/-! # §2 of Lubin–Tate 1965 — the reciprocity law

This file states **Lemma 2**, the setup/prerequisites of **Theorem 3**, and **Theorem 3** itself,
all as scaffolding (`sorry` proofs), continuing `FormalGroupLaws.LubinTateTheory.Theorem2`.

Notation, following the paper: `A = 𝒪[K]`, `k = K`, `U = A^×`, `π`/`ω` prime (uniformizing)
elements of `A`, `f ∈ 𝓕_π`, `g ∈ 𝓕_ω` the associated Lubin–Tate series, `F_f`/`F_g` their formal
groups, `[a]_f = SMul f f a` the `A`-action.

* `T` = maximal unramified extension of `k`; `σ` = Frobenius automorphism of `T/k`.
* `L_π = k(Λ_f)` is totally ramified over `k`, linearly disjoint from `T`, so
  `G(L_π T / k) ≅ G(L_π / k) × G(T / k) = G_π × G(T/k)`. We model this product decomposition
  directly by taking the Galois group of the compositum to be `(L ≃ₐ[K] L) × (T ≃ₐ[K] T)`.
* `r_π : k^× → G(L_π T / k)` is the reciprocity homomorphism defined by (a)/(b), equivalently
  (14)/(15).

Modelling caveats (as with Theorem 2): the maximal unramified extension `T`, its Frobenius, the
completion `Bhat`, and the compositum `L_π T` are taken as abstract data (`variable`s) satisfying the
paper's structural hypotheses, rather than constructed from scratch. -/

/-! ## Lemma 2

Let `Bhat` be the completion of the ring of integers `B` in the maximal unramified extension `T` of
`k`, with Frobenius `σ` acting on `Bhat`. For prime elements `π`, `ω = u·π` (`u ∈ U`) and series
`f ∈ 𝓕_π`, `g ∈ 𝓕_ω`, there is a formal series `θ(X)` over `Bhat` with `θ(X) ≡ εX (mod deg 2)`,
`ε` a unit, satisfying (16)–(18). -/

section Lemma2

variable {π ω : (valuation K).Uniformizer} (u : (𝒪[K])ˣ)
  (hω : ω.val = (u : 𝒪[K]) * π.val) (f : 𝓕 π) (g : 𝓕 ω)
  (Bhat : Type*) [CommRing Bhat] [Algebra 𝒪[K] Bhat] (frob : Bhat ≃ₐ[𝒪[K]] Bhat)

/-- **Lemma 2.** There exists a series `θ ∈ Bhat⟦X⟧` with unit linear coefficient (so `θ ≡ εX`
`(mod deg 2)`, `ε = coeff₁ θ` a unit) and no constant term, satisfying:

* **(16)** `θ^σ(X) = θ([u]_f(X))` — the Frobenius twist of `θ` is `θ` precomposed with `[u]_f`;
* **(17)** `θ(F_f(X, Y)) = F_g(θ(X), θ(Y))` — i.e. `θ` is a homomorphism `F_f → F_g` over `Bhat`;
* **(18)** `θ([a]_f(X)) = [a]_g(θ(X))` for all `a ∈ A` — `θ` intertwines the two `A`-actions.

Base change of a power series over `A = 𝒪[K]` to `Bhat` is `PowerSeries.map (algebraMap 𝒪[K] Bhat)`,
and of the formal group `F_f` is `(formalGroup f).map (algebraMap 𝒪[K] Bhat)`. -/
theorem lemma2 :
    ∃ θ : PowerSeries Bhat,
      IsUnit (PowerSeries.coeff 1 θ) ∧
      PowerSeries.constantCoeff θ = 0 ∧
      -- (16)
      PowerSeries.map frob.toAlgHom.toRingHom θ
        = θ.subst (PowerSeries.map (algebraMap 𝒪[K] Bhat) (SMul f f (u : 𝒪[K])).toPowerSeries) ∧
      -- (17): θ is a formal-group homomorphism F_f → F_g over Bhat
      θ.subst ((formalGroup f).map (algebraMap 𝒪[K] Bhat)).toPowerSeries
        = ((formalGroup g).map (algebraMap 𝒪[K] Bhat)).toPowerSeries.subst (θ.toMvPowerSeries ·) ∧
      -- (18): θ intertwines the A-actions [a]_f and [a]_g
      (∀ a : 𝒪[K],
        θ.subst (PowerSeries.map (algebraMap 𝒪[K] Bhat) (SMul f f a).toPowerSeries)
          = (PowerSeries.map (algebraMap 𝒪[K] Bhat) (SMul g g a).toPowerSeries).subst θ) := sorry

end Lemma2

/-! ## The reciprocity map `r_π` (prerequisites of Theorem 3)

Setup: `T/k` the (abstract) maximal unramified extension with Frobenius `σ`, and `L = L_π = k(Λ_f)`
the (totally ramified) field of `π`-power torsion, carrying the `𝒪[K]`-module `M_f(L)` and its
`Gal(L/K)`-action from `Theorem2`. The Galois group of the compositum `G(L_π T/k)` is modelled as
`(L ≃ₐ[K] L) × (T ≃ₐ[K] T)`. -/

section Reciprocity

variable {π : (valuation K).Uniformizer} (f : 𝓕 π)
  (T : Type*) [Field T] [Algebra K T] (frob : T ≃ₐ[K] T)
  (L : Type*) [Field L] [Algebra K L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] [FiniteDimensional K L]

/-- The image of an integer unit `u ∈ U = A^×` in `k^× = Kˣ`. -/
def unitToUnitsK (u : (𝒪[K])ˣ) : Kˣ := Units.map (algebraMap 𝒪[K] K).toMonoidHom u

/-- A uniformizer `π ∈ A` as an element of `k^× = Kˣ`. -/
def uniformizerToUnitsK (π : (valuation K).Uniformizer) : Kˣ :=
  Units.mk0 (π.val : K) π.ne_zero

/-- `IsReciprocityMap f T σ L r` says that `r : k^× → G(L_π T/k) = (L ≃ₐ[K] L) × (T ≃ₐ[K] T)` is a
reciprocity homomorphism for `π` (in the sense of Lubin–Tate §2), i.e. it satisfies the two
defining relations on the generators of `k^×`:

* **(b)** `r(π)` is the identity on `L_π` and the Frobenius `σ` on `T`: `r(π) = (1, σ)`;
* **(a)/(15)** for a unit `u ∈ U`, `r(u)` is the identity on `T`, and acts on the torsion `Λ_f`
  as `[u⁻¹]_f`: `λ^{r(u)} = [u⁻¹]_f(λ)` for `λ ∈ Λ_f`. -/
structure IsReciprocityMap (r : Kˣ →* (L ≃ₐ[K] L) × (T ≃ₐ[K] T)) : Prop where
  /-- (b): `r(π) = (id_{L}, σ)`. -/
  map_uniformizer : r (uniformizerToUnitsK π) = (1, frob)
  /-- (a): `r(u)` is trivial on `T`. -/
  map_unit_on_T : ∀ u : (𝒪[K])ˣ, (r (unitToUnitsK u)).2 = 1
  /-- (15): `r(u)` acts on the `π`-torsion `Λ_f` as the scalar `[u⁻¹]_f = u⁻¹ · (-)`. -/
  map_unit_on_torsion : ∀ (u : (𝒪[K])ˣ) (x : Point f L), x ∈ torsionAll f L →
    pointGaloisSMul f L (r (unitToUnitsK u)).1 x = ((u⁻¹ : (𝒪[K])ˣ) : 𝒪[K]) • x

/-- **Prerequisite of Theorem 3 (existence of `r_π`).** There is a (unique) reciprocity
homomorphism `r_π : k^× → G(L_π T/k)`. -/
theorem exists_reciprocityMap :
    ∃ r : Kˣ →* (L ≃ₐ[K] L) × (T ≃ₐ[K] T), IsReciprocityMap f T frob L r := sorry

/-- **Equation (14).** For `a = u·πᵐ ∈ k^×` (`u ∈ U`), the reciprocity map acts on `T` as the
`m`-th power of Frobenius: `r_π(a) = σᵐ` on `T`. -/
theorem reciprocity_eqn14 {r : Kˣ →* (L ≃ₐ[K] L) × (T ≃ₐ[K] T)}
    (hr : IsReciprocityMap f T frob L r) (u : (𝒪[K])ˣ) (m : ℕ) :
    (r (unitToUnitsK u * uniformizerToUnitsK π ^ m)).2 = frob ^ m := sorry

/-- **Equation (15).** For `a = u·πᵐ ∈ k^×`, the reciprocity map acts on `Λ_f` as `[u⁻¹]_f`:
`λ^{r_π(a)} = [u⁻¹]_f(λ)` for `λ ∈ Λ_f`. (The `πᵐ`-part acts trivially on the torsion.) -/
theorem reciprocity_eqn15 {r : Kˣ →* (L ≃ₐ[K] L) × (T ≃ₐ[K] T)}
    (hr : IsReciprocityMap f T frob L r) (u : (𝒪[K])ˣ) (m : ℕ)
    (x : Point f L) (hx : x ∈ torsionAll f L) :
    pointGaloisSMul f L (r (unitToUnitsK u * uniformizerToUnitsK π ^ m)).1 x
      = ((u⁻¹ : (𝒪[K])ˣ) : 𝒪[K]) • x := sorry

/-! ## Theorem 3

*The field `L_π T` and the homomorphism `r_π` are independent of `π`.* Modelled here, over a fixed
compositum `G(L_π T/k) = (L ≃ₐ[K] L) × (T ≃ₐ[K] T)`, as: any two reciprocity maps coincide. Field
independence (`L_π T = L_ω T`) is encoded by the shared codomain. -/

/-- **Theorem 3.** The reciprocity homomorphism `r_π` does not depend on the choice of prime `π`:
any two maps satisfying the reciprocity relations are equal. -/
theorem theorem3_independent_of_pi
    (r₁ r₂ : Kˣ →* (L ≃ₐ[K] L) × (T ≃ₐ[K] T))
    (h₁ : IsReciprocityMap f T frob L r₁) (h₂ : IsReciprocityMap f T frob L r₂) :
    r₁ = r₂ := sorry

end Reciprocity

end

end FormalGroup.LubinTate
