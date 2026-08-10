import Verso
import VersoManual
import VersoBlueprint

import FormalGroupLaws.LubinTateTheory.Reciprocity

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The reciprocity law (§2)" =>

:::group "reciprocity"
Section 2 of Lubin–Tate: Lemma 2, the reciprocity homomorphism, equations (14)–(15), and
Theorem 3 (independence of the chosen prime).
:::

Let $`T` be the maximal unramified extension of $`k`, $`B` its ring of integers,
$`\hat{B}` the completion of $`B`, and $`\sigma` the Frobenius automorphism. The Lean
development takes $`T`, $`\hat B`, $`\sigma` and the compositum $`L_\pi T` as abstract data
satisfying the structural hypotheses of the paper: the Galois group of the compositum is
modelled as the product $`\mathrm{Gal}(L/k) \times \mathrm{Gal}(T/k)`, which encodes both the
linear disjointness of $`L_\pi` and $`T` and the field independence asserted by Theorem 3.

:::lemma_ "lemma2" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.lemma2") (uses := "series_set, formal_group, smul_series")
*Lemma 2.* Let $`\pi` and $`\omega = u\pi` ($`u \in A^\times`) be primes of $`A`, and let
$`f \in \mathcal{F}_\pi`, $`g \in \mathcal{F}_\omega`. There is $`\theta \in \hat B[[X]]` with
$`\theta(X) \equiv \varepsilon X \pmod{\deg 2}` for a unit $`\varepsilon`, such that

$$`\theta^\sigma(X) = \theta([u]_f(X)), \tag{16}`

$$`\theta(F_f(X,Y)) = F_g(\theta(X), \theta(Y)), \tag{17}`

$$`\theta([a]_f(X)) = [a]_g(\theta(X)) \quad (a \in A). \tag{18}`
:::

:::proof "lemma2" (uses := "constructive_lemma")
Solve (16) coefficient by coefficient. The Frobenius twist $`\theta \mapsto \theta^\sigma` is
surjective on units of $`\hat B` (Lang's lemma / the surjectivity of $`x \mapsto x^{\sigma-1}` on
$`\hat B^\times`), which produces $`\varepsilon` and then each higher coefficient uniquely.
Equations (17) and (18) then follow from uniqueness in the constructive lemma
({bpref "constructive_lemma"}[]) applied over $`\hat B`, since both sides of each identity solve
the same problem with the same linear part.
:::

:::definition "recip_map" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.IsReciprocityMap") (uses := "galois_action, torsion")
The reciprocity homomorphism $`r_\pi : k^\times \to \mathrm{Gal}(L_\pi T/k)` is characterized by
two conditions:

(b) $`r_\pi(\pi)` is the identity on $`L_\pi` and Frobenius on $`T`;

(a) for a unit $`u \in A^\times`, $`r_\pi(u)` is the identity on $`T` and acts on the torsion by
$`\lambda^{r_\pi(u)} = [u^{-1}]_f(\lambda)`.
:::

:::theorem "exists_recip_map" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.exists_reciprocityMap") (uses := "recip_map")
Such a homomorphism $`r_\pi` exists.
:::

:::proof "exists_recip_map" (uses := "thm2_recip_iso")
Every $`a \in k^\times` is uniquely $`u\pi^m`; define $`r_\pi(a)` by the two clauses. That this
is well defined and multiplicative uses the isomorphism $`\mathrm{Gal}(L_\pi/k) \cong A^\times`
of {bpref "thm2_recip_iso"}[].
:::

:::lemma_ "eqn14" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.reciprocity_eqn14") (uses := "recip_map")
*Equation (14).* For $`a = u\pi^m`, the automorphism $`r_\pi(a)` acts on $`T` as
$`\sigma^m`.
:::

:::proof "eqn14"
Multiplicativity of $`r_\pi` reduces to the two defining clauses: $`r_\pi(u)` is trivial on
$`T` and $`r_\pi(\pi)` is $`\sigma` there.
:::

:::lemma_ "eqn15" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.reciprocity_eqn15") (uses := "recip_map")
*Equation (15).* For $`a = u\pi^m` and $`\lambda \in \Lambda_f`,
$`\lambda^{r_\pi(a)} = [u^{-1}]_f(\lambda)`; the $`\pi^m` part acts trivially on the torsion.
:::

:::proof "eqn15"
By clause (b), $`r_\pi(\pi)` is the identity on $`L_\pi \supseteq \Lambda_f`, so only the unit
part of $`a = u\pi^m` contributes, and clause (a) evaluates it as $`[u^{-1}]_f`.
:::

:::theorem "theorem3" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.theorem3_independent_of_pi") (uses := "recip_map, exists_recip_map")
*Theorem 3.* The field $`L_\pi T` and the homomorphism $`r_\pi` do not depend on the choice of
prime $`\pi`: any two reciprocity homomorphisms coincide.
:::

:::proof "theorem3" (uses := "lemma2, eqn14, eqn15")
Let $`\omega = u\pi` be a second prime and $`g \in \mathcal{F}_\omega`. The series $`\theta` of
{bpref "lemma2"}[] transports $`\Lambda_f` to $`\Lambda_g` compatibly with the $`A`-actions by
(17)–(18), and (16) says exactly that this transport is Frobenius-equivariant. Comparing the
defining clauses (a)/(b) for $`\pi` and for $`\omega` on the generators of $`k^\times` gives
$`r_\pi = r_\omega`.
:::
