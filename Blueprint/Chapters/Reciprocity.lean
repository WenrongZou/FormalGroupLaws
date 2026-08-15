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
Theorem 3 (independence of the chosen prime). This chapter is fully proved in Lean; what remains
is supplied to it from Theorem 2 and from the splitting of the multiplicative group.
:::

Let $`T` be the maximal unramified extension of $`k`, $`B` its ring of integers,
$`\hat{B}` the completion of $`B`, and $`\sigma` the Frobenius automorphism. The Lean
development takes $`T`, $`\hat B`, $`\sigma` and the compositum $`L_\pi T` as abstract data
satisfying the structural hypotheses of the paper: the Galois group of the compositum is
modelled as the product $`\mathrm{Gal}(L/k) \times \mathrm{Gal}(T/k)`, which encodes both the
linear disjointness of $`L_\pi` and $`T` and the field independence asserted by Theorem 3.

:::definition "lemma2_hyps" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.IsFrobeniusOfUnramifiedCompletion")
Everything the proof of Lemma 2 needs about the pair $`(\hat B, \sigma)` is isolated in one
predicate: $`\sigma - 1` is surjective on the additive group $`\hat B` and on the unit group
$`\hat B^\times`; the fixed ring of $`\sigma` is exactly $`A`; and $`\sigma` lifts the
$`q`-power Frobenius of the residue field. The first item is where unramifiedness of $`T` is
used, the second is what makes the descent step work, and the third is what puts the descended
series into $`\mathcal{F}_\omega`.
:::

:::lemma_ "lemma2" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.lemma2") (uses := "series_set, formal_group, smul_series, lemma2_hyps")
*Lemma 2.* Let $`\pi` and $`\omega = u\pi` ($`u \in A^\times`) be primes of $`A`, and let
$`f \in \mathcal{F}_\pi`, $`g \in \mathcal{F}_\omega`. There is $`\theta \in \hat B[[X]]` with
$`\theta(X) \equiv \varepsilon X \pmod{\deg 2}` for a unit $`\varepsilon`, such that

$$`\theta^\sigma(X) = \theta([u]_f(X)), \tag{16}`

$$`\theta(F_f(X,Y)) = F_g(\theta(X), \theta(Y)), \tag{17}`

$$`\theta([a]_f(X)) = [a]_g(\theta(X)) \quad (a \in A). \tag{18}`
:::

:::proof "lemma2" (uses := "lemma2_theta, lemma2_17, lemma2_18")
Take the series $`\theta` produced by {bpref "lemma2_theta"}[], which already satisfies (16) and
conjugates $`[\omega]_f` into $`g`. Then (17) is {bpref "lemma2_17"}[] and (18) is
{bpref "lemma2_18"}[].
:::

The construction of $`\theta` is broken into the steps of the paper's proof. Throughout, a
composition $`p \circ q` of one-variable series is written so that no substitution inverse
appears: the relation $`h = \varphi^\sigma \circ f \circ \varphi^{-1}` is recorded as
$`h \circ \varphi = \varphi^\sigma \circ f`.

:::lemma_ "lemma2_eps" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.epsUnit, FormalGroup.LubinTate.frob_epsUnit") (uses := "lemma2_hyps")
*Step 1.* There is a unit $`\varepsilon \in \hat B^\times` with
$`\varepsilon^\sigma = \varepsilon u`.
:::

:::proof "lemma2_eps"
Immediate from the surjectivity of $`\varepsilon \mapsto \varepsilon^{\sigma - 1}` on
$`\hat B^\times`, applied to the image of $`u`.
:::

:::lemma_ "lemma2_step" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.phiStep, FormalGroup.LubinTate.trunc_phiStep, FormalGroup.LubinTate.trunc_frobSeries_phiStep") (uses := "lemma2_hyps, lemma2_eps, smul_series")
*Step 2, inductive step.* If $`\varphi` satisfies (16) modulo degree $`n+1`, it can be corrected,
without changing its coefficients below degree $`n+1`, so that it satisfies (16) modulo degree
$`n+2`.
:::

:::proof "lemma2_step"
Let $`c` be the coefficient of $`X^{n+1}` in $`\varphi^\sigma - \varphi \circ [u]_f`. By
surjectivity of $`\sigma - 1` on $`\hat B` choose $`a` with
$`a - a^\sigma = c/(\varepsilon^\sigma)^{n+1}` and put
$`\varphi' = \varphi + a\varepsilon^{n+1}X^{n+1}`. Using $`\varepsilon^\sigma = \varepsilon u`,
the new coefficient of $`X^{n+1}` is
$`c + a^\sigma(\varepsilon^\sigma)^{n+1} - a\varepsilon^{n+1}u^{n+1}
= c - (a - a^\sigma)(\varepsilon^\sigma)^{n+1} = 0`.
:::

:::lemma_ "lemma2_phi" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.phi, FormalGroup.LubinTate.phiOf, FormalGroup.LubinTate.frobSeries_phiOf") (uses := "lemma2_step")
*Step 2, limit.* There is $`\varphi \in \hat B[[X]]` with zero constant term, unit linear
coefficient, and $`\varphi^\sigma = \varphi \circ [u]_f`.
:::

:::proof "lemma2_phi"
Start from $`\varphi_1 = \varepsilon X` and iterate {bpref "lemma2_step"}[]. Each correction only
changes one coefficient, so the sequence stabilises coefficientwise and its limit satisfies (16)
exactly.
:::

:::lemma_ "lemma2_conj" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.conjSeries, FormalGroup.LubinTate.constantCoeff_conjSeries") (uses := "lemma2_phi")
*Step 3, the conjugate.* There is $`h \in \hat B[[X]]` with
$`h \circ \varphi = \varphi^\sigma \circ f`, that is
$`h = \varphi^\sigma \circ f \circ \varphi^{-1}`.
:::

:::proof "lemma2_conj"
$`\varphi` has zero constant term and unit linear coefficient, hence a substitution inverse.
:::

:::lemma_ "lemma2_conj_omega" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.conjSeries_comp_eq") (uses := "lemma2_conj, smul_series")
*Step 3.* That same $`h` satisfies $`h \circ \varphi = \varphi \circ [\omega]_f`.
:::

:::proof "lemma2_conj_omega"
Substituting (16) and $`f = [\pi]_f` into $`h \circ \varphi = \varphi^\sigma \circ f` gives
$`h \circ \varphi = \varphi \circ [u]_f \circ [\pi]_f = \varphi \circ [\omega]_f`.
:::

:::lemma_ "lemma2_conj_frob" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.frobSeries_conjSeries") (uses := "lemma2_conj_omega")
*Step 3.* $`h` is fixed by $`\sigma`, i.e. $`h^\sigma = h`.
:::

:::proof "lemma2_conj_frob"
Apply $`\sigma` to $`h = \varphi \circ [\omega]_f \circ \varphi^{-1}` and use (16) twice:
$`h^\sigma = \varphi \circ [u]_f \circ [\omega]_f \circ [u^{-1}]_f \circ \varphi^{-1} = h`,
because $`[\omega]_f` commutes with $`[u]_f`.
:::

:::lemma_ "lemma2_descent" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.descend, FormalGroup.LubinTate.baseChange_descend") (uses := "lemma2_hyps")
*Step 3, descent.* A series over $`\hat B` fixed by $`\sigma` comes from a series over $`A`.
:::

:::proof "lemma2_descent"
Coefficientwise: the fixed ring of $`\sigma` on $`\hat B` is $`A`.
:::

:::lemma_ "lemma2_h_in_F" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.hZero, FormalGroup.LubinTate.hSeries") (uses := "lemma2_descent, lemma2_conj_omega, series_set")
*Step 3.* The descended series lies in $`\mathcal{F}_\omega`.
:::

:::proof "lemma2_h_in_F"
From $`h = \varphi \circ [\omega]_f \circ \varphi^{-1}` one reads
$`h(X) \equiv \omega X \pmod{\deg 2}`. For the congruence mod $`\pi`, use
$`f(X) \equiv X^q \pmod \pi` and that $`\sigma` lifts the $`q`-power Frobenius:
$`h(X) = \varphi^\sigma(f(\varphi^{-1}(X))) \equiv
\varphi^\sigma((\varphi^\sigma)^{-1}(X^q)) = X^q \pmod \pi`. Since $`\pi` and $`\omega` generate
the same maximal ideal, this is exactly membership in $`\mathcal{F}_\omega`.
:::

:::lemma_ "lemma2_theta_frob" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.frobSeries_theta") (uses := "lemma2_h_in_F, lemma2_phi, smul_series")
*Step 4.* $`\theta = [1]_{g,h} \circ \varphi` still satisfies (16).
:::

:::proof "lemma2_theta_frob"
$`[1]_{g,h}` has coefficients in $`A`, hence is fixed by $`\sigma`, so
$`\theta^\sigma = [1]_{g,h} \circ \varphi^\sigma = [1]_{g,h} \circ \varphi \circ [u]_f
= \theta \circ [u]_f`.
:::

:::lemma_ "lemma2_theta_conj" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.g_comp_theta") (uses := "lemma2_h_in_F, lemma2_conj_omega, smul_series")
*Step 4.* $`g \circ \theta = \theta \circ [\omega]_f`, i.e.
$`g = \theta \circ [\omega]_f \circ \theta^{-1}`.
:::

:::proof "lemma2_theta_conj"
$`[1]_{g,h}` is an isomorphism $`F_h \to F_g`, so $`g \circ [1]_{g,h} = [1]_{g,h} \circ h`;
combine with $`h \circ \varphi = \varphi \circ [\omega]_f`.
:::

:::lemma_ "lemma2_theta_coeff" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.constantCoeff_theta, FormalGroup.LubinTate.isUnit_coeff_one_theta")
*Step 4.* $`\theta` has zero constant term and unit linear coefficient.
:::

:::proof "lemma2_theta_coeff"
$`[1]_{g,h}(X) \equiv X \pmod{\deg 2}`, so $`\theta` and $`\varphi` agree in degrees $`0` and
$`1`.
:::

:::lemma_ "lemma2_theta" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.theta") (uses := "lemma2_phi, lemma2_conj, lemma2_conj_omega, lemma2_conj_frob, lemma2_descent, lemma2_h_in_F, lemma2_theta_frob, lemma2_theta_conj, lemma2_theta_coeff")
*Steps 1 to 4.* There is $`\theta \in \hat B[[X]]` with zero constant term, unit linear
coefficient, satisfying (16), and with $`g \circ \theta = \theta \circ [\omega]_f`.
:::

:::proof "lemma2_theta"
Chain the previous steps: build $`\varphi`, form $`h`, descend it into $`\mathcal{F}_\omega`,
and set $`\theta = [1]_{g,h} \circ \varphi`.
:::

:::lemma_ "mv_uniqueness" (parent := "reciprocity") (lean := "MvPowerSeries.eq_of_subst_eq_subst") (uses := "constructive_lemma_unique")
*Uniqueness of an intertwining series, over an arbitrary base.* Over a domain, a multivariate
$`G` with zero constant term satisfying $`A \circ G = G \circ (B(X_s))_s` is determined by its
part of total degree below 2, provided the common linear coefficient $`r` of $`A` and $`B`
satisfies $`r \neq 0` and $`r^m \neq 1` for $`m \geq 1`.
:::

:::proof "mv_uniqueness"
The argument of {bpref "constructive_lemma_unique"}[] uses the base ring only through the two
facts that the series have zero constant term and linear coefficient $`\pi`, so it generalises
verbatim. Comparing homogeneous components in degree $`k+1`, the left substitution contributes
$`r \cdot \Delta_{k+1}` and the right one $`r^{k+1} \cdot \Delta_{k+1}`, so $`\Delta_{k+1}` is
pinned down by cancelling $`r - r^{k+1} = r(1 - r^k) \neq 0`.
:::

:::lemma_ "constructive_unique_bc" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.constructive_lemma_unique_baseChange") (uses := "constructive_lemma_unique, smul_series")
The one-variable form over an $`A`-algebra which is a domain: a series over $`\hat B` with linear
part $`aX` intertwining the base changes of $`f_1` and $`f_2` is the base change of
$`[a]_{f_1,f_2}`.
:::

:::proof "constructive_unique_bc"
Same coefficient argument in one variable. Writing $`D` for the difference of two solutions and
$`n` for its first nonvanishing degree, comparing degree-$`n` coefficients on both sides gives
$`r \cdot D_n = D_n \cdot r^n`, and $`r - r^n \neq 0` forces $`D_n = 0`. The two side
conditions $`r \neq 0` and $`r^n \neq 1` come from injectivity of $`A \to \hat B`.
:::

:::lemma_ "lemma2_17" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.theta_hom") (uses := "lemma2_theta, formal_group, mv_uniqueness")
*Equation (17).* If $`\theta` has unit linear coefficient and
$`g \circ \theta = \theta \circ [\omega]_f`, then
$`\theta(F_f(X,Y)) = F_g(\theta(X), \theta(Y))`.
:::

:::proof "lemma2_17" (uses := "mv_uniqueness")
Put $`F(X,Y) = \theta(F_f(\theta^{-1}X, \theta^{-1}Y))`, so $`F(X,Y) \equiv X + Y
\pmod{\deg 2}`. Since $`[\omega]_f` is an endomorphism of $`F_f` and
$`g = \theta \circ [\omega]_f \circ \theta^{-1}`,

$$`g F = \theta [\omega]_f \theta^{-1} \theta F_f \theta^{-1}
= \theta [\omega]_f F_f \theta^{-1} = \theta F_f [\omega]_f \theta^{-1}
= \theta F_f \theta^{-1}\,(\theta [\omega]_f \theta^{-1}) = F g.`

By the uniqueness half of {bpref "constructive_lemma"}[], $`F = F_g`.
:::

:::lemma_ "lemma2_18" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.theta_smul") (uses := "lemma2_theta, smul_series, constructive_unique_bc")
*Equation (18).* Under the same hypotheses,
$`\theta([a]_f(X)) = [a]_g(\theta(X))` for every $`a \in A`.
:::

:::proof "lemma2_18" (uses := "constructive_unique_bc")
Set $`A_a = \theta \circ [a]_f \circ \theta^{-1}`, so $`A_a(X) \equiv aX \pmod{\deg 2}`. Since
$`[a]_f` commutes with $`[\omega]_f`,
$`A_a \circ g = \theta [a]_f [\omega]_f \theta^{-1}
= \theta [\omega]_f [a]_f \theta^{-1} = g \circ A_a`. By uniqueness in
{bpref "constructive_lemma"}[], $`A_a = [a]_g`.
:::

:::definition "recip_map" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.IsReciprocityMap") (uses := "galois_action, torsion")
The reciprocity homomorphism $`r_\pi : k^\times \to \mathrm{Gal}(L_\pi T/k)` is characterized by
two conditions:

(b) $`r_\pi(\pi)` is the identity on $`L_\pi` and Frobenius on $`T`;

(a) for a unit $`u \in A^\times`, $`r_\pi(u)` is the identity on $`T` and acts on the torsion by
$`\lambda^{r_\pi(u)} = [u^{-1}]_f(\lambda)`.
:::

:::definition "recip_data" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.ReciprocityData")
The one input to $`r_\pi` that is not constructed: the $`\pi`-adic splitting
$`k^\times \cong U \times \langle \pi \rangle`, recorded by the two projections. It is data
because there is no ready-made splitting of the unit group of a discretely valued field
available.
:::

:::definition "recip_map_def" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.reciprocityMap, FormalGroup.LubinTate.unitActionOf") (uses := "recip_data, recip_map, thm2_recip_iso")
The reciprocity map itself, constructed: writing $`a = u\pi^m`, the automorphism $`r_\pi(a)`
acts on $`L_\pi` as the image of $`u^{-1}` under the inverse of the isomorphism of Theorem 2(e),
and on $`T` as $`\sigma^m`. It is a homomorphism because both projections are.
:::

:::proof "recip_map_def"
The two defining relations are immediate from the values of the two projections on $`\pi` and on
units, together with the defining property of the Theorem 2(e) isomorphism.
:::

:::theorem "exists_recip_map" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.exists_reciprocityMap, FormalGroup.LubinTate.isReciprocityMap_reciprocityMap") (uses := "recip_map, recip_map_def")
Such a homomorphism $`r_\pi` exists.
:::

:::proof "exists_recip_map" (uses := "recip_map_def")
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

:::theorem "theorem3" (parent := "reciprocity") (lean := "FormalGroup.LubinTate.theorem3_independent_of_pi") (uses := "recip_map, recip_data, galois_faithful")
*Theorem 3.* The field $`L_\pi T` and the homomorphism $`r_\pi` do not depend on the choice of
prime $`\pi`: any two reciprocity homomorphisms coincide.
:::

:::proof "theorem3" (uses := "recip_data, galois_faithful")
Let $`\omega = u\pi` be a second prime and $`g \in \mathcal{F}_\omega`. The series $`\theta` of
{bpref "lemma2"}[] transports $`\Lambda_f` to $`\Lambda_g` compatibly with the $`A`-actions by
(17)–(18), and (16) says exactly that this transport is Frobenius-equivariant. Comparing the
defining clauses (a)/(b) for $`\pi` and for $`\omega` on the generators of $`k^\times` gives
$`r_\pi = r_\omega`.
:::
