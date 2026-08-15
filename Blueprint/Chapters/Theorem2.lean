import Verso
import VersoManual
import VersoBlueprint

import FormalGroupLaws.LubinTateTheory.Theorem2

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Theorem 2: torsion points and the Galois group" =>

:::group "theorem2"
Theorem 2 of Lubin–Tate, parts (a)–(f). All statements are formalized; the proofs are the
current work front.
:::

In the paper parts (a), (c), (e), (f) are stated over the separable closure $`k_s` and the tower
$`L_{\pi,m}`, $`L_\pi = k(\Lambda_f)`. The general `FormalGroup.Point` construction needs a
complete base, and $`k_s` is not complete, so the Lean statements are phrased over a single
finite extension $`L/k`. Modelling $`M_f(k_s)` and the inverse limit $`G_\pi` faithfully is
tracked as remaining infrastructure work.

Taking $`L` to be an *arbitrary* finite extension is not enough: parts (d)–(f) compare Galois
elements through their action on $`\Lambda_f`, and for $`L = k` that action is trivial while
$`A^\times` is not. The hypothesis that $`L` is the Lubin–Tate field is therefore explicit.

:::definition "lubin_tate_field" (parent := "theorem2") (lean := "FormalGroup.LubinTate.IsLubinTateField") (uses := "torsion")
The hypothesis that $`L` is the Lubin–Tate field $`L_\pi = k(\Lambda_f)`: the coordinates of the
torsion points generate $`L` over $`k`.
:::

:::lemma_ "galois_faithful" (parent := "theorem2") (lean := "FormalGroup.LubinTate.eq_of_pointGaloisSMul_eq") (uses := "lubin_tate_field, galois_action")
Faithfulness of the Galois action: two automorphisms of $`L` acting identically on
$`\Lambda_f` are equal.
:::

:::proof "galois_faithful"
They agree on a set generating $`L` over $`k` ({bpref "lubin_tate_field"}[]), hence agree
everywhere.
:::

:::theorem "thm2_divisible" (parent := "theorem2") (lean := "FormalGroup.LubinTate.theorem2_divisible") (uses := "module")
*Theorem 2(a).* $`M_f(k_s)` is a divisible $`A`-module: for $`a \in A`, $`a \neq 0`, the map
$`x \mapsto a \cdot x` is surjective.
:::

:::proof "thm2_divisible" (uses := "smul_pi")
Write $`a = u\pi^m` with $`u` a unit; $`[u]_f` is invertible, so it suffices to treat
$`a = \pi`, where $`[\pi]_f = f` ({bpref "smul_pi"}[]) and $`f(X) - x_0` has a root in
$`\mathfrak{m}_{k_s}` for every $`x_0 \in \mathfrak{m}_{k_s}` by Hensel/Newton-polygon reasoning.
:::

:::theorem "thm2_torsion_iso" (parent := "theorem2") (lean := "FormalGroup.LubinTate.theorem2_torsion_iso") (uses := "torsion")
*Theorem 2(b).* $`\Lambda_{f,m} \cong A/\pi^m A` as $`A`-modules.
:::

:::proof "thm2_torsion_iso" (uses := "thm2_divisible")
$`\Lambda_{f,1}` is the set of roots of $`f`, a separable polynomial-like series of degree $`q`
modulo $`\pi`, so it has $`q` elements and is killed by $`\pi`; hence it is a one-dimensional
vector space over $`A/\pi`. Induct on $`m` using surjectivity of $`[\pi]_f`
({bpref "thm2_divisible"}[]) on the torsion.
:::

:::theorem "thm2_torsionAll_iso" (parent := "theorem2") (lean := "FormalGroup.LubinTate.theorem2_torsionAll_iso") (uses := "torsion")
*Theorem 2(c).* $`\Lambda_f \cong k/A` as $`A`-modules.
:::

:::proof "thm2_torsionAll_iso" (uses := "thm2_torsion_iso")
Pass to the colimit of the isomorphisms of {bpref "thm2_torsion_iso"}[] along the maps
$`\Lambda_{f,m} \hookrightarrow \Lambda_{f,m+1}` and $`A/\pi^m \to A/\pi^{m+1}`.
:::

:::theorem "thm2_galois_scalar" (parent := "theorem2") (lean := "FormalGroup.LubinTate.theorem2_galois_isScalar") (uses := "galois_action, torsion")
*Theorem 2(d).* Every $`\tau \in \mathrm{Gal}(L/k)` acts on $`\Lambda_f` as a unique unit
$`u \in A^\times`: $`\tau(\lambda) = [u]_f(\lambda)` for all $`\lambda \in \Lambda_f`.
:::

:::proof "thm2_galois_scalar" (uses := "thm2_torsionAll_iso, galois_unit")
Existence: $`\tau` is an $`A`-module automorphism of $`\Lambda_f \cong k/A`
({bpref "thm2_torsionAll_iso"}[]), and $`\mathrm{Aut}_A(k/A) = A^\times` because
$`\mathrm{End}_A(k/A) = A` by completeness. This half is the remaining work.
Uniqueness is proved: it is {bpref "galois_unit"}[].
:::

:::definition "galois_unit" (parent := "theorem2") (lean := "FormalGroup.LubinTate.galoisUnit, FormalGroup.LubinTate.eq_galoisUnit") (uses := "galois_action, torsion")
Rather than assert the unit of (d) exists and is unique, it is *named*: $`u_\tau` is the unit
supplied by the existence half, and any unit acting on $`\Lambda_f` the way $`\tau` does equals
it.
:::

:::proof "galois_unit"
Uniqueness reduces to faithfulness of the $`A`-action on $`\Lambda_f`: if $`a` and $`b` agree on
all torsion then $`a - b` kills each generator $`\lambda_m` of $`\Lambda_{f,m}`, hence is
divisible by every $`\pi^m`, hence is zero because $`A` is $`\pi`-adically separated
(Krull intersection for the Noetherian local ring $`A`).
:::

:::theorem "thm2_recip_iso" (parent := "theorem2") (lean := "FormalGroup.LubinTate.galoisUnitEquiv, FormalGroup.LubinTate.galoisUnit_bijective") (uses := "galois_unit, lubin_tate_field")
*Theorem 2(e).* The map $`\tau \mapsto u_\tau` of (d) is an isomorphism
$`\mathrm{Gal}(L_\pi/k) \cong A^\times`, matching $`G_{\pi,m}` with
$`A^\times/(1 + \pi^m A)`.

Stated as two properties of the already-constructed map rather than as the bare existence of
some isomorphism: an unqualified existence statement gives no way to know that the isomorphism
obtained is the reciprocity one, and nothing about the Galois action could be recovered from it.
:::

:::proof "thm2_recip_iso" (uses := "galois_unit_inj, galois_unit_surj")
Assemble {bpref "galois_unit_inj"}[] and {bpref "galois_unit_surj"}[] with multiplicativity.
:::

:::lemma_ "galois_unit_inj" (parent := "theorem2") (lean := "FormalGroup.LubinTate.galoisUnit_injective") (uses := "galois_faithful, galois_unit")
Injectivity of $`\tau \mapsto u_\tau`.
:::

:::proof "galois_unit_inj"
Two automorphisms with the same unit act identically on $`\Lambda_f`, hence are equal by
{bpref "galois_faithful"}[].
:::

:::lemma_ "galois_unit_surj" (parent := "theorem2") (lean := "FormalGroup.LubinTate.galoisUnit_surjective, FormalGroup.LubinTate.galoisUnit_mul") (uses := "galois_unit, standard_series")
Multiplicativity and surjectivity of $`\tau \mapsto u_\tau`. This is the substantive half.
:::

:::proof "galois_unit_surj"
For the standard series ({bpref "standard_series"}[]) a primitive $`\alpha \in \Lambda_{f,n}`
is a root of $`f^{(n)}(X)/f^{(n-1)}(X) = f^{(n-1)}(X)^{q-1} + \pi`, which is Eisenstein of
degree $`q^n - q^{n-1}`. So $`\mathrm{Gal}(K_{\pi,n}/k)` has order at least
$`(q-1)q^{n-1}`, which is exactly the order of $`A^\times/(1+\pi^n A)`; the two therefore
agree, and passing to the inverse limit gives $`\mathrm{Gal} \cong A^\times`. Carrying this out
needs the tower $`K_{\pi,n}` indexed by $`n`, which the single-extension setting does not
provide.
:::

:::theorem "thm2_pi_is_norm" (parent := "theorem2") (lean := "FormalGroup.LubinTate.theorem2_pi_isNorm") (uses := "torsion")
*Theorem 2(f).* $`\pi` is a norm from $`L_{\pi,m}`: there is $`y \in L` with
$`N_{L/k}(y) = \pi`.
:::

:::proof "thm2_pi_is_norm" (uses := "norm_neg_gen, standard_series")
Let $`\alpha \in \Lambda_{f,n}` be primitive; then $`f^{(n)}(X)/f^{(n-1)}(X)` is monic with
constant coefficient $`\pi` and is the minimal polynomial of $`\alpha`, so the witness is
$`-\alpha` and {bpref "norm_neg_gen"}[] computes its norm. The formalized statement takes the
power basis and the value of the constant coefficient as hypotheses, since producing them needs
the tower $`K_{\pi,n}` and the standard series ({bpref "standard_series"}[]).
:::

:::lemma_ "norm_neg_gen" (parent := "theorem2") (lean := "FormalGroup.LubinTate.norm_neg_gen_eq_coeff_zero_minpoly, FormalGroup.LubinTate.piNormWitness")
If $`\alpha` generates $`L` over $`k`, then $`N_{L/k}(-\alpha)` is the constant coefficient of
the minimal polynomial of $`\alpha`.
:::

:::proof "norm_neg_gen"
$`N(-\alpha) = N(-1) \cdot N(\alpha) = (-1)^{[L:k]} \cdot (-1)^{[L:k]} m(0) = m(0)`, the two
signs cancelling.
:::
