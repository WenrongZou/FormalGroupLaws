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
finite extension $`L/k` taken large enough. Modelling $`M_f(k_s)` and the inverse limit
$`G_\pi` faithfully is tracked as remaining infrastructure work.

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

:::proof "thm2_galois_scalar" (uses := "thm2_torsionAll_iso")
$`\tau` is an $`A`-module automorphism of $`\Lambda_f \cong k/A`
({bpref "thm2_torsionAll_iso"}[]), and $`\mathrm{Aut}_A(k/A) = A^\times` because
$`\mathrm{End}_A(k/A) = A` by completeness.
:::

:::theorem "thm2_recip_iso" (parent := "theorem2") (lean := "FormalGroup.LubinTate.theorem2_recip_iso") (uses := "thm2_galois_scalar")
*Theorem 2(e).* The map $`\tau \mapsto u` of (d) is an isomorphism
$`\mathrm{Gal}(L_\pi/k) \cong A^\times`, matching $`G_{\pi,m}` with
$`A^\times/(1 + \pi^m A)`.
:::

:::proof "thm2_recip_iso"
Injectivity is clear since $`L_\pi = k(\Lambda_f)`. Surjectivity follows by counting: the
$`\pi^m`-torsion generates a totally ramified extension of degree $`q^{m-1}(q-1)`, which is the
order of $`A^\times/(1+\pi^m A)`, using that $`f` is Eisenstein at each level.
:::

:::theorem "thm2_pi_is_norm" (parent := "theorem2") (lean := "FormalGroup.LubinTate.theorem2_pi_isNorm") (uses := "torsion")
*Theorem 2(f).* $`\pi` is a norm from $`L_{\pi,m}`: there is $`y \in L` with
$`N_{L/k}(y) = \pi`.
:::

:::proof "thm2_pi_is_norm"
Take $`y` a root of the Eisenstein series cutting out $`\Lambda_{f,m}`; the constant term of its
minimal polynomial is $`\pm\pi` up to a norm from the previous level.
:::
