import Verso
import VersoManual
import VersoBlueprint

import FormalGroupLaws.LubinTateTheory.Theorem2

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Points of the formal group and the Galois action" =>

:::group "points"
Equations (12) and (13) of the paper: the points of the formal group in the maximal ideal of a
finite extension form a module over the ring of integers, together with the arithmetic input
needed to let the Galois group act on them.
:::

:::definition "point" (parent := "points") (lean := "FormalGroup.LubinTate.Point") (uses := "formal_group")
*Equation (12).* For a finite extension $`L/k` let $`M_f(L) = F_f(\mathfrak{m}_L)` be the set of
topologically nilpotent elements of $`\mathcal{O}_L`, with addition

$$`x +_f y = F_f(x, y).`

Convergence is guaranteed because $`F_f` has no constant term and $`x, y` lie in the maximal
ideal of a complete local ring; the group axioms are those of {bpref "formal_group"}[].
:::

:::theorem "integer_integral_closure" (parent := "points") (lean := "ValuativeRel.instIsIntegralClosure_integer, ValuativeRel.instIsIntegral_integer, ValuativeRel.instFinite_integer")
For a finite extension $`L/k` of nonarchimedean local fields, $`\mathcal{O}_L` is the integral
closure of $`\mathcal{O}_k` in $`L`; in particular $`\mathcal{O}_L` is integral over
$`\mathcal{O}_k`, and module-finite when $`L/k` is separable.

This is general valuation theory rather than Lubin–Tate theory, and is proved in
`FormalGroupLaws.ForMathlib.ValuationIntegersExtension` with a view towards upstreaming it to
Mathlib.
:::

:::proof "integer_integral_closure"
The valuation topology on $`L` restricts to that of $`k` and $`k` is complete, so the spectral
norm is the unique extension of the absolute value of $`k` to $`L`. An element of $`L` is
integral over $`\mathcal{O}_k` if and only if the coefficients of its minimal polynomial are
integral, which by the spectral-value characterization happens exactly when its own absolute
value is at most $`1`.
:::

:::definition "point_smul" (parent := "points") (lean := "FormalGroup.LubinTate.pointSMul") (uses := "point, smul_series")
*Equation (13).* For $`a \in A` and $`x \in M_f(L)`, set $`a \cdot x = [a]_f(x)`.
:::

:::theorem "module" (parent := "points") (lean := "FormalGroup.LubinTate.instModulePoint") (uses := "point, point_smul")
$`M_f(L)` is an $`A`-module: it is a formal $`A`-module of the extension $`L/k`.
:::

:::proof "module" (uses := "smul_one, smul_zero, smul_tower, smul_add")
Each module axiom is one identity of Theorem 1 evaluated at points:
`one_smul` is $`[1]_f = X` ({bpref "smul_one"}[]), `mul_smul` is
$`[a]_f \circ [b]_f = [ab]_f` ({bpref "smul_tower"}[]), `smul_add` is the homomorphism property
(8), `add_smul` is $`[a+b]_f = F_f([a]_f,[b]_f)` ({bpref "smul_add"}[]), and `zero_smul` is
$`[0]_f = 0`.
:::

:::lemma_ "galois_preserves_integers" (parent := "points") (lean := "FormalGroup.LubinTate.algEquiv_mem_integer, FormalGroup.LubinTate.galoisIntegerEquiv") (uses := "integer_integral_closure")
Every $`\sigma \in \mathrm{Gal}(L/k)` restricts to a ring automorphism of $`\mathcal{O}_L`.
:::

:::proof "galois_preserves_integers"
$`x \in \mathcal{O}_L` is integral over $`\mathcal{O}_k` and $`\sigma` fixes $`\mathcal{O}_k`, so
$`\sigma x` is integral as well; now use that $`\mathcal{O}_L` is integrally closed
({bpref "integer_integral_closure"}[]).
:::

:::lemma_ "nilpotent_iff_not_unit" (parent := "points") (lean := "FormalGroup.LubinTate.nilpotent_iff_not_isUnit")
In $`\mathcal{O}_L`, an element is topologically nilpotent if and only if it is not a unit,
i.e. if and only if it lies in $`\mathfrak{m}_L`.
:::

:::proof "nilpotent_iff_not_unit"
An element of $`\mathcal{O}_L` is a unit exactly when its valuation equals $`1`, and
$`a^n \to 0` exactly when its valuation is $`< 1`; the two conditions are complementary because
every element of $`\mathcal{O}_L` has valuation at most $`1`.
:::

:::definition "galois_action" (parent := "points") (lean := "FormalGroup.LubinTate.pointGaloisSMul") (uses := "point, galois_preserves_integers, nilpotent_iff_not_unit")
$`\mathrm{Gal}(L/k)` acts on $`M_f(L)` by $`\sigma \cdot x = \sigma(x)`. The action is by
$`A`-module automorphisms, because $`F_f` and every $`[a]_f` have coefficients in
$`A \subseteq k`, which $`\sigma` fixes.
:::

:::lemma_ "galois_continuous" (parent := "points") (lean := "FormalGroup.LubinTate.valuation_algEquiv_le, FormalGroup.LubinTate.continuous_algEquiv, FormalGroup.LubinTate.continuous_galoisInteger") (uses := "galois_preserves_integers")
Every $`\sigma \in \mathrm{Gal}(L/k)` is continuous: it preserves the valuative relation
$`v(x) \le v(y) \iff v(\sigma x) \le v(\sigma y)`, so it permutes the valuation balls.
:::

:::proof "galois_continuous"
For $`y \neq 0`, $`v(x) \le v(y)` says $`x/y \in \mathcal{O}_L`, hence
$`\sigma(x/y) = \sigma x/\sigma y \in \mathcal{O}_L`
({bpref "galois_preserves_integers"}[]); applying this to $`\sigma^{-1}` gives the converse and
the strict form. Given a target ball of radius $`\gamma`, write $`\gamma = v(s)` and take the
source ball of radius $`v(\sigma^{-1}s)`.
:::

:::lemma_ "galois_linear" (parent := "points") (lean := "FormalGroup.LubinTate.pointGaloisSMul_smul, FormalGroup.FormalGroupHom.applyPoint_map, FormalGroup.LubinTate.pointGaloisSMul_mul") (uses := "galois_action, galois_continuous, module")
The Galois action is $`A`-linear: $`\sigma([a]_f(x)) = [a]_f(\sigma x)`, and
$`(\sigma\tau)\cdot x = \sigma\cdot(\tau\cdot x)`.
:::

:::proof "galois_linear" (uses := "galois_continuous")
$`[a]_f(x)` is the sum of a power series whose coefficients lie in $`A`, so they are fixed by
$`\sigma`; the sum may be moved through $`\sigma` because $`\sigma` is continuous on
$`\mathcal{O}_L` ({bpref "galois_continuous"}[]).
:::

:::definition "torsion" (parent := "points") (lean := "FormalGroup.LubinTate.torsion, FormalGroup.LubinTate.torsionAll") (uses := "module")
$`\Lambda_{f,m} = \ker([\pi^m]_f) \subseteq M_f(L)` is the $`\pi^m`-torsion submodule, and
$`\Lambda_f = \bigcup_m \Lambda_{f,m}` is the full $`\pi`-power torsion.
:::
