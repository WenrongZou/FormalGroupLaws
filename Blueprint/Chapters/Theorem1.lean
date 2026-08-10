import Verso
import VersoManual
import VersoBlueprint

import FormalGroupLaws.LubinTateTheory.Basic

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Theorem 1: the formal module structure" =>

:::group "theorem1"
Theorem 1 of Lubin–Tate, equations (4)–(11): the formal group law attached to a Lubin–Tate
series, and the action of the ring of integers making it a formal module.
:::

:::theorem "formal_group" (parent := "theorem1") (lean := "FormalGroup.LubinTate.formalGroup") (uses := "constructive_lemma, constructive_lemma_unique")
*Equation (4).* For $`f \in \mathcal{F}_\pi` there is a unique formal group law
$`F_f \in A[[X,Y]]` with

$$`F_f(X, Y) \equiv X + Y \pmod{\deg 2}, \qquad f(F_f(X,Y)) = F_f(f(X), f(Y)).`

It is commutative and associative, and $`f` itself is an endomorphism of $`F_f`.
:::

:::proof "formal_group"
Take $`F_f = \Phi_{f,f}(X + Y)` from {uses "constructive_lemma"}[]. Both associativity
$`F(F(X,Y),Z) = F(X,F(Y,Z))` and commutativity $`F(X,Y) = F(Y,X)` are two solutions of the same
constructive-lemma problem with the same linear part, so uniqueness
({uses "constructive_lemma_unique"}[]) gives the identities.
:::

:::definition "smul_series" (parent := "theorem1") (lean := "FormalGroup.LubinTate.SMul") (uses := "constructive_lemma")
*Equation (5).* For $`f, g \in \mathcal{F}_\pi` and $`a \in A`, set
$`[a]_{f,g} = \Phi_{f,g}(aX)`, the unique series with

$$`[a]_{f,g}(X) \equiv aX \pmod{\deg 2}, \qquad f \circ [a]_{f,g} = [a]_{f,g} \circ g.`

We write $`[a]_f = [a]_{f,f}`. In Lean this is packaged as a `FormalGroupHom (F g) (F f)`, so
*equation (8)* — that $`[a]_{f,g}` is a homomorphism of formal groups,
$`[a](F_g(X,Y)) = F_f([a](X), [a](Y))` — is part of the definition, proved by the same
uniqueness argument.
:::

:::lemma_ "smul_pi" (parent := "theorem1") (lean := "FormalGroup.LubinTate.SMul_pi") (uses := "smul_series")
*Equation (6)/(7).* $`[\pi]_f = f`: the defining series is itself the action of the prime.
:::

:::proof "smul_pi"
$`f` has linear coefficient $`\pi` and commutes with $`f`, so it solves the problem defining
$`[\pi]_f`; conclude by uniqueness.
:::

:::lemma_ "smul_one" (parent := "theorem1") (lean := "FormalGroup.LubinTate.SMul_one") (uses := "smul_series")
*Equation (11).* $`[1]_f = X`.
:::

:::proof "smul_one"
$`X` has linear part $`X` and trivially satisfies $`f \circ X = X \circ f`, so it is *the*
solution defining $`[1]_f`.
:::

:::lemma_ "smul_zero" (parent := "theorem1") (lean := "FormalGroup.LubinTate.SMul_zero") (uses := "smul_series")
$`[0]_f = 0`.
:::

:::proof "smul_zero"
The zero series has linear part $`0 \cdot X` and satisfies the functional equation because $`f`
has no constant term.
:::

:::lemma_ "smul_tower" (parent := "theorem1") (lean := "FormalGroup.LubinTate.SMul_tower") (uses := "smul_series")
*Equation (9).* $`[a]_{f,g} \circ [b]_{g,h} = [ab]_{f,h}`; in particular
$`[a]_f \circ [b]_f = [ab]_f`.
:::

:::proof "smul_tower"
Both sides solve the constructive-lemma problem for the pair $`(f, h)` with linear part $`abX`.
:::

:::lemma_ "smul_add" (parent := "theorem1") (lean := "FormalGroup.LubinTate.SMul_add") (uses := "smul_series, formal_group")
*Equation (10).* $`[a + b]_{f,g} = F_f([a]_{f,g}, [b]_{f,g})`.
:::

:::proof "smul_add"
The right-hand side has linear part $`(a+b)X` and, using that $`F_f` intertwines $`f`
({bpref "formal_group"}[]), commutes with $`f` and $`g` in the required sense. Uniqueness applies.
:::
