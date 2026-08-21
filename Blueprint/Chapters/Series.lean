import Verso
import VersoManual
import VersoBlueprint

import FormalGroupLaws.LubinTateTheory.ConstructiveLem
import FormalGroupLaws.LubinTateTheory.StandardSeries

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The Lubin–Tate series and the constructive lemma" =>

Throughout, $`k` is a nonarchimedean local field with ring of integers $`A = \mathcal{O}_k`,
maximal ideal $`\mathfrak{m}`, prime element $`\pi`, and residue field of size $`q`.
In the formalization these are `K`, `𝒪[K]`, `𝓂[K]`, `π : (valuation K).Uniformizer` and
`Fintype.card 𝓀[K]`.

:::author "wenrong" (name := "Wenrong Zou")
:::

:::group "series"
Section 1 of Lubin–Tate, up to the constructive lemma: the set of series attached to a prime,
and the inductive construction producing all the power series of Theorem 1.
:::

:::definition "series_set" (parent := "series") (lean := "FormalGroup.LubinTate.𝓕")
*Equation (1).* $`\mathcal{F}_\pi` is the set of power series $`f \in A[[X]]` with

$$`f(X) \equiv \pi X \pmod{\deg 2}, \qquad f(X) \equiv X^q \pmod{\pi}.`

The standard example is $`f(X) = \pi X + X^q`.
:::

:::lemma_ "series_constant_coeff" (parent := "series") (lean := "FormalGroup.LubinTate.constantCoeff_F")
Every $`f \in \mathcal{F}_\pi` has zero constant term, so it can be substituted into other
power series. This is immediate from {uses "series_set"}[].
:::

:::proof "series_constant_coeff"
Read off the degree-$`0` coefficient from $`f(X) \equiv \pi X \pmod{\deg 2}`.
:::

:::lemma_ "series_coeff_one" (parent := "series") (lean := "FormalGroup.LubinTate.coeff_one_F")
The linear coefficient of $`f \in \mathcal{F}_\pi` is exactly $`\pi`, again by
{uses "series_set"}[].
:::

:::proof "series_coeff_one"
Read off the degree-$`1` coefficient from $`f(X) \equiv \pi X \pmod{\deg 2}`.
:::

:::definition "standard_series" (parent := "series") (lean := "FormalGroup.LubinTate.standardSeries") (uses := "series_set")
The standard Lubin–Tate series $`f(X) = \pi X + X^q`, the concrete *polynomial* member of
$`\mathcal{F}_\pi`. It is what makes the iterate quotient $`f^{(n)}(X)/f^{(n-1)}(X)` a
polynomial, hence the Eisenstein argument possible; a general element of $`\mathcal{F}_\pi` is
only a power series. Its existence also shows $`\mathcal{F}_\pi` is nonempty, so the theory is
not vacuous.
:::

:::proof "standard_series"
The truncation and congruence conditions are immediate: $`\pi X + X^q` has degree-1 part
$`\pi X` because $`q \geq 2`, and it is congruent to $`X^q` modulo $`\mathfrak{m}` because
$`\pi \in \mathfrak{m}`.
:::

:::definition "phi" (parent := "series") (lean := "FormalGroup.LubinTate.Phi, FormalGroup.LubinTate.Phi_aux")
Given $`f, g \in \mathcal{F}_\pi` and a linear form $`L(X_1,\dots,X_n) = \sum a_i X_i` with
$`a_i \in A`, the series $`\Phi_{f,g}(a)` is built degree by degree: $`\Phi_1 = L`, and
$`\Phi_{n+1} = \Phi_n + (\text{homogeneous correction of degree } n+1)`, the correction being
forced by the congruence $`f \circ \Phi_n \equiv \Phi_n \circ g \pmod{\deg n+1}`.
The formalization keeps the partial sums as `Phi_aux` and reads off the coefficients of the
limit series in `Phi`.
:::

:::lemma_ "constructive_lemma" (parent := "series") (lean := "FormalGroup.LubinTate.constructive_lemma") (uses := "phi, series_set")
*Lemma 1 (constructive lemma).* For $`f, g \in \mathcal{F}_\pi` and any linear form $`L` over
$`A` there is a power series $`\Phi = \Phi_{f,g}(L)` with

$$`\Phi \equiv L \pmod{\deg 2}, \qquad f(\Phi(X_1,\dots,X_n)) = \Phi(g(X_1),\dots,g(X_n)).`
:::

:::proof "constructive_lemma"
By induction on the degree. Suppose $`\Phi_n` satisfies the functional equation modulo degree
$`n+1`. The obstruction $`f \circ \Phi_n - \Phi_n \circ g` is congruent to $`0` modulo $`\pi`
because both $`f` and $`g` are congruent to the $`q`-power Frobenius modulo $`\pi`; writing the
degree-$`(n+1)` homogeneous part of the obstruction as $`\pi \cdot E_{n+1}`, the correction
$`\Phi_{n+1} = \Phi_n - E_{n+1}/(\pi^{n+1} - \pi)` works, since $`\pi^{n+1} - \pi` is
$`\pi` times a unit. The formalization carries this out in `Phi_aux` and its coefficient lemmas.
:::

:::lemma_ "constructive_lemma_unique" (parent := "series") (lean := "FormalGroup.LubinTate.constructive_lemma_unique") (uses := "constructive_lemma")
The series $`\Phi_{f,g}(L)` of {bpref "constructive_lemma"}[] is the *unique* solution with the
prescribed linear part.
:::

:::proof "constructive_lemma_unique"
Two solutions agree modulo degree $`2`; if they first differ in degree $`n+1`, comparing the
degree-$`(n+1)` parts of the functional equation forces $`(\pi^{n+1} - \pi) \cdot D = 0` for the
difference $`D`, and $`A` is a domain with $`\pi^{n+1} \neq \pi`.
:::
