# Noncritical Dirichlet values over pure periods and lower cyclotomic levels

Research draft, 13 December 2026. Uses the theorems
listed below. We treat every positive integer argument $n\ge2$ at
once, including all conductors. The proof uses a depth-one quotient,
even when the competing field contains periods of unbounded depth.

Let $k=\overline{\mathbf Q}\subset\mathbf C$. A Dirichlet character
is indexed by its **primitive** representative, conductor $f_\chi$.
Include the trivial character of conductor one. Put
$$
 \mathscr D=\{(n,\chi): n\ge2,\ \chi(-1)=(-1)^{n-1}\}.
$$
Let $\mathcal P$ be generated over $k$ by all periods of smooth
projective varieties over $k$, all Tate periods and all logarithms
of nonzero algebraic numbers. It includes $\pi$ and contains all
rational Gamma values after algebraic closure by the beta integral
argument in [the Gamma note](gamma.md).

Write $F_M=\mathbf Q(\mu_M)$. Let $\mathcal C_M$ be the algebraic
closure in $\mathbf C$ of $\mathcal P$ together with periods of
all objects of the mixed Tate category $\mathrm{MT}(F_M)$ whose
realizations have compatible presentations in **(O)**. Here and
below comparison is taken at the fixed inclusion in $\mathbf C$.
This includes all cyclotomic multiple zeta values of level $M$,
including regularized path coefficients. No conjecture that those
generate the full category is required.

**Theorem 1.** The numbers
$$
 L(n,\chi),\qquad (n,\chi)\in\mathscr D,
$$
are algebraically independent over $\overline{\mathcal P}$. Over
$\mathcal C_M$ discard precisely those with $f_\chi\mid M$.
The discarded ones belong to $\mathcal C_M$, and the remaining
ones are jointly algebraically independent over it. More generally,
for any finite list of competing levels $M_1,\ldots,M_s$, discard
the characters whose conductor divides **some** $M_i$ and take the
algebraic closure of the compositum of the corresponding fields.

Consequently Catalan's constant $L(2,\chi_{-4})$ is transcendental
even over the compositum of **all** levels not divisible by four,
all ordinary multiple zeta values, all logarithms of algebraic
numbers and all smooth projective periods. Infinite composita here
are handled one finite subcollection at a time.

### Inputs and scope

* **(O)** OpenAI, [Monodromy and algebraic relations among periods](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf),
  Theorem 7.3, as stated in the [companion note](README.md).
* **(Z)** OpenAI, [Algebraic independence of odd zeta values](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf),
  the comparison inputs Lemma 3.1 and §§3–4. We use their integral
  comparison and path constructions, extending the density argument
  from the unramified category over the integers to arbitrary finite
  lists over number fields. The numerical odd zeta theorem alone
  would not suffice.
* **(DG)** P. Deligne and A. Goncharov, [Groupes fondamentaux motiviques
  de Tate mixte](https://arxiv.org/abs/math/0302267), especially §§1–2,
  §§4–6, Proposition 5.17, equations (5.19.2), (6.7.1) and the proof
  of Theorem 6.8. This supplies the motivic actions and their relation
  to the straight paths. We detail which parts of the depth-one
  calculation we use. We do not assume freeness of any cyclotomic
  multiple zeta algebra.

### 1. Mixed Tate comparisons with pure periods held fixed

We give the details of the transfer because merely adjoining unrelated
numbers to the base in an ordinary independence theorem is invalid.

**Lemma.** For a number field $F$ and a finite collection in
$\mathrm{MT}(F)$ containing the Tate line, the connected dyadic
monodromy is the full Betti tensor group of the subcategory they
generate, after scalar extension. If the systems admit presentations
in (O), their comparison point can therefore be moved throughout
the orbit of the unipotent radical of this group in any proposed
polynomial relation, even holding fixed an arbitrary finite list
of smooth projective periods.

**Proof.** Write $H$ for the tensor group, $U$ for the unipotent
kernel of the Tate character. The character is onto and the weight
quotients are Tate. As in (Z) §4.1, the dual of $U^{\rm ab}$ in
character $n>0$ records the extensions of the unit by $\mathbf Q(n)$
inside this full subcategory. They inject into
$\mathrm{Ext}^1_{\mathrm{MT}(F)}(\mathbf Q(0),\mathbf Q(n))$.
Dyadic realization detects any finite set of independent extensions
even after tensoring with $\mathbf Q_2$:

* At $n=1$ the group is $F^\times\otimes\mathbf Q$. Work with
  finitely many $S$-units containing representatives. Their group
  is finitely generated and saturated in $F^\times$ by valuations
  outside $S$. The finite-level Kummer injections therefore give
  injectivity on the torsion-free part after tensoring with
  $\mathbf Q_2$.
* At $n\ge2$ first restrict to $F(i)$, injective rationally by norm.
  The proof of (Z) Lemma 4.1 for its field $\mathbf Q(i)$ applies
  verbatim to this totally imaginary number field. Specifically its
  absolute Galois group has cohomological dimension two at all
  primes. Borel's weight computation and finite-coefficient
  Beilinson–Lichtenbaum comparison give vanishing of integral
  motivic cohomology in negative degrees and degrees at least four
  as in that proof (above the twist use the field cycle complex).
  Thus $H^1_{\rm mot}(F(i),\mathbf Z(n))$ is a subquotient of
  $K_{2n-1}(F(i))$ by the Bloch–Lichtenbaum sequence and is finitely
  generated by Quillen localization and finite generation for rings
  of integers. The coefficient exact sequence injects its quotient
  modulo $2^a$ into finite-coefficient degree one, identified with
  étale degree one. By (Z) Lemma 3.1 these are the reductions of
  the realized integral cocycles. Clearing a common power of two in
  any proposed dyadic coboundary relation and passing to the inverse
  limit therefore detects all coefficients.

The Zariski closure of the dyadic image projects onto the Tate
torus by cyclotomy. If its intersection with $U$ had proper image
in $U^{\rm ab}$, a nonzero equivariant linear form in one character
would give an extension splitting on that closure, since the
remaining action on it would factor through a torus. This contradicts
injectivity. Surjectivity on the abelianization gives all of $U$ by
the lower central series of its nilpotent Lie algebra. This proves
the first assertion, unchanged by finite extension since $H$ is
connected.

To add pure systems, project the joint connected Lie algebra onto
$\mathrm{Lie}(H)$. The radical $\mathrm{Lie}(U)$ has only strictly
negative Frobenius weights from the Tate grading (equivalently use
the opposite convention consistently for Frobenius and its inverse).
Indeed the graded action there is by positive powers of $\mathbf Q(1)$.
Each pure spectator's endomorphism space has only weight zero.
Generalized nonzero-weight spaces for one common good Frobenius lift
therefore project onto the radical while killing all pure spectators.
This argument does not require semisimplicity of the pure systems.
The whole radical action is consequently available fixing the pure
spectators. This assertion descends to the rational Betti groups by
(O) and the rational tensor group just identified, hence holds on
complex points. Transporting the group action through comparison one
can equivalently use the de Rham tensor action on the other side
of the matrix. This proves the lemma. $\square$

The path objects used below have the required presentations. More
explicitly, apply (Z) §3 to
$Y=\mathbf P^1-\{0,\infty,\mu_N\}$ over $F_N$ with the given
tangents at zero and one. For ordinary distinct endpoints the same
Beilinson pair on $Y^j$ has the endpoint and successive diagonal
divisors cut out by the coordinate differences, exactly the setup
of the suspension in Lemma 3.3 of (Z). The ordered affine curve
coordinate is unchanged by deleting the extra points. For tangents,
(DG) §§4.5–4.11 recover the transport of the local monodromy and
the missing winding by a Kummer torsor. One may use ordinary auxiliary
points $1/2,-1/2$; the Kummer ratios for the two unit tangents
with the matching sign at one are $2$. The completed free Lie
centralizer of a puncture generator remains its span with these
extra punctures. Thus finite truncations are subquotients of
tensor constructions in ordinary paths and Tate lines exactly as
in (Z) §3.1. The determinant is Tate by the length filtration,
allowing duals. Comparison of all maps is the numerical-field
case of (Z) Lemma 3.1 and (DG)'s realization construction.

### 2. Independent translations of the Dirichlet coordinates

Take $N$ divisible by all conductors and competing levels needed in
one proposed relation. Use (DG)'s graded fiber functor $\omega$ on
$\mathrm{MT}(F_N)$, canonically giving de Rham after scalar extension
by Proposition 2.10. The group $G=(\mathbf Z/N)^\times$ acts on this
tensor group and its graded Lie algebra: change the base-field
coefficients of motives, identifying $\omega$ via the graded Tate
quotients. In particular the map from the unipotent Lie algebra
$\mathfrak u_N$ to the depth-one space in (DG) §6 is equivariant
for permutation of the indices $\zeta\mapsto\zeta^u$. This follows
also from the path description: conjugation permutes the deleted
points and their local generators, fixes the rational tangents at
zero and one, and fixes $e_0$. We index the full vector
by $\zeta$ so the numerical entries are
$\mathrm{Li}_n(\zeta^{-1})$ up to an overall sign.

Here are the precise depth-one facts needed. The straight path
series in (DG) Proposition 5.17 has coefficient
$-\mathrm{Li}_n(\zeta^{-1})$ on $e_0^{n-1}e_\zeta$ for $n\ge2$.
Its $e_0$ coefficient vanishes. The unipotent action on this series
is by the group law of (DG) (5.12.1). Both the acting series and
the path have no pure $e_0$ terms of positive degree. Modulo words
with at least two puncture letters $e_\zeta$, the conjugations of
the puncture generators are therefore trivial, and multiplication
adds the depth-one vectors. Thus an element in graded Lie degree
$n$ acts after exponentiation by *translation* of these coefficients
in degree $n$ only.

For each $n\ge2$ the complex image of this degree contains
$$
 v_u=\left(\mathrm{Li}_n(\zeta^{-u})
       +(-1)^{n-1}\mathrm{Li}_n(\zeta^{u})\right)_{\zeta\in\mu_N}
       \qquad(u\in G).
$$
Indeed (DG) (6.7.1) and (6.10.2) identify the depth-one vector
of the path at each embedding modulo $(2\pi i)^n$ times the
**rational** depth-one space with an element of the complexified
image. Adding its conjugate times $(-1)^{n-1}$ removes that
ambiguity because the image is defined over the rationals. This
is the real/imaginary-part step of (DG) §6.10. They work in
$\mathrm{MT}(\mathcal O_{F_N}[1/N])$, a full tensor subcategory
of $\mathrm{MT}(F_N)$, so the same image is obtained from the
larger category. All calculations can be made on finite weight
truncations. The depth-one coefficient uses the straight Betti
path and the indicated de Rham word, so the de Rham action here
is precisely one allowed by the lemma, after choosing the inverse
comparison orientation if necessary.

Fix compatible $\zeta_f=\exp(2\pi i/f)$ for $f\mid N$. For
primitive $\chi$ of conductor $f$, the Gauss transform is
$$
 \sum_{a\in G_f}\bar\chi(a)\mathrm{Li}_n(\zeta_f^a)
       =\tau(\bar\chi)L(n,\chi).
$$
It follows by summing the absolutely convergent series and using
the primitive Gauss sum identity, also for $f=1$ by convention.
The linear functional on depth-one coordinates obtained by taking
indices $\zeta=\zeta_f^{-a}$ and coefficients
$\bar\chi(a)/\tau(\bar\chi)$ therefore evaluates $v_u$ to
$$
 2\chi(u)L(n,\chi)
$$
for $(n,\chi)\in\mathscr D$. These factors are nonzero by the Euler
product at $n>1$. Distinct characters of the given degree are
independent on $G$. The image consequently projects onto the entire
coordinate space of requested Dirichlet translations. Moreover a
translation affecting just the $\chi$ coordinate can be lifted
in the appropriate single character space of $\mathfrak u_N$
by applying the finite-group idempotent. Inverting the convention
for the action inverts the character, immaterial for its conductor.

### 3. Keeping all smaller levels fixed

If $f_\chi\nmid M$ with $M\mid N$, the character is nontrivial
on $\mathrm{Gal}(F_N/F_M)$. This subgroup acts trivially on all
base changes of objects from $\mathrm{MT}(F_M)$ in the graded
fiber identification. Indeed the canonical descent isomorphisms
are the identity on the Tate-graded coordinates. Consequently a
Lie vector in the indicated character space has **zero action on
each such object**, even on its higher-depth parts. This argument
works simultaneously for every competing level avoiding the
conductor. Merely killing each lower-level abelianization would
not justify the assertion about higher depth.

To include arbitrary algebraic logarithms, extend to a common
number field $F$ containing their arguments. The map on graded
unipotent Lie algebras from $F$ to $F_N$ is surjective in the
degrees used here. Indeed on the abelianization this follows by
duality from injectivity of restriction on motivic extensions by
norm, including Kummer theory in degree one. Surjectivity on finite
nilpotent quotients follows by the lower central series. Equivalently
one may use the full subcategory generated by the finite list and
the same argument on its extension spaces. A lift can be taken
homogeneous, so in degree $n\ge2$ it kills the two-step Kummer
objects whose only weight jump is degree one. The projection to
objects originally over $F_N$ is unchanged.

The lemma now supplies the indicated independent translations in
(O) even with all pure systems held fixed. For a relation over the
field generated by the finitely many spectators, clear denominators.
With those coefficients fixed the translated tuple fills an affine
space, forcing each coefficient to vanish. Passage to an algebraic
closure of the coefficient field preserves algebraic independence.
Conversely the Gauss transform realizes every discarded value in the
corresponding level. This proves Theorem 1. $\square$

### 4. Equality, exact level and an obstruction to descent

At positive integer arguments $n\ge2$ this gives the entire relation
ideal over $k$ of Dirichlet values together with $\pi$ and rational
Gamma values, using (O) also for [Theorem A](gamma.md). First
remove imprimitive Euler factors, all nonzero algebraic numbers.
For parity $\chi(-1)=(-1)^n$ the primitive Gauss transform and the
Fourier expansion of the Bernoulli polynomial express the value as
an explicit algebraic multiple of $\pi^n$:
$$
 2\tau(\bar\chi)L(n,\chi)
   =-\frac{(2\pi i)^n}{n!}
      \sum_{a\in G_{f_\chi}}\bar\chi(a)B_n(\{a/f_\chi\}).
$$
The identity holds at the endpoints for $n\ge2$. The remaining
primitive values are free polynomial variables over the Gamma field
by Theorem 1, and the Gamma weight algorithm determines the
coefficient identities. Evaluation of a fixed algebraic linear
combination of root-of-unity polylogarithms reduces to this same
test: on each exact denominator expand the function of the unit
numerator in characters, or expand the periodic coefficients
$\zeta^m$ on the finitely many classes $\gcd(m,N)=d$ and sum the
resulting $d^{-n}L(n,\chi)$.

For an isolated number algebraic over the field of these primitive
noncritical values and $\overline{\mathcal P}$, take the set of
variables on which its algebraic differential over
$\overline{\mathcal P}$ has nonzero coefficient. Call that set
$J$. It is finite. Then the number belongs to the algebraic closure
of the compositum of $\mathcal C_{M_i}$ precisely when every
$(n,\chi)\in J$ has $f_\chi$ dividing at least one $M_i$. Indeed
vanishing of the omitted derivatives is equivalent to algebraicity
over the remaining variables by the differential criterion in
characteristic zero. Conversely the omitted variables stay independent
over the entire compositum by Theorem 1, so adjoining an element
of that closure cannot create dependence among them. Equivalently
compute the transcendence degree in both orders. For a single level
the least allowable level is the least common multiple of these
conductors. This shows why an arbitrary depth of iterated integration
at inadequate levels cannot compensate for a missing character.
