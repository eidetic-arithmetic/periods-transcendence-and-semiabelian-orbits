# Dirichlet conductors and polylogarithm independence — research drafts

Research manuscripts from Jason Gray's period-recovery program, dated **13 December 2026** in their original sources. Public draft collection assembled 23 December 2026. These are original Markdown proof texts, preserved byte-for-byte (see [source provenance](SOURCE-BLOBS.tsv)), not a replacement for the repository's released five-theorem paper.

**Scope and verification:** The independence claims are deductions from the cited orbit and comparison theorems **(O)** and **(Z)** under their stated compatible-presentation hypotheses, together with the classical mixed Tate and related inputs specified in each note. The extensions to number fields, the construction of compatible path presentations, and the full simultaneous orbit/ramification arguments are steps of these manuscripts, not existing Lean-checked theorems. None of the three headline manuscripts has a matching full Lean formalization in this release. No external priority claim or independent peer-review verdict is made. The finite tests below do not establish a transcendence theorem.

## Reading order

| Manuscript | Main assertions and limitations |
|---|---|
| [Noncritical Dirichlet values over pure periods and lower cyclotomic levels](dirichlet.md) | Theorem 1 claims joint algebraic independence of the primitive noncritical values $L(n,\chi)$, $n\ge2$, with $\chi(-1)=(-1)^{n-1}$, over the algebraic closure of pure projective periods, Tate periods and algebraic logarithms. With competing compatibly presented mixed Tate levels, exclude precisely the characters whose conductors divide one of the levels; the others remain jointly independent. This gives the manuscript's Catalan-constant consequence. See §§1–3 for the transfer lemma and the full higher-depth spectator argument, and §4 for relation and exact-level deductions. |
| [Eventual algebraic independence for polylogarithms at arbitrary algebraic points](polylog.md) | Theorem 1 computes a sufficient eventual cutoff by a periodic matrix, with a fixed coefficient field and lower-order readings. Theorem 2 gives uniform sufficient cutoffs at singleton classes, including order four at $1/2$ and order two at $1/3$. Theorem 3 supplies an independent family of arbitrary-depth Lyndon words with each index above the stipulated cutoff. It is not a spanning classification of all higher-depth relations. Preserve the oriented-point/path and branch conventions. |
| [All weights and all depths at the reciprocal primes](lyndon.md) | Theorem 1 gives a finite wedge test over $\mathbf Q$ for independence in every length at least two; for algebraic arguments over a common number field, only the sufficient direction is asserted. In particular the joint odd-reciprocal-prime result excludes $p=2$. Theorem 2 claims the specified Lyndon readings force a full prime set to occur in a single permitted mixed Tate system, even when competitors jointly cover every prime. It does not assert cyclotomic-word expressibility at the resulting level. |
| [Rational Gamma values and their exact conductors](gamma.md) | Companion dependency cited in the three notes: beta-integral realization, the weight computation for relations (Theorem A), and level/descent consequences. Uses (O) as stated. Do not conflate its free constants with the ordinary-period ring in the earlier released paper. |

The coefficient field in the two polylogarithm notes is the algebraic closure of the field generated over $\overline{\mathbf Q}$ by smooth projective periods, Tate periods, algebraic logarithms and **ordinary** multiple zeta values; replacing the latter by all cyclotomic levels changes the argument. The Dirichlet manuscript treats specified competing compatible cyclotomic categories separately. The earlier [published paper, Theorem 1.4](../../papers/periods-transcendence-and-semiabelian-orbits/Periods-Transcendence-and-Semiabelian-Orbits.tex) concerns the ordinary MZV weight grading and volume filtration and is unchanged.

## Additional cited inputs

The Dirichlet draft lists (O) Theorem 7.3; (Z) Lemma 3.1 and §§3–4, especially comparison and path constructions; and (DG), Deligne and Goncharov, [Groupes fondamentaux motiviques de Tate mixte](https://arxiv.org/abs/math/0302267), with section/proposition references in the proof. Consult its [Inputs and scope](dirichlet.md#inputs-and-scope) rather than substituting the numerical odd-zeta independence conclusion for the needed comparison machinery. The classical shuffle, Lyndon, distribution, inversion and Kummer steps are attributed in the notes.

## Finite checks

Run `node finite-checks.js` (no dependencies). The [recorded output](FINITE-CHECKS.txt) was independently computed from the same code in a JavaScript runtime on 23 December 2026. It checks exact small periodic-matrix and valuation-wedge fixtures and the prime support at $1/31$, using integer arithmetic only. This is not proof of any assertion involving monodromy, comparison, motivic periods, effective stopping in general, all words or an infinite family. No Lean replay or numerical transcendence experiment was performed for these drafts.

From the repository root, `sha256sum --check --strict SHA256SUMS` checks the release files, including these additions. Original papers, formal files, and tags have not been modified.

## Original dependency excerpt

The following is an exact excerpt from lines 28–73 of the original period-recovery guide at Math commit `875255dc2e08c39fcf55c6a598bc08be4efe71f1` (blob `5d04cf05fd76466136efbdb422f6a766cbc5c4fc`). It is the companion input formulation referenced by the original notes. Its wider abelian-path context is not part of this draft export. Its reported PDF hashes are historical source-note values, not fresh external PDF verification.

## Input and statement

Fix $k=\overline{\mathbf Q}\subset\mathbf C$. We use these inputs.

* **(O)** OpenAI, [Monodromy and algebraic relations among periods](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf),
  Theorem 7.3 and the definition on pp. 42–43, December 12 announcement.
  In the Betti marking the connected dyadic algebraic monodromy of a
  compatibly presented system descends to $\mathbf Q$. Every polynomial
  over $k$ vanishing at the inverse comparison matrix vanishes on its whole
  left orbit under this group over $\mathbf C$. We use the conclusion on
  **direct sums**. A separate transcendence degree estimate on each
  summand would be inadequate.
* For the explicit inclusion of all multiple zeta values we use only the
  path presentation in §§2–3 of OpenAI,
  [Algebraic independence of odd zeta values](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf).
  The truncations there have Tate length quotients. The two PDF SHA256
  digests read here were respectively
  `8c873b401b704751da9df4a5edc7367231c7da4816bf3593f349388534adb1e2`
  and `e9dd4b40c7996143f8303fb8ae00963e3746b4a8c145d9a01494a437bb737d3f`.
* Classical ingredients are Deligne's purity theorem for smooth projective
  varieties over finite fields, Faltings' semisimplicity and homomorphism
  theorems over number fields, Mordell–Weil, and comparison for relative
  cohomology. We give the Kummer argument to identify the exact use of
  these inputs.

Call a system in (O) **admissible here** if, outside finitely many places
of a number field of definition, its geometric Frobenius eigenvalues
are Weil numbers whose weights do not contain two consecutive integers.
We use the convention that a weight $w$ has absolute value $q^{w/2}$ at
every complex embedding for residue cardinality $q$. The requirement
is per system, never across the list. It persists under finite field of
definition extensions. Let $F$ be the relative algebraic closure in
$\mathbf C$ of the field generated over $k$ by all their comparison entries.
In particular $F$ contains

* every period in every degree of smooth projective varieties over $k$,
  including all absolute abelian periods and quasiperiods,
* all periods of compatibly presented mixed Tate systems over number
  fields, including logarithms of nonzero algebraic numbers and, using the
  path input, all multiple zeta values.

We do not include arbitrary conjectural motivic periods by definition.
An elliptic regulator must be checked against the weight condition for
the **system presenting its value**. The occurrence of an elliptic curve
does not by itself decide this test.


