# Block multiplicities on mixed quadratic graphs

[Paper](mixed-quadratics.pdf) · [LaTeX source](mixed-quadratics.tex) · [Erdős problem 734](https://www.erdosproblems.com/734) · [Earlier note on sloped families](../sloped-families.pdf)

**Partial result, 24 December 2026.** The problem for general pairwise balanced designs remains open in this work.

## Result

Let $P\subseteq\mathbb F_q^2$ have at least $\rho_0 q^2$ points for a fixed $\rho_0>0$. Rows are indexed by the first coordinate $x$. Pack cross-row pairs by blocks on quadratic graphs $Y=ax^2+bx+c$. Each pair occurs at most once. A block can be any piece of a graph and many blocks can be assigned to the same graph. The allowed coefficient pairs lie on at most $L$ sets of the forms $b=f_i(a)$ with $\deg f_i\le D$ and $a=A_j$. Here $L,D$ are fixed. The field, coefficients, fragments and point subset may all vary. No symmetry is required.

Write $M$ for the largest number of blocks having one size. Let $\epsilon q^4$ count the missing ordered cross-row pairs, with $\epsilon\le\rho_0^2/4$. For sufficiently large $q$ we prove the following bounds uniformly over all finite fields. In the last column $n$ denotes the number of points.

| Allowed families | Lower bound on $M$ up to a constant | Exact coverage |
| --- | --- | --- |
| The full mixture above | $q/(q^{-1/120}+\epsilon^{1/40})$ | $n^{121/240}$ |
| Fixed $a$ and any nonlinear $b=f_i(a)$, without affine $f_i$ | $q/(q^{-1/2}+\sqrt\epsilon)$ | $n^{3/4}$ |

The second exponent is sharp for the class allowing fixed $a$, by random restriction. A consequence of either bound is a positive fraction of missing pairs if $M=O(q)$. A complete design may cover pairs within each row separately.

## Structure of the proof

* Section 2 cuts off blocks below $2\sqrt q$, trims repeated incidences within each indexed graph and bounds the weighted loss.
* Section 3 controls an individual nonlinear coefficient family even if the remaining pairs use arbitrary quadratic graphs. In characteristic two a pair of trace terms treats shifted cubic relations. Two examples show why the simpler comparisons fail.
* Section 4 combines the earlier transport between affine families with a different estimate for a fixed quadratic coefficient. A second-moment argument locates most large affine fragments near sizes $\rho q/r$ for integers $r$.
* Sections 5 and 6 give a comparison by finite additive patterns in bounded characteristic.
* Section 7 uses the tangent marks of [Cinna Davis](https://itsdavis.com/solved-conjectures/results/erdos-block-size-multiplicity/polynomial-layers/) for large characteristic. Conditional expectation on the occupied rows, a Vandermonde estimate and a uniform bound on the contribution of the other families restore the quantitative scale. See also [Davis on dense subsets](https://itsdavis.com/solved-conjectures/results/erdos-block-size-multiplicity/quadratic-subsets/).
* Section 8 proves sharpness in the stated class. Appendices A and B give the mixing lemma from the earlier note.

## Reproduction

Run in this directory with Python 3.10+ and NumPy.

~~~sh
python -B rows.py
python -B shifted.py
python -B cubic.py
~~~

* [rows.py](rows.py) tests the missing-row operator and exact identities for partner counts, trimming and subgroup translations in 14 small fields of orders 3 through 32. The synthetic packings include overlapping pieces and do not impose the asymptotic cutoff. A trace subgroup in the binary extensions witnesses failure of a strict spectral gap in bounded characteristic. Only the complex operator comparisons use floating point, with tolerance $10^{-10}$. Counts are integral.
* [shifted.py](shifted.py) enumerates the Walsh modes in the cubic comparison over binary fields. It tests every shift for $q=4,8,\ldots,128$ and shifts with polynomial-basis encodings $0,1,2,q-1$ for $q=256,512$. The output gives the minimum after subtracting the required main term, before and after the second correction. A negative residual is allowed on the square-root scale. The script checks the component bounds separately, the two examples in Section 3 and the transform estimate on the plane.
* [cubic.py](cubic.py) implements the binary field and Walsh transforms. As a standalone script it verifies the unshifted odd-extension case using a simpler witness with one correction term. The earlier [finite mixing checks](../check.py) continue to apply to the appendix.

[Pattern.lean](Pattern.lean) checks only identity (26) and the deterministic comparison between two columns that satisfy the size tolerance. In a Lean 4.37.1 Mathlib checkout at [58f6e1ab](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) with its cache available, pass the absolute path of this file to Lean.

~~~sh
lake env lean /path/to/Pattern.lean
~~~

Both theorems use only the standard axioms printed by Lean. The finite checks and the partial formalization do not certify the full proof. The paper can be built with Tectonic using the supplied TeX file.

## Disclosure

The mathematical argument, text and programs were generated by OpenAI Codex (GPT-6) at the request of Lidia López Sanz. Separate AI reviewers examined the manuscript and tried to disprove it. This is an internally reviewed research note. It carries no claim of human refereeing, certification of originality or resolution of the unrestricted problem.
