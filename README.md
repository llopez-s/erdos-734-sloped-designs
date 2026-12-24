# Block-size multiplicities in sloped quadratic families

**Line covers.** [Flag mixing and block sizes in a projective plane](projective/README.md) studies blocks assembled from arbitrary pieces of several lines, including a concentration theorem for arbitrary fields. [PDF](projective/projective.pdf)

**Companion paper.** [Block multiplicities on mixed quadratic graphs](mixed/README.md) treats polynomial and fixed-quadratic-coefficient families together in all characteristics. [PDF](mixed/mixed-quadratics.pdf)

**A partial result on [Erdős problem 734](https://www.erdosproblems.com/734), 24 December 2026.** The existence of the requested designs without additional assumptions remains open in this work.

[Read the paper (PDF)](sloped-families.pdf) · [LaTeX source](sloped-families.tex) · [Lean lemmas](Fibres.lean) · [Finite checks](check.py) · [Examples](examples.py)

A proper pairwise balanced design on $n$ points covers each unordered pair exactly once by blocks of sizes between $2$ and $n-1$. Can one do this for every sufficiently large $n$ with at most $C\sqrt n$ blocks of any one size, for a single constant $C$?

## What the proof excludes

Take $n\ge\rho q^2$ points in the plane over a finite field of order $q$, with $\rho>0$ fixed. Use the first coordinate as the row. Each block that meets different rows must lie on a graph

$$
Y=ax^2+(\alpha_i a+\beta_i)x+c,\qquad a,c\in\mathbb F_q,\quad 1\le i\le L.
$$

There are $L$ distinct parameter pairs $(\alpha_i,\beta_i)$. Blocks within one row of a design can be handled separately. Write $M$ for the largest number of blocks having the same size.

| Hypotheses on the cross-row blocks | Consequence |
| --- | --- |
| Exact coverage, bounded $L$, arbitrary graph fragments | $M=\Omega_{\rho,L}(n^{25/48})$ |
| Also at most one block assigned to each index $(i,a,c)$ | One layer recovers all but $O_{\rho,L}(q)$ of its full intersections with the point set, and $M=\Omega_{\rho,L}(n^{3/4})$ |
| Exact coverage and $M=O(q)$, allowing $L$ to grow | $L=\Omega(q^{1/48})$ |

Theorem 1 also treats packings that miss $\epsilon q^4$ ordered cross-row pairs, for $\epsilon\le\rho^2/4$. It gives

$$
 M\gg_\rho \frac q{L^2 q^{-1/24}+L\epsilon}.
$$

In particular, Corollary 2 rules out Conjectures 2.2 and 3.1 of [Malek Zribi's conditional proposal](https://drive.google.com/file/d/1dp5tbTjJR3t1jdvDUO90U3gxZp2nxySe/view) linked in the [discussion](https://www.erdosproblems.com/forum/discuss/734). This application allows repeated parameter pairs. The stronger recovery statement in Corollary 6 requires distinct pairs. The trace example explains why.

The key estimate controls how the slope parameter in one family varies along graphs of another family. It comes from weighted averaging of fractional linear transformations. Section 6 then adapts [Davis's transversal stability argument](https://itsdavis.com/solved-conjectures/results/erdos-block-size-multiplicity/template-rigidity/) and [dense-set extension](https://itsdavis.com/solved-conjectures/results/erdos-block-size-multiplicity/quadratic-subsets/). Section 7 explains sharpness **with one block per index** and gives an elementary proof of the classical [Erdős–Purdy upper bound](https://users.renyi.hu/~p_erdos/1978-42.pdf#page=4) for all sufficiently large orders. No claim is made that every abstract design has this representation.

## Reproduction

The written proof is independent of the experiments. From this directory use Python 3.10 or later, with just the standard library. The recorded runs used Python 3.12.4.

```sh
python -B verify.py
```

This checks the file manifest, runs both scripts and compares the output to [the recorded transcript](checks.txt). To run each script directly use `python -B check.py` and `python -B examples.py`.

* [check.py](check.py) enumerates 192,048 triples and 1,457,852 finite parameter transports for field orders 2, 3, 4, 5, 7, 8, 9, 11, 13 and 16. It checks the matrix identities, pole conventions, exceptional counts and the bound of two on each regular fibre. In order 2 all the enumerated triples are exceptional.
* [examples.py](examples.py) checks pair uniqueness, missing pairs, shared polynomials, repeated parameters, fragments, collisions of the coordinate map and the example with exactly $q$ exceptional graphs. It verifies the covariance identity over all 65,536 subsets of the plane of order 4 at selection probability $1/2$. It also checks edits to exact size and full pair coverage in 154 small cases over fields of orders 7, 8, 13 and 16. Random choices use a local fixed seed.

### Formal scope

[How the two Lean statements are proved](Fibres.lean) can be checked with Lean 4.37.1 and [Mathlib v4.37.1](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). In a checkout of that Mathlib revision with its cache available, run

```sh
lake env lean /absolute/path/to/Fibres.lean
```

The file prints the axioms used by `Sloped.constantFibres` and `Sloped.reciprocalFibres`. These statements bound the cardinality of finite subsets of the two regular fibres over arbitrary fields. Exceptional triples, normalization, averaging, stability and the design theorems remain written proofs.

### Typesetting

To rebuild in a separate directory with [Tectonic](https://tectonic-typesetting.github.io/), run

```sh
mkdir build
tectonic --untrusted --outdir build sloped-families.tex
```

The archived PDF was built with Tectonic 0.17.0. PDF metadata can change between builds. [SHA256SUMS](SHA256SUMS) refers to the distributed files.

## Provenance and review

OpenAI Codex (GPT-6) developed and wrote the argument and code under the direction of Lidia López Sanz. Three other AI sessions carried out adversarial readings, including review of the final source. They found no unresolved objection within the stated scope. This is an internal check. There is no claim of human verification, peer review, priority or acceptance.

The reviewed TeX source has SHA-256 `88a440e4cfdf6708653c90a53ef934b30c552a8dfbfcce6e74bb6eccf2555d1f`.
