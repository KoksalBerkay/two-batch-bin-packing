# The optimal asymptotic ratio for two-batch bin packing

**Köksal Berkay Denktaş** · [ORCID 0009-0008-9261-1007](https://orcid.org/0009-0008-9261-1007)

[Read the paper](Denktas%20-%20The%20optimal%20asymptotic%20ratio%20for%20two-batch%20bin%20packing.pdf) · [LaTeX source](paper.tex) · [Final Lean theorem](TwoBatch/Optimal.lean) · [Build and axiom report](verification.txt) · [Zenodo preprint](https://doi.org/10.5281/zenodo.25319818)

## What is proved

Items arrive in two batches. You see the entire first batch and choose its packing before seeing the second one. The second batch can use the spaces left in those bins or open new bins. No first item may move.

For example, six items of size 0.3 fit in two bins. If six items of size 0.7 arrive later, the two tightly packed bins leave no useful holes. The offline solution would have left six gaps of exactly 0.7. How well can a strategy protect itself against **every** second batch, including no second items at all?

The manuscript gives a solution to Conjecture 1 in [Gutin, Jensen and Yeo, *Batched bin packing* (2004 preprint, 2005 journal)](https://optimization-online.org/wp-content/uploads/2004/02/826.pdf). The optimal asymptotic ratio is

```
r = 1 + b = 1.38713565619514…
b [2 + log((1+b)/(2b))] = 1,   1/3 < b < 1/2.
```

This means that a single fixed strategy, for every positive tolerance, uses at most `(r + tolerance) × OPT` bins once the optimum is sufficiently large, and no strategy has a smaller asymptotic ratio. It is not a per-instance guarantee, a fast implementation, or a result for an unrestricted number of arrivals.

## Where to start

1. Read the example and Theorem 1 in [the paper](Denktas%20-%20The%20optimal%20asymptotic%20ratio%20for%20two-batch%20bin%20packing.pdf).
2. For the main idea, see the finite rank argument and the near-full-weight splitting lemma in Section 3.
3. For the exact theorem, inspect [Optimal.lean](TwoBatch/Optimal.lean). [Audit.lean](Audit.lean) prints the definitions needed to read its statement, not just its name.

The formalization includes the arbitrary-size reduction and the matching lower bound. It does not import an unproved bin-packing theorem. The argument for implementing the finite program with rational approximations is given in the paper, separately from the Lean existence proof.

## Reproduce the proof

Install [elan](https://github.com/leanprover/elan) and Git. From the extracted repository root:

```sh
lake exe cache get
bash check.sh
```

The first setup needs a network connection to download Lean and the public Mathlib dependencies. The pinned versions are:

* Lean **4.36.0**, specified by `lean-toolchain`.
* Mathlib **fc4f59e577feb1a4956671bc04ac18aaaf8cd842**, locked in `lake-manifest.json` along with the transitive dependencies.

The audit line for the main theorem should read:

```
'TwoBatch.optimal_two_batch' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the standard Lean principles of propositional extensionality, classical choice and quotient soundness. The report records a build and audit on the pinned toolchain. The release contains the source needed to reproduce these checks. To check the integrity of the files in the release before editing them, run `sha256sum -c SHA256SUMS` (or `shasum -a 256 -c SHA256SUMS` on macOS).

## How the proof fits together

| Files under `TwoBatch/` | Role |
|---|---|
| Rank, Split, Dual | Critical constant, ordered witnesses, splitting lemma, dual charges |
| Alternate, Cover, Robust | The theorem of alternatives and feasibility of a single robust plan |
| Residual, Complete | Value of spare space and the fractional second-stage theorem |
| Integral, Catalogue | Rounding into integer counts and an explicit finite catalogue |
| Physical, Transfer, Honour | Actual lists of items, old reservations and overflow bins |
| Tiny, Large, Reduce, Recovery, Upper | Tiny bundles, sorted grouping, recovery, uniform error estimate |
| Diagonal | One irrevocable strategy independent of the requested tolerance |
| Tails, Layers, Optimal | Indivisible large items, the logarithmic obstruction and matching lower bound |

`Packs` partitions a list into groups whose concatenation is a permutation of the original items. `Joint` shares a list of capacities between the batches. `Optimum` requires this joint packing to have minimum bin count. `Strategy` selects reservations as a function of the first list alone. `Extends` checks the second list against only those residual capacities and new bins. `Competitive` has the large-optimum quantifiers in that order. The proof uses real sizes throughout.

## Build the paper

Build with XeLaTeX and a TeX distribution containing AMS-LaTeX and
the Latin Modern OpenType fonts.

```sh
xelatex -halt-on-error paper.tex
xelatex -halt-on-error paper.tex
```

## Status and AI use

This is a research manuscript, not a peer-reviewed publication. GPT-6.3 Astra was used for literature research, developing and checking the proof, producing the Lean formalization, and drafting the manuscript and repository. The mathematical argument and text were substantially AI-generated. The Lean kernel checks the stated theorem; it does not certify publication priority or the historical interpretation of the problem.

