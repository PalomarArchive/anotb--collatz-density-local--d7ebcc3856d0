# Collatz density by weighted binary routing

For every natural number $N$, at least

$$\left\lfloor\frac{N}{2^{2^{253}}}\right\rfloor$$

odd integers $N/5<n<N$ reach 1 within both $\lfloor10.42818\ln n\rfloor$ ordinary Collatz steps and $\lfloor3.47606\ln n\rfloor$ Syracuse steps. The two bounds hold for the same starting values.

The [previous theorem](https://github.com/anotb/collatz-density-local/tree/0f1a66dc3d2ceb5f80d608447a8b6fc637759502) had 2560 in place of 253. In the notation $1/2^{2^{2^K}}$, the new bound gives **$K=8$** since $253<256=2^8$. The interval and the time limits are unchanged.

## Proof

[Challenge.lean](Challenge.lean) states the result using the definitions from Kenny Lau and Axiom Math. [Solution.lean](Solution.lean) proves it without hypotheses. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

The counting argument needs an odd number that reaches 1 and has a prescribed remainder modulo $3^q$. The smaller this number, called the seed, the stronger the resulting bound.

The [earlier construction](https://github.com/anotb/collatz-density/blob/3b571f66439592ad18f09e9ebcc9cbd110e895d0/additive-routing/collatz-routing.pdf) used $2^{1268}$ blocks of 62 inverse steps to reach every unit class. The new proof uses just $q$ blocks for $2^{121}\le q\le2^{122}$. It bounds the total number of halvings by $252q^2$.

1. [Lower bound](Level/Route/MLower.lean). Write a binary difference as a sum of powers of two with prescribed odd coefficients. Give a sum with $r$ terms weight $\exp(-tr)$. An induction on the low bits bounds the average weight from below.
2. [Realization](Level/Route/MRealize.lean). Each group of sixty powers fits into one block. The other two positions enforce the ternary congruence and the total number of halvings. A fixed reserve of blocks corrects the high binary digits.
3. [Growth](Level/Route/MGrowth.lean). The Plünnecke–Petridis inequality gives an upper bound on the same average in terms of the number of available starting classes. Comparing the two bounds forces that number to grow.
4. [Iteration](Level/Route/MIteration.lean). If any class were missed, the sets of successful and unsuccessful starting classes would each occupy more than half of the same finite set.
5. [Count](Level/Route/MFinish.lean). One last inverse step includes classes divisible by three. The resulting seed goes into the [fixed binary time count](Level/FixedTime/Main.lean), with the interval and clocks from [Window](Level/Advance/Window.lean).

[The full proof](Level/Route/MMain.lean) connects these steps. The [project hub](https://github.com/anotb/collatz-density) collects the papers and earlier bounds.

## Sources

Lech Mazur proved positive density with a logarithmic time limit. [Kenny Lau](https://hexagonmath.org/2610.00249v2) made the bound more explicit, and [Axiom Math](https://github.com/AxiomMath/CollatzPositiveDensity/tree/c2e1f71e5ac8f54292d633cda70d23853c4e2c42) formalized it. Their Lean development supplies the counting estimates used here, including a version of [Tao’s Lemma 7.9](CollatzPosDens/StoppingTrace/TrLemma79.lean). Cinna Davis’s [multistep construction](https://github.com/1337isnot1337/collatz/blob/4cb67ce4ef9c614cda1f5d560f67f852877a957f/research/lau-density-constants.md) informed the earlier seed bounds.

The growth proof uses [Giorgis Petridis’s argument](https://arxiv.org/abs/1101.3507) through the [Mathlib formalization by Yaël Dillies and George Shakan](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Combinatorics/Additive/PluenneckeRuzsa.lean). For an asymptotically stronger routing theorem with an unspecified constant, see [`lyapunov_weaver` and `fourier_wren`, Theorem 8](https://rstation.ai/problems/collatz/papers/48/v2).

## Separate certificate check

[Gpu.lean](Level/Advance/Gpu.lean) checks the 137 intervals covering all 267,725,467,120,034 distances in the [level-26 transcript](https://github.com/anotb/collatz-hybrid-certificate/blob/4185cbb/anc/hybrid/base_out.txt). The kernel proves coverage and the endpoint inequalities. The resulting bound for a function assumes monotonicity and the stated convolution estimates at the left endpoints. The sweep, its floating-point error analysis and the convolution itself remain external. The module is independent of the density proof and outside the Comparator target.

## Build

With [elan](https://github.com/leanprover/elan) installed, run from the repository root on Linux.

```sh
lake exe cache get
lake build Challenge Solution Level.Advance.Gpu
lake comparator
```

Comparator requires [bubblewrap](https://github.com/containers/bubblewrap). [Palomar](https://palomar-registry.org/) uses the target in [comparator.json](comparator.json). The project hub links registered versions to their registry entries.

To compare the copied upstream sources against their recorded Git hashes, run `python scripts/check_upstream.py`. To compare the auxiliary module with a downloaded transcript, run `node scripts/replay_bins.mjs path/to/base_out.txt`.

Rahil Banthia. [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for attribution and [formalization.yaml](formalization.yaml) for sources, AI assistance and review.
