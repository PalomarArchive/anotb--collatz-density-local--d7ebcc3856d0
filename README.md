# Collatz density by additive routing

For every natural number $N$, at least

$$\left\lfloor\frac{N}{2^{2^{2560}}}\right\rfloor$$

odd integers $N/5<n<N$ reach 1 within both $\lfloor10.42818\ln n\rfloor$ ordinary Collatz steps and $\lfloor3.47606\ln n\rfloor$ Syracuse steps. Both time bounds apply to the same starts. The count is relative to $N$.

In the notation $1/2^{2^{2^K}}$, the exact exponent is $K=\log_2 2560\approx11.322$. In particular the bound holds at **$K=12$**. The [earlier Lean theorem](https://github.com/anotb/collatz-density-87/tree/b4f13fb5773eef57d9d4f98de1f6d2850a8ec2ce) gave $K=87$ for starts below $N$. The [paper](https://github.com/anotb/collatz-density) describes that proof and a separate GPU-assisted estimate at 72. The proof here uses no GPU data.

## Proof

[Challenge.lean](Challenge.lean) states the result using the definitions from Kenny Lau and Axiom Math. [Solution.lean](Solution.lean) proves it without hypotheses. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

The counting argument needs an odd integer in a prescribed class modulo $3^q$ that reaches 1. The main change is how to find one at a controlled height.

1. Group inverse steps into blocks of 62 with fixed total valuation. After fixing the low ternary digits, all the resulting maps have the same multiplier. The possible translations form a finite set. [Block](Level/Route/Block.lean) and [Step](Level/Route/Step.lean) turn these modular maps into ordinary integer trajectories.
2. The differences of two sums of translations cover the whole residue group. [Balanced](Level/Route/Balanced.lean) chooses a cyclic interval of binary digits to keep the positive and negative lists short. [Encode](Level/Route/Encode.lean) puts the lists into 60 disjoint ranges of exponents. [Cover](Level/Route/Cover.lean) supplies the leading power and corrects the carry.
3. [Growth](Level/Route/Growth.lean) applies the Plünnecke–Ruzsa inequality from Mathlib. [Iteration](Level/Route/Iteration.lean) counts the classes that can reach the prescribed residue and those that cannot. A missing route from 1 would make each set occupy more than half of the same finite space.
4. [Finish](Level/Route/Finish.lean) uses one last inverse step to include classes divisible by three. The resulting seed goes into the [fixed binary time count](Level/FixedTime/Main.lean), with the interval and both time estimates retained in [Window](Level/Advance/Window.lean).

## Separate certificate check

[Gpu.lean](Level/Advance/Gpu.lean) checks the 137 intervals covering all 267,725,467,120,034 distances in the [level-26 transcript](https://github.com/anotb/collatz-hybrid-certificate/blob/4185cbb/anc/hybrid/base_out.txt). The kernel proves coverage and the endpoint inequalities. The resulting bound for a function assumes monotonicity and the stated convolution estimates at the left endpoints. The sweep, its floating-point error analysis and the convolution itself remain external. The module is independent of the density proof and outside the Comparator target.

## Build

With [elan](https://github.com/leanprover/elan) installed, run from the repository root on Linux.

```sh
lake exe cache get
lake build Challenge Solution Level.Advance.Gpu
lake comparator
```

Comparator requires [bubblewrap](https://github.com/containers/bubblewrap). To compare the copied upstream sources against their recorded Git hashes, run `python scripts/check_upstream.py`. To compare the auxiliary module with a downloaded transcript, run `node scripts/replay_bins.mjs path/to/base_out.txt`.

Rahil Banthia. [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for attribution and [formalization.yaml](formalization.yaml) for sources, AI assistance and review.
