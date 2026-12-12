# An explicit lower bound for Collatz convergence

For every positive integer $N$, at least

$$\left\lfloor\frac{N}{2^{2^{64}}}\right\rfloor$$

odd integers $n$ in the open interval $(N/5,N)$ reach 1 within both $\lfloor10.42818\ln n\rfloor$ ordinary Collatz steps and $\lfloor3.47606\ln n\rfloor$ Syracuse steps.

The [previous proof](https://github.com/anotb/collatz-density-local/tree/c0aeca6505e1321f2a0dcb755c075cf90b7c8e88) had 128 in the inner exponent. In the notation $1/2^{2^{2^K}}$, this gives **$K=6$**. The lower bound first becomes nonzero at $N=2^{2^{64}}$.

[Challenge.lean](Challenge.lean) states the theorem. [Solution.lean](Solution.lean) proves it in Lean 4. The statement uses the ordinary and accelerated maps from Axiom Math’s [formalization](https://github.com/AxiomMath/CollatzPositiveDensity/tree/c2e1f71e5ac8f54292d633cda70d23853c4e2c42) of Kenny Lau’s theorem. The [project hub](https://github.com/anotb/collatz-density) collects the papers and earlier bounds.

## Where the gain comes from

The proof starts with one odd integer that reaches 1. To count its predecessors we need to control its residue modulo a power of 3. The ternary precision required by the count fell from 162,129,588,195,950,592 in the previous proof to **504,135,000**. This matters because our upper bound for the number of bits in the integer grows quadratically with that precision.

A cancellation in a binary expansion makes the lower precision possible. Write the centered numerator of a Fourier frequency as $2^u a$, with $a$ odd. The bit in position $u+1$ contributes a minus sign if it is 1. Group words by their number of ones before taking absolute values. The two possible endings then subtract, and the sum of the resulting absolute differences is a single central binomial coefficient times two.

| Step | Estimate or construction | Lean |
|---|---|---|
| Fourier decay | At ternary depth $s$, each primitive coefficient has absolute value at most $(2048/s)^{5/2}$. | [Decay](Level/Six/Decay.lean) |
| Comparison | Bound the part of the change in density that exceeds a multiple of the lower-level density. | [Excess](Level/Six/Excess.lean), [Band](Level/Six/Band.lean) |
| Counting | Start with 900,000,000 bits. After 216 stages the mean error is small enough for the final count. | [Advance](Level/Six/Advance.lean), [LateBridge](Level/Six/LateBridge.lean) |
| Inverse path | Blocks of nine odd steps reach a set of admissible residues. | [Selector](Level/Six/Selector.lean), [Seed](Level/Six/Seed.lean) |
| Density | Count the odd starting values satisfying both time limits. | [Main](Level/Six/Main.lean) |

## Earlier work

Lech Mazur proved positive lower density with a logarithmic time bound. [Kenny Lau](https://hexagonmath.org/2610.00249v2) gave an explicit constant. The proof here uses Axiom Math’s reference law, Fourier analysis and counting estimates. The 1,039 files under [CollatzPosDens](CollatzPosDens) are unchanged.

[Tao’s work](https://arxiv.org/abs/1909.03562) introduced the Fourier decay argument for the Syracuse random variable. For a related use of powers of three modulo powers of two, see [fourier_wren, §4](https://rstation.ai/problems/collatz/papers/51/v1). The inverse construction uses [Petridis’s proof](https://arxiv.org/abs/1101.3507) of the Plünnecke inequality through Mathlib. The earlier [signed](Level/Route/Main.lean) and [weighted](Level/Route/MMain.lean) constructions remain available in this repository.

## Checking the proof

From the repository root on Linux, with [elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
lake build Challenge Solution
lake build Level.Six.Audit
lake comparator
```

[Audit.lean](Level/Six/Audit.lean) checks an expanded statement with both maps written out and prints the axioms. Comparator requires [bubblewrap](https://github.com/containers/bubblewrap). Its target is in [comparator.json](comparator.json). The proof uses only `propext`, `Classical.choice` and `Quot.sound`.

[NOTICE](NOTICE) records source attribution. [formalization.yaml](formalization.yaml) describes the formalization, AI assistance and review. [The upstream check](scripts/check_upstream.py) compares the vendored files with their recorded Git blob hashes.

Rahil Banthia · [Apache-2.0](LICENSE)
