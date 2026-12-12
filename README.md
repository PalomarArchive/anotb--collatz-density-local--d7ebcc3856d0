# An explicit lower bound for Collatz convergence

For every positive integer $N$, at least

$$\left\lfloor\frac{N}{2^{2^{128}}}\right\rfloor$$

odd integers $n$ in the open interval $(N/5,N)$ reach 1 within both $\lfloor10.42818\ln n\rfloor$ ordinary Collatz steps and $\lfloor3.47606\ln n\rfloor$ Syracuse steps.

The [previous proof](https://github.com/anotb/collatz-density-local/tree/5923aba8dfe748ceb39659bfe8f174524b462c99) gave the same statement with 253 in place of 128. In the notation $1/2^{2^{2^K}}$, the new bound is **$K=7$**. The lower bound first becomes nonzero at $N=2^{2^{128}}$.

[Challenge.lean](Challenge.lean) states the theorem. [Solution.lean](Solution.lean) proves it in Lean 4. The statement uses the ordinary and accelerated maps from Axiom Math’s [formalization](https://github.com/AxiomMath/CollatzPositiveDensity/tree/c2e1f71e5ac8f54292d633cda70d23853c4e2c42) of Kenny Lau’s theorem. The [project hub](https://github.com/anotb/collatz-density) collects the papers and earlier bounds.

## Where the gain comes from

The count starts with one odd integer that reaches 1 and has a specified remainder modulo $3^q$. The height of this integer enters the denominator. We reduce the number $q$ of ternary digits that the construction must prescribe.

The main estimate concerns the random offset in an iterate of the Syracuse map. The successive waiting times for a one in a stream of fair bits give the powers of two in the offset. To bound a Fourier coefficient, take the centered numerator of its frequency and count its factors of two. Skip that many bits. When the skip is short, interchanging 01 and 10 gives cancellation. When it is long, the number of ones skipped spreads the next frequency over residue classes modulo a power of two. Parseval’s identity bounds the remaining sum.

| Step | Result | Lean |
|---|---|---|
| Fourier estimate | Every primitive coefficient at level $s$ has absolute value at most $2^{84}/s^3$. | [Cubic](Level/Dyadic/Cubic.lean) |
| Mixing | The mean change in the reference density above level $m$ is at most $2^{68}/m^2$ for $m\ge 2^{54}$. | [Mix](Level/Local/Mix.lean) |
| Counting | The first block has $2^{58}$ bits. The required precision is $q=162129588195950592$. | [Row](Level/Local/Row.lean) |
| Inverse path | Blocks of 20 odd steps give a seed in every class modulo $3^q$. | [Seed](Level/ShortRoute/Seed.lean) |
| Density | The same odd starts satisfy both time bounds. | [Main](Level/Local/Main.lean) |

## Earlier work

Lech Mazur proved positive lower density with a logarithmic time bound. [Kenny Lau](https://hexagonmath.org/2610.00249v2) gave an explicit constant. The proof here uses Axiom Math’s reference law, Fourier analysis and counting estimates. The 1,039 files under [CollatzPosDens](CollatzPosDens) are unchanged.

[Tao’s work](https://arxiv.org/abs/1909.03562) introduced the Fourier decay argument for the Syracuse random variable. For a related use of powers of three modulo powers of two, see [fourier_wren, §4](https://rstation.ai/problems/collatz/papers/51/v1). The inverse construction uses [Petridis’s proof](https://arxiv.org/abs/1101.3507) of the Plünnecke inequality through Mathlib. The earlier [signed](Level/Route/Main.lean) and [weighted](Level/Route/MMain.lean) constructions remain available in this repository.

## Checking the proof

From the repository root on Linux, with [elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
lake build Challenge Solution
lake build Level.Local.Audit
lake comparator
```

[Audit.lean](Level/Local/Audit.lean) checks an expanded statement with both maps written out and prints the axioms. Comparator requires [bubblewrap](https://github.com/containers/bubblewrap). Its target is in [comparator.json](comparator.json). The proof uses only `propext`, `Classical.choice` and `Quot.sound`.

[NOTICE](NOTICE) records source attribution. [formalization.yaml](formalization.yaml) describes the formalization, AI assistance and review. [The upstream check](scripts/check_upstream.py) compares the vendored files with their recorded Git blob hashes.

Rahil Banthia · [Apache-2.0](LICENSE)
