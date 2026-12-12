# An explicit lower bound for Collatz convergence

For every positive integer $N$, at least

$$\left\lfloor\frac{N}{2^{2^{32}}}\right\rfloor$$

odd integers $n$ in $(N/3,N)$ reach 1 within both $\lfloor10.42818\ln n\rfloor$ ordinary Collatz steps and $\lfloor3.47606\ln n\rfloor$ Syracuse steps.

This is the Lean 4 proof of **$K=5$** in [Fourier cancellation and entropy in the Collatz inverse tree](https://github.com/anotb/collatz-density/blob/main/additive-routing/collatz-routing.pdf). The [project page](https://github.com/anotb/collatz-density) lists the earlier bounds.

[Challenge.lean](Challenge.lean) supplies Comparator with the statement of the theorem. [Solution.lean](Solution.lean) proves it as `CollatzLocal.localized_positive_density`.

## Proof

We count starting values whose paths pass through one odd integer $t$ on the way to 1. The count depends on the residue of $t$ modulo $3^{99\,652}$. For an admissible residue, the bound is proportional to $N/t$.

[FirstSelect](Level/Five/FirstSelect.lean) finds such a $t$ by combining a count of admissible residues with an inverse construction. [Main](Level/Five/Main.lean) combines the estimates below.

| Step | Lean source |
|---|---|
| Reach an admissible residue by working backwards from 1 | [Sweep](Level/Five/Sweep.lean) |
| Bound a Fourier sum with a weight depending on the number of halvings | [PrefixCrestFinal](Level/Five/PrefixCrestFinal.lean) |
| Compare the counts as the path length increases | [EntryPrice](Level/Five/EntryPrice.lean), [LatePair](Level/Five/LatePair.lean) |
| Control the number of odd steps and count paths in the required size range | [LateMoment](Level/Five/LateMoment.lean), [VisitPair](Level/Five/VisitPair.lean) |
| Convert path weights into distinct starting values and check both time limits | [ClockLateVisit](Level/Five/ClockLateVisit.lean) |

## Checking the proof

With [elan](https://github.com/leanprover/elan) installed, run these commands in the repository root.

```sh
lake exe cache get
lake build Challenge Solution
lake build Level.Five.Audit
```

[Audit.lean](Level/Five/Audit.lean) restates the conclusion with the two maps written out and prints the axioms. The proof uses `propext`, `Classical.choice` and `Quot.sound`. On Linux with [bubblewrap](https://github.com/containers/bubblewrap), `lake comparator` checks the solution against the challenge using [comparator.json](comparator.json).

## Sources

We use the map definitions and 1,039 files under [CollatzPosDens](CollatzPosDens) from [Axiom Math’s formalization](https://github.com/AxiomMath/CollatzPositiveDensity/tree/c2e1f71e5ac8f54292d633cda70d23853c4e2c42) of [Kenny Lau’s theorem](https://hexagonmath.org/2610.00249v2). [The upstream check](scripts/check_upstream.py) verifies the Git blob hashes of the 1,039 files. The [previous proof](https://github.com/anotb/collatz-density-local/tree/f0f8127b470cc04accb512cb0afad719eb4f3ae0) is in [Level/Six](Level/Six).

[NOTICE](NOTICE) records attribution. [formalization.yaml](formalization.yaml) describes the dependencies, AI contributions and review.

Rahil Banthia · [Apache-2.0](LICENSE)
