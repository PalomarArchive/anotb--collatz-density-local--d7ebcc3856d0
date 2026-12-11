# A local positive-density theorem for Collatz convergence

For every natural number $N$, at least

$$\left\lfloor\frac{N}{2^{2^e}}\right\rfloor,\qquad e=139\cdot10^{24},$$

odd integers $N/5<n<N$ reach 1 within both $\lfloor10.42818\ln n\rfloor$ ordinary Collatz steps and $\lfloor3.47606\ln n\rfloor$ accelerated steps. The two bounds hold for the same starting integers. The denominator in the density is $N$.

This strengthens the [earlier Lean result](https://github.com/anotb/collatz-density-87/tree/b4f13fb5773eef57d9d4f98de1f6d2850a8ec2ce). That theorem counted starts below $N$, with $e=2^{87}$ and time constants 10.46 and 3.4881. Since $2^{86}<139\cdot10^{24}<2^{87}$, the improvement is within the same integer tower level. The [project hub](https://github.com/anotb/collatz-density) collects the papers and the other bounds.

## Proof

[Challenge.lean](Challenge.lean) states the theorem using Kenny Lau and Axiom Math's definitions. [Solution.lean](Solution.lean) proves it without hypotheses. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

- [Window.lean](Level/Advance/Window.lean) keeps the lower endpoint in the count of inverse sources. Bounding the seed overhead $3r+2$ by at most $10^{-8}$ of the available binary length gives the shorter time bounds.
- [Density.lean](Level/Advance/Density.lean) sets the first block length to $19\cdot2^{118}$ and supplies fifty terms before the tail estimate. The Lean kernel checks the integer witnesses with [the budget verifier](Level/FixedTime/Cert.lean). The new conductor, seed depth and window length fit the [finite-window theorem](Level/KorobovProof/Target.lean).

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
