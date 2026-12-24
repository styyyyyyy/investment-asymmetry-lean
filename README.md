# Investment-Induced Asymmetry in Dynamic Information Acquisition

Lean 4 proofs of the numbered results in the paper and its Online Appendix.

The proofs start from the signal model: a normal payoff θ and the signal Z_q = θq + B_q with Brownian noise. They cover the filter, the static policy, the post-entry stopping problem, the comparison of the two policies and the appendix extensions. The [claim register](CLAIMS.md) links each result to its Lean statement, lists what is assumed and names the parts of the paper that are outside the formal proofs.

There are 39 modules and 510 theorems. None uses `sorry` or a project axiom.

## Where to start

- [IA/Main.lean](IA/Main.lean) and [IA/Paper.lean](IA/Paper.lean) state the results in the notation of the paper.
- [IA/Filtering.lean](IA/Filtering.lean) defines the signal model and proves Lemma 1.
- [IA/Threshold.lean](IA/Threshold.lean) and [IA/LowerRegion.lean](IA/LowerRegion.lean) prove the two halves of Proposition 4.
- [IA/Optimal.lean](IA/Optimal.lean) proves that the first quantity at which h = g is optimal.

## Method for the stopping results

The value is first computed on finite grids by dynamic programming. Explicit comparison functions give the stopping and continuation regions. Rounding a stopping time up to a grid and letting the mesh shrink carries each bound to continuous time. The argument does not use Itô's formula or the reflection principle.

## Reproduce the checks

Install Git and [elan](https://github.com/leanprover/elan). From the project root run

```bash
bash scripts/check --fetch-cache
```

For later runs use `bash scripts/check`. The script does three things.

1. `lake build` compiles every module and treats warnings as errors.
2. [Audit.lean](Audit.lean) checks that every theorem in the project depends only on `propext`, `Classical.choice` and `Quot.sound`.
3. `leanchecker` replays all modules through the Lean kernel.

A successful run ends with status 0. The [run log](Lean-check.txt) records the last one. [SHA256SUMS](SHA256SUMS) lists the checked files, and `sha256sum -c SHA256SUMS` verifies them. The project pins Lean 4.29.0 and the Mathlib revision in [lakefile.toml](lakefile.toml).
