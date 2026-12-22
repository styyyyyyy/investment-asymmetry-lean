# Investment-Induced Asymmetry in Dynamic Information Acquisition

This supplement contains Lean 4 proofs of selected steps in the paper. We use **v2.2** to identify this supplement. The package version in the original Lake configuration is a separate identifier.

## What Lean checks

The [claim register](CLAIMS.md) connects the paper to 87 theorem declarations in ten Lean modules. It lists the assumptions for each result and the steps that rely on the written proofs. The [theorem index](checks/theorems.csv) gives exact source locations.

- **Proposition 4.** The code derives properties of the lower stopping region under explicit assumptions on regularity, continuation and moments.
- **Theorem 5(ii).** The comparison uses assumptions about entry, derivatives and probability bounds.
- **Continuous time.** The paper supplies the stochastic arguments needed to apply the Lean statements. These include the construction of the continuous-time Snell envelope and the link between the stopping rule and the model. The [supplementary note](supplement/StoppingProofs.pdf) gives an alternative argument for several steps.

The formal checks cover the stated Lean propositions. They do not cover every step in the paper or the numerical simulations.

## Reproduce the checks

Install Git, Python 3 and Lean via [elan](https://github.com/leanprover/elan). Use the project root as your working directory. The first build downloads Mathlib and its dependencies. The project pins Lean 4.29.0 and the Mathlib revision recorded in [lakefile.toml](lakefile.toml).

```bash
python3 checks/project_identity.py
bash scripts/check --fetch-cache
```

For later builds, run `bash scripts/check`. For a browser environment, use the [Colab notebook](colab/JEDC_Lean_Colab_v2_2.ipynb) with a Linux CPU runtime. The notebook embeds the same 16 project inputs. Compiled caches are regenerated locally.

## Recorded verification

The [original run log](Lean-check-v2.2.txt) reports a successful build, an [axiom audit](Audit.lean) of 120 namespace entries, and a successful leanchecker replay. The log lists [IA](IA.lean) and all ten imported modules. The audit allows only `propext`, `Classical.choice` and `Quot.sound`. The count of audited entries differs from the number of explicit theorem declarations.

The identity script compares the project inputs with both Colab files and the fingerprint recorded in the log. An optional script, `bash scripts/replay-modules`, requests a separate replay invocation for each module after a successful build.
