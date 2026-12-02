# Three formalized counterexamples

Lean 4 disproofs of three published conjectures. Each was, to our knowledge, unresolved when found, after a bounded literature search.

| Entry | Source | Counterexample |
|---|---|---|
| `KuToric` | Ku, [arXiv:2606.12880](https://arxiv.org/abs/2606.12880), Conjecture 5.4 | A 14-point set on the 6 by 6 torus |
| `VersionBParity` | Danai, Ellis and Thanatipanonda, [Generalizing OOOOOOB](https://doi.org/10.47443/dml.2026.142), Conjecture 2.2 | Two positions at n = 7. Empty piles are removed |
| `ClawFreePrism` | Gutiérrez and Paul, [arXiv:2606.29199](https://arxiv.org/abs/2606.29199), Conjecture 7 | The triangular prism |

`BlackdromeCounterexamples/Challenge` holds the statements, with deliberate `sorry`s. `BlackdromeCounterexamples/Solution` holds the proofs. Each result has a Comparator configuration in `comparator/` and a `formalization.yaml` under `metadata/`.

The formal statements and proofs were produced by an AI agent system and checked by Lean. See each metadata file for scope, limits and review.

```
lake exe cache get
lake build
```

Apache 2.0. Maintained by Atul Saxena, Blackdrome AI Labs.
