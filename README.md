# When does additive noise represent entmax?

**Jiacheng Fan** · Independent Researcher  
[中文说明](README.zh-CN.md) · [Definitions](Entmax/Ties.lean) · [Main theorems](Entmax/Classification.lean) · [Axiom report](audit.txt)

For any positive integer $n$ and real $r \ge 1$, a single joint law of additive noise represents normalized entmax for every score vector **if and only if**

$$
n \le \lfloor r \rfloor + 2.
$$

The noise can have dependent coordinates and a singular distribution. For example, when $r=3$, five choices admit such a law and six do not.

## What the Lean statement says

For scores $u \in \mathbb{R}^n$, choose the threshold $\tau$ so that

$$
p_i = \max(u_i-\tau,0)^r, \qquad \sum_i p_i = 1.
$$

For standard entmax with $\alpha=1+1/r$, the normalized scores are the logits divided by $r$.

[ExactNoise](Entmax/Ties.lean) quantifies over one probability measure on $\mathbb{R}^n$ **before** quantifying over the scores. For every fixed input and every option $i$, the probability that $u_i+\varepsilon_i$ is the unique maximum and the probability that it is a possibly tied maximum both equal $p_i$. Ties for first place therefore have probability zero at every fixed input.

[Entmax.entmax_iff](Entmax/Classification.lean) proves the classification for this statement. [Entmax.entmax_ties_iff](Entmax/Classification.lean) proves the same classification if $p_i$ is only required to lie between the two probabilities. Any tie-breaking rule must respect those bounds.

## Context and proof

Sehej Jain, Agastya Seth and Yash Tomar, [*When can entmax be sampled by additive score noise?*, Theorem 2.1](https://arxiv.org/html/2612.17151v1#S2), established the obstruction above the dimension bound, including a quantitative approximation result. They proved existence for at most three options and for four options at $r=2$. This development proves sufficiency throughout the stated range and gives a separate proof of necessity for exact representation.

1. [Coefficient positivity](Entmax/Small.lean) and [mixed derivatives](Entmax/Mixed.lean) lead to [nonnegative box increments](Entmax/Rectangle.lean), including at changes of active set.
2. [Finite grids and compactness](Entmax/Grid.lean) give [a law for an anchored option](Entmax/CDF.lean). [A potential argument](Entmax/Simultaneous.lean) shows that the very same law works for every option.
3. For $n=k+2$, the [packing argument](Entmax/Necessary.lean) produces $m^k$ events with pairwise null intersections. Each has probability at least $[1/((k+1)m(k+2)r)]^r$. Their total probability is at most one for every positive integer $m$, forcing $k \le r$.

The formalization concerns exact existence. It makes no claim about a computable sampler, an approximation bound, or priority over other work.

## Reproduce the checks

Use Lean 4.33.1 with the pinned Mathlib revision in [lake-manifest.json](lake-manifest.json). With Git and elan installed, run the following in the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v Entmax
```

[Audit.lean](Audit.lean) prints the definitions, theorem types and axiom dependencies. Both final theorems use only `propext`, `Classical.choice` and `Quot.sound`. The recorded local run used direct Lean compilation with cached dependencies and [kernel replay](replay.txt) of all 32 project modules using the same Lean toolchain.

## Attribution and status

This is a research release for independent review. AI assistance was used extensively in the mathematical derivations, Lean proof development, testing and documentation. The statement and its correspondence with the mathematical problem remain open to independent scrutiny. This release has not been peer reviewed.

The Lean sources and build files are released under [Apache-2.0](LICENSE). The explanatory text is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
