# Lossless Source Coding with Sublogarithmic Lookahead

Self-contained Lean 4 formalization of the uniform strong converse, complementary graph entropy
rate characterization, pairwise confusability criterion, recurrent-delay identity, and five-cycle
lookahead separation for lossless source coding with limited decoder side-information lookahead.

## Mathematical Overview

An encoder observes an entire i.i.d. finite-alphabet source word $X^n \sim p^{\otimes n}$ of length $n$
and sends one fixed-length message $M = f_n(X^n)$. A decoder must recover each symbol $X_i$
from $M$ and the side-information prefix $Y^{\min(i+d_n, n)}$ generated through a memoryless
channel $K(y \mid x)$. Weissman and El Gamal (IEEE TIT 2006) showed that logarithmic lookahead
$d_n = \Theta(\log n)$ suffices to approach the Slepian-Wolf rate $H(X \mid Y)$, and asked how
fast the permissible delay must grow to save rate.

1. **Theorem 1 (Uniform strong converse, `uniform_strong_converse`):** For every support size
   bound $N$ and rate gap $\Delta > 0$ (in nats), a single constant $c(N, \Delta) > 0$, independent
   of block length $n$, delay $d$, source law (with $\lvert \operatorname{supp} p \rvert \le N$),
   and finite side channel, ensures that any code with rate at most $R_d - \Delta$ achieves
   whole-word success at most $2 \exp(-c n \beta^{d+1} / (d+1))$, where $\beta > 0$ lower-bounds
   positive row overlaps $\sum_y \min(K(x, y), K(x', y))$.
2. **Theorem 2 (Exact sublogarithmic rate and nearly exponential decay,
   `complementary_entropy_le_fixed_lookahead_rate`, `sublogarithmic_nearly_exponential_converse`,
   `diverging_sublogarithmic_rate`):** Complementary graph entropy
   $\overline{H}(G, p) = \inf_{k \ge 1} H_{\chi}(G^{\boxtimes k}, p^{\otimes k}) / k$ lower-bounds
   every fixed-delay rate $R_d$. For every sublogarithmic schedule $d_n = o(\log n)$, rates
   strictly below $\overline{H}(G, p)$ force whole-word success at most $\exp(-n^{1-\varepsilon})$
   eventually for every $\varepsilon > 0$. Whenever $d_n \to \infty$ with $d_n = o(\log n)$, the
   exact infimum reliable rate equals $\overline{H}(G, p)$.
3. **Corollary 3 (Pairwise confusability criterion, `pairwise_sublogarithmic_criterion`):** Under
   any sublogarithmic schedule, a strict rate saving below source entropy $H(X)$ is possible if
   and only if the supported confusability graph $G$ is incomplete. When every pair of supported
   letters shares a possible side symbol (for example, the triangle channel), whole-word success
   tends to $0$ at every rate strictly below $H(X)$, answering Weissman and El Gamal under a
   strictly weaker pairwise-overlap hypothesis.
4. **Corollary 8 (Recurring waits, `recurrent_lookahead_rate`) and Proposition 9 (Two waits on
   the five-cycle, `pentagon_lookahead_separation`):** Any schedule eventually at least $d_0$ that
   returns to $d_0$ infinitely often has reliable rate $R_{d_0}$. On the uniform five-cycle edge
   channel, whose two classical graph entropies $\log_2(5/2)$ and $\frac{1}{2}\log_2 5$ follow
   Shannon (1956), Lovász (1979), and Koulgi et al. (2003, Example 1), lookahead $0$ and
   lookahead $1$ are strictly separated: $R_0 \ge \log_2(5/2) > \frac{1}{2}\log_2 5 \ge R_1$.

## Key Literature Context

- T. Weissman and A. El Gamal, *Source coding with limited-look-ahead side information at the
  decoder*, IEEE Trans. Inf. Theory 52(12):5218-5239, 2006.
- L. Zhou and A. Hero, *Exponential strong converse for successive refinement with causal decoder
  side information*, Entropy 21(4), article 410, 2019 (closest earlier causal strong converse).
- D. Slepian and J. K. Wolf, *Noiseless coding of correlated information sources*,
  IEEE Trans. Inf. Theory 19(4):471-480, 1973.
- C. E. Shannon, *The zero error capacity of a noisy channel*, IRE Trans. Inf. Theory
  2(3):8-19, 1956.
- L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inf. Theory 25(1):1-7, 1979.
- H. S. Witsenhausen, *The zero-error side information problem and chromatic numbers*,
  IEEE Trans. Inf. Theory 22(5):592-593, 1976.
- K. Marton, *On the Shannon capacity of probabilistic graphs*, J. Combin. Theory Ser. B
  57(2):183-195, 1993.
- N. Alon and A. Orlitsky, *Source coding and graph entropies*, IEEE Trans. Inf. Theory
  42(5):1329-1339, 1996.
- P. Koulgi, E. Tuncel, S. L. Regunathan, and K. Rose, *On zero-error source coding with decoder
  side information*, IEEE Trans. Inf. Theory 49(1):99-111, 2003.

## Verification

This repository is self-contained on Lean `v4.37.1` and Mathlib with no external third-party Lean
dependencies:

- [Challenge.lean](Challenge.lean) imports **only Mathlib** and states all seven principal
  theorems in elementary finite probability.
- [Solution.lean](Solution.lean) proves every statement in [comparator.json](comparator.json)
  using only the standard axioms `propext`, `Quot.sound`, and `Classical.choice`.
- The finite hash-counting argument in `SublogLookahead/InformationTheory/SourceCoding/RandomBinning.lean`
  follows the Apache-2.0 proof of `binning_collision_prob` in
  [fujiharuka/information-theory](https://github.com/fujiharuka/information-theory/blob/46d276387a1312859d3d5e25ce609305c9e21b9f/InformationTheory/Shannon/SlepianWolf/Binning.lean)
  (Haruka Fuji).

```sh
lake exe cache get
lake build
```

## Authorship and Licence

Ryan Saklad directed the work of Claude Opus 5.6, GPT 6.3 Astra, and Gemini 4 Neon, which produced
most of the arguments, Lean 4 proofs, and exposition.

Copyright 2026 Ryan Saklad. Apache License 2.0 (see `LICENSE`).
