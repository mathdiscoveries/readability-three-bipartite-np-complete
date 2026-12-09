# NP-completeness of recognizing bipartite graphs of overlap readability at most 3

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/readability-three-bipartite-np-complete
- **Repository:** https://github.com/mathdiscoveries/readability-three-bipartite-np-complete
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova**, *"On the readability of overlap digraphs"* ([arXiv:1504.04616](https://arxiv.org/abs/1504.04616)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Definition of bipartite overlap labeling and readability (arXiv v1 , pp. 2-3; non-proper overlaps allowed, injectivity not required, uniform-length padding remark in , p. 5); Lemma 3.1.
- **R. Chikhi, V. Jovičić, S. Kratsch, P. Medvedev, M. Milanič, S. Raskhodnikova, N. Varma**, *"Bipartite graphs of small readability"* ([arXiv:1805.04765](https://arxiv.org/abs/1805.04765)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Definition of overlap labeling and readability (arXiv v1 , p. 1, and , p. 5, including Lemma 1 on twin preservation and part reversal); polynomial-time recognition of r(G) <= 2.
- **V. Jovičić**, *"Readability of digraphs and bipartite graphs"* ([arXiv:1612.07113](https://arxiv.org/abs/1612.07113)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Expository survey and ILP formulation noting that the complexity of computing readability of a digraph or bipartite graph is unknown (abstract) and proving exact readability 3 for grids.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.
