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
- **M. Jiang**, *"Trees, paths, stars, caterpillars and spiders"* (`https://doi.org/10.1007/s00453-016-0237-5`) — Related background logged in prior-work search (Algorithmica 80 (2018); paywalled full text unread, bibliographic metadata and snippet consulted); star-arboricity NP-completeness on bounded-degree high-girth graphs, not overlap labelings.
- **M. Kasprzak**, *"Classification of de Bruijn-based labeled digraphs"* (`https://doi.org/10.1016/j.dam.2016.10.014`) — Related background logged in prior-work search (Discrete Appl. Math. (2018); paywalled full text unread, zbMATH keywords and bibliographic metadata consulted); classification of de Bruijn-based labeled digraph classes citing Chikhi et al. (2016).
- **D. Gonçalves and P. Ochem**, *"On star and caterpillar arboricity"* (`https://doi.org/10.1016/j.disc.2008.01.041`) — Related methodological background logged in prior-work search (Discrete Math. 309 (2009), 3694-3702; paywalled full text unread, CORE/HAL abstract consulted); NP-completeness of star-arboricity partitions in high-girth bounded-degree graphs, not overlap labelings.
- **R. Pendavingh, P. Schuurman, and G. J. Woeginger**, *"Recognizing DNA graphs is difficult"* (`https://doi.org/10.1016/s0166-218x(02)00287-1`) — Related background logged in prior-work search (Discrete Appl. Math. 127 (2003), 85-94; paywalled full text unread, CORE abstract consulted); NP-hardness of DNA graphs over a fixed 4-letter alphabet (de Bruijn digraphs), distinct from unrestricted-alphabet overlap readability.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.
