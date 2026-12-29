# NP-completeness of recognizing bipartite graphs of overlap readability at most 3

Lean 4 + Mathlib formalization packaged for the Palomar Registry (**4 of 5 main results** / **18 of 19 recorded claims** proved in pure-kernel Lean 4; headline Theorem 3, the complexity-class and Turing-machine polynomial-runtime wrapper [claim C8], remains outside Lean).

> **Theorem-numbering note:** Docstrings inside `Challenge.lean` retain earlier source numbering (`Theorem 1` = characterization, `Theorem 2` = reduction, `Corollary 2` = gaps, `Lemma 1` = padding). The canonical companion-preprint numbering in `formalization.yaml` (`alignment.theorems`) maps `reduction` to Theorem 1, `readLe_three_iff_certificate` to Proposition 2, `gap_one_sided`/`gap_two_sided` to Propositions 4–5, `padding` to Lemma 6, and `thm1_nec`/`thm1_suf` to Theorems 7–8; the outside-Lean NP-completeness/inapproximability claim `C8` is identified with Theorem 3 in `fidelity.divergences`, not in that list.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/readability-three-bipartite-np-complete
- **Repository:** https://github.com/mathdiscoveries/readability-three-bipartite-np-complete
- **License:** Apache-2.0

## Build and Check

```bash
lake build
lake env lean ReadabilityThreeBipartiteNpComplete/Verify.lean
```

`ReadabilityThreeBipartiteNpComplete/Verify.lean` runs 940 `#print axioms` queries on explicitly listed declarations (excluding public definitions such as `Overlaps`, `IsGoodPartition`, and `readability`, which are tracked separately in the definition-surface audit). The list excludes lemmas with names matching `*.eq_1`. It includes some compiler-generated results such as `RTree.lift.injEq` and `RTree.leaf.sizeOf_spec`, and some `*.eq_def` unfolding equations such as `RTree.edges.eq_def`.

## Prior Work and Antecedents

- **Rayan Chikhi, Paul Medvedev, Martin Milanič, and Sofya Raskhodnikova**, *"On the readability of overlap digraphs"* (`https://arxiv.org/abs/1504.04616`) — C5 (`padding`) adapts the uniform-length padding remark in Section 3.1 (arXiv v1, p. 5) to length 3. C6 (`thm1_nec`) adapts the P₄-rule of Lemma 3.1 by deriving the four partition conditions directly from overlaps in finite twin-free C₄-free bipartite graphs of readability at most 3. Section 2 (pp. 2–3) defines bipartite overlap labeling and readability, allowing whole-string overlaps and repeated labels.
- **Rayan Chikhi, Vladan Jovičić, Stefan Kratsch, Paul Medvedev, Martin Milanič, Sofya Raskhodnikova, and Nithin Varma**, *"Bipartite graphs of small readability"* (`https://arxiv.org/abs/1805.04765`) — The proofs of C17 (`lower2_D`) and C1 (`reduction`) adapt the string-reversal argument of Lemma 1(c) (arXiv v1, Section 2, p. 5). In these proofs, `CFH.readLe_flip` and `Red.readLe_flip`, respectively, show that swapping the two parts preserves a bound on label length. The paper also gives a polynomial-time recognition algorithm for readability at most 2.
- **Vladan Jovičić**, *"Readability of digraphs and bipartite graphs"* (`https://arxiv.org/abs/1612.07113`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Expository survey and ILP formulation noting that the complexity of computing readability of a digraph or bipartite graph is unknown (abstract) and proving exact readability 3 for m by n grids with m, n ≥ 3.
- **Daniel Gonçalves and Pascal Ochem**, *"On star and caterpillar arboricity"* (`https://doi.org/10.1016/j.disc.2008.01.041`) — Related methodological background logged in prior-work search (Discrete Math. 309 (2009), 3694-3702; paywalled full text unread, CORE/HAL abstract consulted); NP-completeness of star-arboricity partitions in high-girth bounded-degree graphs, not overlap labelings.
- **Minghui Jiang**, *"Trees, paths, stars, caterpillars and spiders"* (`https://doi.org/10.1007/s00453-016-0237-5`) — Related background logged in prior-work search (Algorithmica 80 (2018); paywalled full text unread, bibliographic metadata and snippet consulted); star-arboricity NP-completeness on bounded-degree high-girth graphs, not overlap labelings.
- **Rudi Pendavingh, Petra Schuurman, and Gerhard J. Woeginger**, *"Recognizing DNA graphs is difficult"* (`https://doi.org/10.1016/s0166-218x(02)00287-1`) — Related background logged in prior-work search (Discrete Appl. Math. 127 (2003), 85-94; paywalled full text unread, CORE abstract consulted); NP-hardness of DNA graphs over a fixed 4-letter alphabet (de Bruijn digraphs), distinct from unrestricted-alphabet overlap readability.
- **Tyler B. Hughes**, *"High-girth P4-rule characterization and forcing-tree reductions from k = 3 to larger fixed-k bipartite and digraph readability"* (`https://mathdiscoveries.org/results/readability-fixed-k-bipartite-reduction`) — Background. Later work, not used here and not formalized in this package. From the NP-completeness of r(G) <= 3 it derives NP-completeness of r(G) <= K for every fixed K >= 4 and of r(D) <= k for overlap digraphs for every fixed k >= 4. Unrefereed preprint.
- **Marta Kasprzak**, *"Classification of de Bruijn-based labeled digraphs"* (`https://doi.org/10.1016/j.dam.2016.10.014`) — Related background logged in prior-work search (Discrete Appl. Math. (2018); paywalled full text unread, zbMATH keywords and bibliographic metadata consulted); classification of de Bruijn-based labeled digraph classes citing Chikhi et al. (2016).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Local Lean 4 kernel checks (`lake build`, `ReadabilityThreeBipartiteNpComplete/Verify.lean`, and local specification comparisons recorded in `ReadabilityThreeBipartiteNpComplete/receipt.json`) have been run; independent Palomar Comparator verification and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
