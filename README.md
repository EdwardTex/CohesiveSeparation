# Cohesive Subgraph Complexity Theory

**English** · [中文版](README.zh.md)　|　[Core](#core) · [Truss](#truss) · [Clique](#clique) · [Enumeration](#enumeration) · [Papers](#papers) · [Proof notes](docs/README.md) · [Verification](#verify)

How much can the family of maximal cliques change while every vertex keeps its core number and every old edge keeps its truss number? And how hard is it to **detect** a change when the answer is usually no?

The [manuscript](paper/main.pdf) answers the first question for edge insertions. The matrices below track the second question across **seven graph types, three families and three complexity axes**. Each result links to its argument. Most detailed notes are in Chinese. The [theorem map](THEOREMS.md) and [Lean source guide](Lean/README.md) give English entry points.

| Start with a question | Follow the proof |
|---|---|
| Can two inserted edges cause the largest possible change under both freezes? | [Exact bound and converse](#papers) · [Lean proof](Lean/Extremal/SaturationExact.lean) |
| Can a zero-change update still be expensive? | [Online reduction](docs/ONLINE.md) · [Finite word RAM](docs/WORDRAM.md) |
| When do three versus four biclique births matter? | [Support-two algorithm](docs/BISTREAM.md) · [Four-birth reduction](docs/BIPARTITE.md#switch) |
| What if I need only the solutions that disappear? | [Losses vs joint reporting](docs/ENUMERATION.md#loss) · [Mixed batches](docs/NET.md) |

### Reading the matrices

- **Static and parallel** refer to the same decision problem. For peeling, query one object at the indicated fixed threshold. Full decomposition gives these answers. [P barrier](ATLAS.md#models) means a uniform NC algorithm would imply P = NC. See [general work and depth bounds](ATLAS.md#peeling-cost).
- **Dynamic** refers to exact online insertions after polynomial preprocessing. **Frozen LB** rules out simultaneously achieving update $O(N^{1/2-\varepsilon})$ and final query $O(N^{1-\varepsilon})$ for any fixed ε > 0, even when the time guarantee applies only to histories with no old label changes. **Existence LB** uses the same exponents for pattern detection without that promise. Both are conditional on [OMv, via OuMv Theorem 2.7](https://arxiv.org/pdf/1511.06773#page=14). N bounds vertices plus relation records. A **flag** asks whether any old membership or label changed.
- A result link gives a proof or reduction. The last column links selected Lean lemmas and relevant papers. External papers may supply a definition or a starting problem. The [full atlas](ATLAS.md) specifies reductions, parameter domains and [open questions](ATLAS.md#open).

<a name="core"></a>

## 1. Core

A vertex survives when enough neighbors survive. Directed and multipartite variants impose several requirements. In the temporal rows, the objects are events.

| Graph | Static membership | Dynamic maintenance | Parallel | Lean and literature |
|---|---|---|---|---|
| Undirected | [2 is L-complete](docs/BIPARTITE.md#low) · [3 is P-complete](ATLAS.md#core-hardness) | [2 polylogarithmic](docs/BIPARTITE.md#low) · [3 frozen LB](docs/ONLINE.md#hosts) | [2 in NC²](docs/BIPARTITE.md#low) · [3 P barrier](ATLAS.md#core-hardness) | [Lean](Lean/Peeling/SilentCore.lean) · [Anderson–Mayr][am] · [Couto–Fernandes][cf] |
| Directed | [In/out (3,3) P-complete](ATLAS.md#directed) | [Frozen LB](ATLAS.md#directed) | [P barrier](ATLAS.md#directed) | [Lean](Lean/Directed/DirectedFreeze.lean) · [base problem][cf] |
| Bipartite | [One threshold 1 in AC⁰, (2,2) L-complete](docs/BIPARTITE.md#low) · [other positive pairs P-complete](docs/BIPARTITE.md#core) | [(2,2) polylogarithmic](docs/BIPARTITE.md#low) · [higher pairs frozen LB](docs/BIPARTITE.md#core) | [Low pairs in NC²](docs/BIPARTITE.md#low) · [higher P barrier](docs/BIPARTITE.md#core) | [Lean](Lean/Bipartite/BiCoreBoundary.lean) · [Prop. 6][cf] |
| Multipartite | [Three parts (1,1,2) P-complete](docs/POSITIVE.md#core) | [Positive profiles frozen LB](docs/POSITIVE.md#time) | [P barrier](docs/POSITIVE.md#core) | [Lean](Lean/Multipartite/PartCircuit.lean) · [circuit problem][cvp] |
| Temporal | [Radius ≥1, level 2 NL-complete](docs/TEMPORAL.md#reachability) · [≥3 P-complete](docs/TEMPORAL.md#core) | [All radii frozen LB](docs/TEMPORAL.md#time) | [2 in NC²](docs/TEMPORAL.md#reachability) · [≥3 P barrier](docs/TEMPORAL.md#core) | [Lean](Lean/Temporal/TimeWire.lean) · [event model][events] |
| Signed | [Positive/negative minima (3,1) P-complete](ATLAS.md#signed) | [Frozen LB](ATLAS.md#signed) | [P barrier](ATLAS.md#signed) | [Lean](Lean/Multipartite/ProfileAxis.lean) · [negative caps][caps] |
| Uniform hypergraph | [Induced degree ≥2 P-complete](docs/UNIFORM.md#core) | [Frozen LB with one birth](docs/UNIFORM.md#time) | [P barrier](docs/UNIFORM.md#results) | [Lean](Lean/Peeling/GateFamily.lean) · [circuit problem][cvp] |

<a name="truss"></a>

## 2. Truss

A surviving edge needs enough complete motifs among the surviving edges. Thresholds count support directly. For a triangle truss, support 3 corresponds to 5 under the plus-two convention.

| Graph | Static membership | Dynamic maintenance | Parallel | Lean and literature |
|---|---|---|---|---|
| Undirected | [Triangle support 3 P-complete](docs/MATRIX.md#triangle) | [Frozen LB even for the flag, two births](docs/ONLINE.md#two) | [P barrier](docs/MATRIX.md#triangle) | [Lean](Lean/Online/TwoBirthOnline.lean) · [Prop. 4][cf] |
| Directed | [Cycle/flow (3,3) P-complete](ATLAS.md#directed) | [Frozen LB](ATLAS.md#directed) · [without reverse arcs](ATLAS.md#oriented) | [P barrier](ATLAS.md#directed) | [Lean](Lean/Directed/Layers.lean) · [D-truss model][directed] |
| Bipartite | [Butterfly 1 in AC⁰](docs/BIPARTITE.md#one) · [≥2 P-complete](docs/BIPARTITE.md#ladder) | [Frozen LB](docs/BIPARTITE.md#switch) · [level-2 flag boundary](docs/BISTREAM.md) | [1 in AC⁰](docs/BIPARTITE.md#one) · [≥2 P barrier](docs/BIPARTITE.md#ladder) | [Lean](Lean/Bipartite/BiStreamReplay.lean) · [OMv][omv] |
| Multipartite | [Four parts (1,1,2,1) P-complete](docs/POSITIVE.md#truss) | [Frozen LB](docs/POSITIVE.md#time) · [three-part flag O(√N)](docs/POSITIVE.md#flag) | [Membership P barrier](docs/POSITIVE.md#truss) · [three-part flag in AC⁰](docs/POSITIVE.md) | [Lean](Lean/Multipartite/PartCone.lean) · [circuit problem][cvp] |
| Temporal | [Radius ≥2, support ≥2 P-complete](docs/TEMPORAL.md#truss) | [All radii frozen LB](docs/TEMPORAL.md#time) | [P barrier](docs/TEMPORAL.md#truss) | [Lean](Lean/Temporal/TimeTiles.lean) · [event model][events] |
| Signed | [Balanced support 3 P-complete](ATLAS.md#signed) | [Frozen LB](ATLAS.md#signed) · [sign flips](docs/RESIGN.md#three) | [P barrier](ATLAS.md#signed) | [Lean](Lean/Signed/SignCover.lean) · [base problem][cf] |
| Uniform hypergraph | [Simplex](docs/UNIFORM.md#simplex) and [intersection triangle](docs/UNIFORM.md#intersection) P-complete at ≥2 | [Frozen LB with two or one births respectively](docs/UNIFORM.md#time) | [Both P barriers](docs/UNIFORM.md#results) | [Lean](Lean/Hypergraph/RankLift.lean) · [intersection model][hyper] |

**Why the task matters.** With at most three closed biclique births and no losses per insertion, the [support-two flag](docs/BISTREAM.md) takes amortized $O(N^{35/72}\log N)$ on all promised streams. [Four births](docs/BIPARTITE.md#switch) suffice for the conditional square-root barrier. Asking about **any** level already meets that barrier at two births. See the [implementation](scripts/bitruss_stream.py).

<a name="clique"></a>

## 3. Clique

Static existence asks for a clique of a given size. The size is part of the input in the NP-completeness column. The parallel column fixes it. The dynamic column asks for the indicated **small pattern**, independently of maximal-solution output.

| Graph | Static existence | Dynamic existence LB | Parallel existence | Proof inputs and related work |
|---|---|---|---|---|
| Undirected | [Clique NP-complete](ATLAS.md#clique-transfer) | [Triangle](ATLAS.md#clique-transfer) | [Fixed size in AC⁰](ATLAS.md#fixed-size) | [Karp][karp] · [maintenance][mc] |
| Directed | [Bidirected clique and induced transitive tournament NP-complete](ATLAS.md#clique-transfer) | [Three vertices](ATLAS.md#clique-transfer) | [Fixed size in AC⁰](ATLAS.md#fixed-size) | [Karp][karp] · [enumeration](docs/ENUMERATION.md#delay) |
| Bipartite | [(p,q)-biclique NP-complete](ATLAS.md#biclique) | [Four-cycle](ATLAS.md#biclique) | [Fixed shores in AC⁰](ATLAS.md#fixed-size) | [Balanced biclique][bi] · [maintenance][mb] |
| Multipartite | [Variable parts NP-complete](ATLAS.md#clique-transfer) | [Three-part triangle](ATLAS.md#clique-transfer) | [Fixed size in AC⁰](ATLAS.md#fixed-size) | [Karp][karp] |
| Temporal | [Interval intersection](ATLAS.md#intersection) and [window frequency](docs/TEMPORAL.md#clique) NP-complete | [Triangle](ATLAS.md#clique-transfer) | [Fixed size and frequency in AC⁰](docs/TEMPORAL.md#clique) | [Lean](Lean/Temporal/SpanDelta.lean) · [window model][window] |
| Signed | [Balanced clique NP-complete](ATLAS.md#clique-transfer) | [Balanced triangle](ATLAS.md#clique-transfer) | [Fixed size in AC⁰](ATLAS.md#fixed-size) | [Lean](Lean/Signed/SignedMax.lean) · [Karp][karp] |
| Uniform hypergraph | [Fixed rank r ≥ 3 NP-complete](ATLAS.md#hyperclique) | [r+1 vertices](ATLAS.md#hyperclique) | [Fixed size in AC⁰](ATLAS.md#fixed-size) | [Karp][karp] · [three frozen labels](docs/UNIFORM-SEAL.md#exponential) |

<a name="enumeration"></a>

## 4. Maximal solutions, counting and variants

A **maximal** solution admits no extension. A **maximum** solution has largest size. One insertion can create exponentially many maximal solutions. Delay measures the time to the first output, between outputs and through termination.

| Question | Result and proof | Code or paper |
|---|---|---|
| Report both births and losses | [Polynomial delay](docs/ENUMERATION.md#delay) for the graph families above. [Rank three](docs/ENUMERATION.md#rank-three) has a cumulative bound. Polynomial delay remains open there. | [Code](scripts/enumerate_delta.py) · [Cohen–Sagiv][enum] |
| Report only losses | [Existence is NP-complete](docs/ENUMERATION.md#loss) even under both undirected freezes. [Closed bicliques](docs/ENUMERATION.md#biclique) allowing empty shores admit AC⁰ detection and polynomial delay. | [Lean](Lean/Enumeration/FrozenLoss.lean) · [bicliques][mb] |
| Compare mixed updates or time spans | [Bicliques admit polynomial delay on either side](docs/NET.md#biclique). [Interval cliques](docs/TEMPORAL.md#delay) admit polynomial joint delay. | [Batch code](scripts/net_delta.py) · [interval code](scripts/time_clique.py) |
| Count changes | [#P-completeness under polynomial-time Turing reductions](docs/ENUMERATION.md#count) · [hypergraph delay implications](docs/RANK4.md) | [Lean](Lean/Enumeration/SelectorPadding.lean) |
| Vary the model | [Variable part count](docs/DIMENSION.md) · [negative support caps](docs/SIGNED.md) · [single sign flip](docs/RESIGN.md) | [Lean](Lean/Multipartite/ProfileSAT.lean) · [signed model][caps] |

<a name="papers"></a>

## Manuscript and proof scope

**[Two Edges Suffice — Maximal-Clique Changes under Frozen Core and Truss Labels](paper/main.pdf)**<br>
Anxin Tian and Huiwen Yang · The Hong Kong University of Science and Technology<br>
[LaTeX](paper/main.tex) · [Theorem-by-theorem Lean links](THEOREMS.md) · [External papers by topic](docs/REFERENCES.md)

For n ≥ 9 and a budget of at least two insertions, the sharp maximum under both freezes is **5g(n−3)**, where g is the Moon–Moser function. [Two incident edges attain it](Lean/Extremal/Tight.lean). Conversely, one changed maximal clique [forces old truss labels to stay fixed](Lean/Separation/JointThreshold.lean). Two changes can accompany quadratically many truss changes even with every core number fixed, with [two births](Lean/Separation/TwoNew.lean) or [one birth and one loss](Lean/Separation/CascadeCount.lean).

The PDF also covers bipartite edits and a seven-layer directed construction. The broader complexity classifications are research notes. Lean checks finite statements under their stated hypotheses. Complexity-class conclusions, asymptotic bounds and external conjectures require the linked arguments. This work used AI assistance and makes no claim of peer review or priority.

<a name="verify"></a>

## Verification

With [elan](https://github.com/leanprover/elan), Bash and Python 3, run from the repository root.

```sh
bash scripts/check.sh
python3 -B scripts/check_guide.py
python3 -B scripts/check_bitruss_stream.py
```

[Lean 4.19.0](lean-toolchain) · [154 modules](lakefile.toml) · [441 audited declarations](Audit.lean) · [All checks and PDF build](scripts/README.md)

[am]: https://yancouto.github.io/p-completeness-compendium/problems/kcore/
[cf]: https://arxiv.org/pdf/2509.13584
[cvp]: https://homes.cs.washington.edu/~ruzzo/papers/limits.pdf#page=138
[omv]: https://arxiv.org/pdf/1511.06773#page=14
[events]: https://arxiv.org/abs/2309.11843
[directed]: https://www.vldb.org/pvldb/vol16/p2199-tian.pdf
[hyper]: https://www.vldb.org/pvldb/vol18/p2185-qin.pdf#page=3
[caps]: https://arxiv.org/abs/2203.13712
[karp]: https://www.cs.umd.edu/~gasarch/BLOGPAPERS/karp.pdf
[bi]: https://cgi.di.uoa.gr/~vassilis/co/biclique.pdf
[mc]: https://arxiv.org/abs/1601.06311
[mb]: https://arxiv.org/abs/1707.08272
[enum]: https://arxiv.org/abs/cs/0410039
[window]: https://link.springer.com/article/10.1007/s13278-025-01539-3
