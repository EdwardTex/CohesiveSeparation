# Two Edges Suffice

**Maximal-Clique Changes under Frozen Core and Truss Labels**

Anxin Tian and Huiwen Yang  
The Hong Kong University of Science and Technology (HKUST)

[Read the manuscript (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Theorem map](THEOREMS.md) · [中文说明](README.zh.md)

How far can maximal cliques change when every vertex keeps its core number and every old edge keeps its truss number? For graphs on at least nine vertices, two incident edge insertions already attain the largest possible change under these constraints. The exact count is **5g(n−3)**, where g is the Moon–Moser function.

The converse question has a sharp threshold too. After one insertion, a single change in the maximal-clique family forces all old truss labels to stay fixed. Two clique changes can accompany quadratically many truss changes even when every core label stays fixed.

| Insertion experiment | Maximal-clique births / losses | Changed vertex labels | Changed old edge labels |
|---|---:|---:|---:|
| Complete the missing edge of a balanced complete bipartite graph, r ≥ 2 | 1 / 0 | 2r | 0 |
| Construction on 6r+4 vertices, r ≥ 2 | 1 / 1 | 0 | 3r²−r |
| Construction on 6r+6 vertices, r ≥ 3 | 2 / 0 | 0 | 3r²−r−1 |

All counts compare the two snapshots. The paper also gives a mixed-edit result for square bipartite graphs and two seven-layer correspondences for directed truss witnesses.

## Dynamic extension

[Online reductions and proof scope (中文)](ONLINE.md) give a conditional time lower bound for just one bit per insertion, indicating whether any old truss label changed. Each insertion creates exactly two maximal cliques, destroys none and keeps every core number at four. Under the OMv conjecture, deterministic exact algorithms with polynomial preprocessing cannot guarantee amortized update time O(N^(1/2−ε)) even when the guarantee is required only on all-negative sequences. N bounds vertices plus edges. This extension is separate from the PDF.

The [finite word RAM reduction (中文)](WORDRAM.md) covers Core, Truss, Bitruss and the two-birth Truss construction. [Lean proofs](WordDriver.lean) derive online answers and bounds on clock ticks and word transfers from per-operation correctness and a total instruction bound on frozen histories. The installation count starts with a supplied program, heap and endpoint table.

## Enumeration and counting

[Enumeration matrix and proofs (中文)](ENUMERATION.md) separate joint reporting from reporting only losses. After one edge insertion, all maximal-clique changes can be listed with polynomial delay. Deciding whether any old maximal clique disappears is NP-complete even with frozen core and old truss labels. For closed bicliques allowing empty shores, the same decision is in AC⁰. The [reference algorithms](scripts/enumerate_delta.py) include balanced cliques, induced transitive tournaments and 3-uniform hypercliques.

## Multipartite profiles

[Positive thresholds and change detection (中文)](POSITIVE.md) classify the decision problem given a graph and one edge insertion. With strictly positive thresholds, detecting a change to any old truss profile is in AC⁰ for three parts and P-complete for every fixed number of parts from four onward. The corresponding core problem is P-complete from three parts. The online bounds distinguish reporting changes from querying a fixed object.

When the number of parts is itself an input, [profile change detection (中文)](DIMENSION.md) is NP-complete for both families, even when at most one object changes. The exact count of new maximal thresholds encodes the number of satisfying assignments. [Rank-four enumeration (中文)](RANK4.md) gives a separate implication for arbitrary-width CNF and revisits the earlier fixed-width assumption.

## Upper bounds on negative support

[Signed graphs (中文)](SIGNED.md) studies maximal vertex sets with bounded negative degree and maximal edge sets with bounded unbalanced support. For every fixed positive support threshold k ≥ 2 and cap r ≥ 0, deciding whether one positive edge insertion creates a new maximal solution is Σ₂ᴾ-complete for Core and NP-complete for Truss. Deciding whether any old maximal solution disappears is Σ₂ᴾ-complete for both. The constructions allow disconnected solutions. With cap zero and b negative edges or unbalanced triangles, the sharp maximum number of births and losses on each side is 2^b for Core and 3^b for Truss. The [enumerator](scripts/signed_enum.py) also supports positive caps.

## Temporal events and interval cliques

[Temporal complexity and proofs (中文)](TEMPORAL.md) treats each contact as a separate peeling object. At radius one, event Core membership at threshold two is NL-complete. With three distinct timestamps per triangle and radius two, event Truss membership at support two is P-complete. Both problems admit conditional online lower bounds even on sequences where every old event keeps its entire profile across all radii.

For cliques requiring γ contacts per pair in every window of width W, one insertion causes at most **3 + min(γ, W−γ+1)** losses per birth. This is sharp even with both event profiles frozen. [Joint enumeration](scripts/time_clique.py) has polynomial delay and space. Deciding whether any old clique disappears is NP-complete even if all losses come from extending the duration. These results are separate from the PDF.

## Mixed batches and sign changes

[Endpoint comparisons (中文)](NET.md) give polynomial delay and space for reporting either side of the change in closed bicliques under arbitrary mixed updates, allowing empty shores. For ordinary cliques, balanced cliques and transitive tournaments, the joint delay bound depends on the number of edited pairs. See the [reference algorithms](scripts/net_delta.py).

[Flipping one sign (中文)](RESIGN.md) gives a sharp threshold for balanced Truss maintenance. When exactly two maximal balanced cliques change, only the edited edge can change level. With one loss and two births, detecting a level change is P-complete, even with frozen positive and negative Core profiles. The online lower bound assumes OMv. These results are separate from the PDF.

## Uniform hypergraphs

For each fixed rank r ≥ 3, [three peeling problems (中文)](UNIFORM.md) have P-complete membership and single-insertion change detection at every fixed threshold k ≥ 2. One maximal hyperclique birth with no losses suffices for the Core and intersection-triangle reductions. Simplex support requires two changes. The online bounds assume OMv.

[Freezing all three label families (中文)](UNIFORM-SEAL.md) still permits exponentially many births and losses. An insertion can be extended to preserve every changed hyperclique as a vertex set under this freeze exactly when no lost hyperclique has size r. These results are separate from the PDF.

## Bipartite thresholds

[Closed biclique changes and peeling (中文)](BIPARTITE.md) separate the cost of a single decision from online maintenance. Even when just one closed biclique is born and none disappear, detecting any change to old butterfly levels from scratch is P-complete. With initial preprocessing, the [online algorithm](scripts/bipartite_updates.py) takes O(1) per insertion on all-negative sequences with one birth per step. Two births and no losses suffice for the conditional OMv lower bound.

For bipartite Core, every fixed pair with both thresholds at least two and one at least three has P-complete membership and change detection. The reductions preserve all butterfly levels. These results are separate from the PDF.

## Check the proofs

Install Lean via [elan](https://github.com/leanprover/elan). The toolchain file pins Lean 4.19.0. The proofs use Lean's standard library. The audit uses Bash and Python 3.

```sh
git clone https://github.com/EdwardTex/CohesiveSeparation.git
cd CohesiveSeparation
bash scripts/check.sh
lake env lean --run scripts/check_word.lean
python3 -B scripts/check_caps.py
python3 -B scripts/check_online.py
python3 -B scripts/check_delta.py
python3 -B scripts/check_parts.py
python3 -B scripts/check_profiles.py
python3 -B scripts/check_padding.py
python3 -B scripts/check_signed.py
python3 -B scripts/check_signed_delta.py
python3 -B scripts/check_signed_enum.py
python3 -B scripts/check_time_events.py
python3 -B scripts/check_time_clique.py
python3 -B scripts/check_span_sat.py
python3 -B scripts/check_net_delta.py
python3 -B scripts/check_sign_edit.py
python3 -B scripts/check_uniform.py
python3 -B scripts/check_uniform_seal.py
python3 -B scripts/check_uniform_dense.py
python3 -B scripts/check_biboundary.py
python3 -B scripts/check_bipartite.py
python3 -B scripts/check_bione.py
```

The script builds 149 library modules and prints the transitive axiom dependencies of 413 declarations in [Audit.lean](Audit.lean). It rejects unexpected axioms and incomplete proof markers. To inspect individual statements after building, use `lake env lean Audit.lean` or open [SaturationExact.lean](SaturationExact.lean) and [JointThreshold.lean](JointThreshold.lean).

## Build the paper

With a full TeX Live installation, run the following from the repository root.

```sh
cd paper
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

## Scope

This is a research manuscript with AI-assisted proof development and writing. No peer review or priority claim is implied. The finite statements are specified in Lean. The prose includes proof guides and asymptotic consequences. Supplemental modules on motif systems prove implications under explicit hypotheses. They do not certify end-to-end P-completeness or dynamic data-structure lower bounds.

[Complexity matrix (中文)](ATLAS.md) · [Reduction proofs (中文)](MATRIX.md)
