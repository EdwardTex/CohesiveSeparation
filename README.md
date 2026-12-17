# Cohesive Subgraph Complexity Theory

**English** · [中文版](README.zh.md)　|　[Contributions](#contributions) · [Core](#core) · [Truss](#truss) · [Clique](#clique) · [Enumeration](#enumeration) · [Proof roadmap](docs/INCIDENCE.md#plan) · [Prior work](docs/PRIORITY.md) · [Papers](#papers) · [Verification](#verify)

[Reproduce six result groups](artifacts/README.md) · [中文复验指南](artifacts/README.zh.md) · [Polynomial-space enumeration and exposure costs](docs/RANK-STREAM.md) · [105 result sections](artifacts/RESULTS.md)

## One face incidence graph, three complexity questions

**Which peeling levels and maximal solutions can a single edit change? Can one predict the other?** Encode [seven input models](docs/KEYED.md#model) in one [face incidence graph with support relations](docs/INCIDENCE.md#model). Direction, parts, dates and signs determine witness validity. Keys decide which contributions count only once.

```text
Records → Feasible faces → Add one element → Maximal solutions
               │
               └→ Object → Demand → Key → Witness → Required objects
                     ↑                                     │
                     └──────────── Repeat peeling ──────────┘
```

| Readout | Objects | What counts |
|---|---|---|
| Core | Vertices | Surviving incident edges or hyperedges |
| Truss | Edges or hyperedges | Surviving incident triangles or simplices |
| Higher ranks $(r,s)$ | Feasible sets of size $r$ | Size-$s$ supersets whose every size-$r$ subset survives |
| Clique family | Feasible sets | Maximal sets, births and losses |

[Our frozen Core and Truss manuscript](paper/main.pdf) asks how much the maximal clique family can change while old labels stay fixed. The [birth threshold](#births) gives conditions for the reverse implication. The [frozen graph theorem](#pair-classes) asks how much information disappears when we erase types.

**Proof strategy**　Prove a statement on the incidence graph, realize the dependencies in the original input model, then check [transfer costs and open questions](docs/INCIDENCE.md#plan).

| Complexity | Shared argument developed here | What to check in the input model |
|---|---|---|
| Static | [Reduce explicit support systems to one Truss update](THEOREMS.md#universal) | Cost of generating witnesses from records |
| Dynamic | [One path test for Core, Truss and maximal clique births](#oracle) | Edits per step, access to old bits and which solutions stay frozen |
| Parallel | [Classify dependency components](#rooted) and [distinguish walks from circuits](#pair-classes) | Construction depth, available input and the output bit |

**What is new here?** [Monotone peeling and clique incidence](docs/PRIORITY.md#framework) have established precedents. [One changed clique freezing old Truss levels](docs/PRIORITY.md#paper) follows from an earlier insertion bound. The simultaneous frozen extremum and the [online threshold under a fixed graph](docs/PRIORITY.md#online) are **candidates** after a first comparison. [Search scope and remaining checks](docs/PRIORITY.md#process)

### Main results of this project

**[Candidate theorem · One matching, one birth, one loss per satisfying assignment](#masked-pairs)**　Insert disjoint graph edges with a fixed layer of forbidden triples. Even with [all initial core and truss labels frozen](docs/MASKED-PAIRS.md#freeze), deciding whether a second change exists is NP-complete. [Parameter boundary](docs/MASKED-PAIRS.md#result) · [Prior work](docs/PRIORITY.md#masked-pairs)

**[Candidate theorem · Mixed updates keep the same output exponent](#edit-overlap)**　For fixed rank $r\ge3$ and bounded edits per vertex, [joint enumeration](docs/EDIT-OVERLAP.md#result) takes $\operatorname{poly}(N)(k+1)^{r-1}$ time through output $k$ even with arbitrarily many insertions and deletions. The key is [how few maximal faces survive a drop in rank](docs/EDIT-OVERLAP.md#overlap). [Prior work](docs/PRIORITY.md#edit-overlap)

**[Candidate theorem · Why does rank three take a quadratic output term?](#fiber-rank)**　At fixed rank $r\ge3$ the [cumulative output exponent is $r-1$](docs/FIBER-RANK.md#result), optimal under weak SETH for unrestricted CNF. The lower bound survives [one insertion, no losses and three frozen labels](docs/FIBER-RANK.md#transfer). [Research draft](paper/fiber-rank.pdf) · [Comparison with earlier bounds](docs/PRIORITY.md#fiber-rank)

**[Candidate theorem · One birth, no losses, how much work?](#edit-growth)**　For maximal hypercliques at fixed rank, [joint enumeration](docs/EDIT-GROWTH.md#upper) takes input plus output raised to an exponent linear in the maximum edit degree. Even with all three peeling labels frozen, [one change can require that exponent for full local lists](docs/EDIT-GROWTH.md#groups). [Prior work and conditional bounds for other algorithms](docs/PRIORITY.md#edit-growth)

**[Candidate theorem · How far must a temporal witness reach?](#window-fold)**　At one event per tick, a radius of order $\sqrt N$ already gives the [OMv square-root barrier](docs/WINDOW-FOLD.md#cost) for both Core and Truss, even with every surviving label frozen on charged histories. [Prior work on streaming updates](docs/PRIORITY.md#window-fold)

**[Candidate theorem · Decomposing a compressed incidence graph](#interval-peel)**　One ordered list of demands lets us [peel overlapping keys in near-linear time](docs/INTERVAL-PEEL.md#proof) in the interval description length. This gives [all event Core levels](docs/INTERVAL-PEEL.md#events) at any one radius in $O(N\log N)$ time. [Algorithmic precedents](docs/PRIORITY.md#interval-peel)

**[Candidate theorem · Reading the new edge changes the worst-case bound](#bitruss-peak)**　With at most three maximal biclique births and no losses per insertion, the entire support-two layer admits [sub-square-root amortized updates](docs/BISTREAM.md#membership). Even reading the new edge alone faces an [OMv worst-case barrier](docs/BITRUSS-PEAK.md#lower) with every old Bitruss level and diagonal core frozen. [Prior work](docs/PRIORITY.md#bitruss-peak)

**[Candidate theorem · Seven graph models, one query classification](#cube-depth)**　Suppose every hidden update has an individual probe and all informative probes read single updates. Fully adaptive clique recovery remains [PSPACE-complete](docs/CUBE-DEPTH.md#game). Fixed budgets give [exact levels of the Boolean hierarchy](docs/CUBE-DEPTH.md#rank). [Prior work and attribution](docs/PRIORITY.md#cube-depth)

**[Candidate theorem · PSPACE hardness with chains of at most two core levels](#chain-depth)**　Even when the response forest consists solely of isolated levels and two-level chains, deciding whether a budget suffices for fully adaptive clique recovery is [PSPACE-complete](docs/CHAIN-DEPTH.md#result). [General decision-tree precedent and contribution](docs/PRIORITY.md#chain-depth)

**[Candidate theorem · A forest determines exactly which core levels can change together](#core-forest)**　With one record per input, every possible response is an order ideal and every ideal occurs. This gives a [round-by-round classification](docs/CORE-FOREST.md#result) for clique recovery and a [single graph preserving both tables and maximal cliques](docs/CORE-FOREST.md#lift). [Prior work](docs/PRIORITY.md#core-forest)

**[Candidate theorem · Four independent outputs from one hypergraph](#menu-shift)**　A hidden batch can independently control hypercore changes, simplex support, intersection support and hyperclique existence. The fourth output costs no extra optional records in the [tight budget ranges](docs/MENU-SHIFT.md#four). [Prior work and scope](docs/PRIORITY.md#menu-shift)

**[Candidate theorem · How many rounds does clique recovery take?](#batch-game)**　With $r$ rounds of Truss queries and a total budget, designing a strategy is $\Sigma_{2r}^P$-complete for a designated switch and $\Sigma_{2r+1}^P$-complete for general clique existence, already on ordinary graphs. [Earlier path game](https://doi.org/10.1016/j.tcs.2008.08.034) · [Priority review](docs/PRIORITY.md#batch-game)

**[Candidate theorem · Reading a clique from peeling layers](#exact-probes)**　One hidden edge completes a five-clique. On a family of ordinary graphs, deciding this from Truss layers takes $2^d+1$ queries chosen in advance or $d+1$ adaptive queries. [Prior monotone query result](https://arxiv.org/pdf/2301.00136#page=4) · [Priority review](docs/PRIORITY.md#exact-probes)

**[Candidate classification · Which layers detect every change?](#probe-cover)**　An ordinary graph admits a unique minimum set of core probes for single-edge inputs. Choosing layers to flag all large cliques already gives a $\Sigma_2^P$-complete problem. [Earlier graph bound](https://qiangshenghua.github.io/papers/TBD2024.pdf#page=5) · [Priority review](docs/PRIORITY.md#probe-cover)

**[Candidate theorem · One star, three independent counts](#three-profiles)**　Every batch encodes three certificate counts as new Core profiles, new Truss profiles and transversal cliques. All old Pareto maxima survive. [Priority review](docs/PRIORITY.md#three-profiles)

**[Candidate theorem · What does direction buy?](#arc-budget)**　With polynomial-size hosts the worst-case saving from two arcs per bit has order $\log m$. [Priority review](docs/PRIORITY.md#arc-budget)

**Compare the seven models.** Count optional records needed to realize three prescribed Boolean functions on every batch of $m$ inputs. The first two report any change among old memberships. The last asks for a target clique. See each row for its precise quotas and function class.

| Model | Cost on large inputs | What controls the cost |
|---|---|---|
| [Undirected](docs/HIGH-CORE.md#result) | $2m-2$ without endpoint restrictions | [Shared endpoints](docs/TRACE-BUDGET.md#cells) |
| [Directed](docs/ARC-BUDGET.md#result) | $2m-\Theta(\log m)$ in polynomial size | [Incomparable quota pairs](docs/ARC-BUDGET.md#merge) |
| [Bipartite](docs/SINGLE-INPUT.md#quota), [two dates](docs/SINGLE-INPUT.md#time), [balanced signed](docs/SINGLE-INPUT.md#signed) | $m$ | [Separating the two tables](docs/SINGLE-INPUT.md#result) |
| [Multipartite](docs/THREE-PROFILES.md#result) | $m$ with variable parts | [Quotas encode assignments](docs/THREE-PROFILES.md#code) |
| [Uniform hypergraph](docs/TRACE-BUDGET.md#result) | $2m-1-\lfloor\log_2(r-s)\rfloor$ | [Fixed rank $r$, common root size $s<r$, simplex support](docs/TRACE-BUDGET.md#simplex) |

**[Candidate theorem · Which input records can Core, Truss and Clique share?](#trace-budget)**　For graphs and uniform hypergraphs, the overlap of the records determines which inputs can serve all three queries with one insertion each. [Proof and prior work](docs/PRIORITY.md#trace-budget)

**[Candidate theorem · One record controls three queries](#single-input)**　In three models, $m$ star insertions suffice for $m$ inputs. Every subset simultaneously controls changes to two old tables and clique existence. [Scope and priority review](docs/PRIORITY.md#single-input)

**[Candidate theorem · How many input edges can the three structures share?](#high-core)**　For $m\ge14$ inputs, allowing promotions at any Core level reduces the worst-case total from $2m$ to $2m-1$ on a star and $2m-2$ with unrestricted endpoints. The bounds also hold for events at one timestamp. [Priority review](docs/PRIORITY.md#high-core)

**[Candidate theorem · Two complete label tables and one clique query](#star-pair)**　In one simple undirected graph, two star edges per input suffice to control whether any Core label changes, whether any old Truss label changes and whether a large clique exists. Two are worst-case necessary when all old promotions are from 2 to 3. [Priority review](docs/PRIORITY.md#star-pair)

**[Candidate theorem · Three independent answers on one signed graph](#causes)**　Insert any subset of a single star of negative edges. A vertex’s Core membership and an edge’s Truss membership can compute two independently chosen monotone circuits. Balanced Clique existence can simultaneously compute any monotone NP predicate given by a verifier. [Priority review](docs/PRIORITY.md#causes)

**[Candidate theorem · When Clique losses change the complexity of peeling](#fan)**　At rank five, a single insertion may complete arbitrarily many simplices. With old simplex participation frozen and the old joint table supplied, detecting any promotion stays in AC⁰ through four maximal losses. Five suffice for P-completeness. [Priority review](docs/PRIORITY.md#fan)

<a name="six"></a>

**[Candidate theorem · The rank boundary for joint peeling](docs/SIX.md#result)**　A record in $J_1$ needs both a complete simplex and an intersection triangle among live records. Insert one record and preserve old simplex participation. Let $C$ and $K$ bound the numbers of completed simplices and subsumed maximal faces per insertion. The table assumes $C\ge1$ and $K\ge0$. Let $D$ count actual old promotions. [Priority review](docs/PRIORITY.md#six)

| Rank | Static membership | One step given the old table | Online at bounded degree |
|---|---|---|---|
| [2](docs/BLEND.md#result) | AC⁰ | No old promotion, new membership in AC⁰ | Constant full update |
| [3–4](docs/BLEND.md#unit) | [P-complete](docs/BLEND.md#cost) | Same as rank two | Constant full update |
| [5](#five), $C=1$ or [$K\le4$](docs/FAN.md#rule) | P-complete | Global and new bits in AC⁰, specified promotion P-complete | Constant for $D\le2$, OMv bound already for $D\le3$ |
| [5](docs/FAN.md#result), $C\ge2$ and $K\ge5$ | P-complete | All three questions P-complete | OMv bound even with $D=0$ throughout |
| [6](docs/SIX.md#site) [and above](#quiet) | P-complete | Global, specified and new-record questions all P-complete | OMv bound even on unchanged histories with $D=0$ |

The [online bound](docs/SIX.md#cost) excludes amortized $O(N^{1/2-\epsilon})$ immediate updates even if only the indicated histories must be fast. Correctness is required throughout. The [hard updates from six](docs/SIX.md#freeze) freeze every separate face test and create one maximal face without losses. At five, [freezing the second simplex layer](docs/FAN.md#geometry) restores the first rank-five row for any budgets. [English proof](THEOREMS.md#six) · [Scope](docs/SIX.md#scope) · [Checks](scripts/check_six.py) · [SixBlocks](Lean/Incidence/SixBlocks.lean) · [SixRanks](Lean/Incidence/SixRanks.lean)

**[Candidate theorems · Knowing that something changed can be easier than checking one record](#five)**　Under the single-completion promise at rank five with the old joint table, global promotion is in AC⁰ while specified promotion is P-complete. At bounded degree, two old changes per step allow constant-time maintenance. Three suffice for an OMv lower bound. [Priority review](docs/PRIORITY.md#five)

**[Candidate theorem · Zero changes or linearly many promotions](#quiet)**　One new maximal face, no losses, and every separate face test frozen. From [rank six](#six), distinguishing an unchanged joint solution from a linear number of promotions is P-hard. [Priority review](docs/PRIORITY.md#quiet)

**[Candidate theorems · The first promotion occurs at rank five](#rank-switch)**　Freeze old simplex participation. With both requirements at one, an old joint membership can change exactly from rank five onward. Even freezing all separate face tests still allows P-complete specified promotion from [rank five](#five). [Priority review](docs/PRIORITY.md#rank-switch)

**[Candidate theorems · Can two easy tests become P-complete together?](#blend)**　A simplex and an intersection triangle each suffice to support their own records. Requiring both simultaneously encodes a circuit. For triples and quadruples, freezing a single bit changes the answer at unit thresholds. [Prior work](docs/PRIORITY.md#blend)

**[Candidate theorem · Faster updates for maximal hypercliques](#tensor-batch)**　With bounded births and insertions per ridge, triples now take $O(N^{0.6635})$ worst-case time per insertion, improving our $O(N^{2/3})$ bound without a matching condition. The same method improves higher ranks. [Prior work and arithmetic inputs](docs/PRIORITY.md#tensor-batch)

**[Candidate theorem · Can one bit recover all new maximal faces?](#windows)**　With bounded births and insertions per ridge, a logarithmic number of induced subgraphs suffices. Each returns only the birth count or one raw support parity bit. The unrestricted triple case needs no matching assumption for this reduction. [Prior work](docs/PRIORITY.md#windows)

**[Candidate theorem · A fixed graph for dynamic hypercliques](#couples)**　For triples with one insertion per pair, earlier active neighbors and new maximal faces determine one another. Under a matching condition the four-birth problem has exponent $1/3$ assuming OMv. [Prior work](docs/PRIORITY.md#couples)

**[Candidate theorem · Counting maximal births by counting fixed-size witnesses](#sections)**　For triples with at most four births and one edit per pair, counting new maximal hypercliques and counting six-point faces through the new triple reduce to each other with extra work linear in the longest birth. [Prior work](docs/PRIORITY.md#sections)

**[Candidate theorem · Why does the third new solution matter?](#fork)**　With bounded edits per ridge, recover two arbitrarily long maximal faces in constant time as identifiers. Under OMv, detecting a third is hard even when all old peeling levels on faces stay fixed. [Prior work and exclusions](docs/PRIORITY.md#fork)

**[Candidate theorem · When is one new facet most expensive?](#ridge-stream)**　With unrestricted edits after preprocessing, the average cost peaks at $m=\sqrt N$ online operations. The same bound governs birth length, the new Truss level and exact local counts under the stated promises. [Priority review](docs/PRIORITY.md#ridge-stream)

**[Candidate theorem · When is reading one point easier than reporting the total?](#sparse-stream)**　A bound on edits inside a face gives an index for seven graph types. When bicore memberships above degree one and old Bitruss levels stay fixed and no solutions are lost, the third and fourth births change the cost of different queries. [Priority review](docs/PRIORITY.md#sparse-stream)

**[Candidate theorem · Which intersection triangles matter?](#contact-filters)**　Three intersection sizes determine whether a linear number of points can freeze the truss levels under a single-contact restriction. Even when the total level stays fixed, one shape can simulate a circuit. [Priority review](docs/PRIORITY.md#contact-filters)

**[Candidate theorem · How much information fits in one new clique?](#facet-rows)**　One record writes an arbitrary matrix row into a single maximal face while every old peeling profile stays fixed. We match the conditional exponent for detecting local growth. [Priority review](docs/PRIORITY.md#facet-rows)

**[Candidate theorem · Three readouts on one ordinary graph](#tree-probes)**　One edge activates the same ancestor path in Core, Truss and local maximal-clique counts. A second construction freezes every old label while a single new clique records an arbitrary set. [Priority review](docs/PRIORITY.md#tree-probes)

**[Candidate theorem · One graph for mixed quotas](#mixed-ports)**　A request can run in either or both directions. Which components read a changed bit determines five parallel classifications and the online global cut. One membership boundary reduces to a fixed-tree query. [Priority review](docs/PRIORITY.md#mixed-ports)

**[Candidate theorem · Exact online cuts on connected type graphs](#type-kernel)**　Trim the type graph once. Its shape determines when global reporting needs fewer peers than membership. The rule covers every connected simple template with at least three types and positive quotas in both directions. [Prior work](docs/PRIORITY.md#type-kernel)

**[Candidate theorem · Half the quota can suffice online](#star-quotas)**　One coloured incidence graph gives exact cuts for two online tasks. With quotas $(9,1)$ and unit centre demands, the constant-time threshold is four peers for global reporting on all-negative histories and nine for membership on arbitrary histories. [Prior work and scope](docs/PRIORITY.md#star-quotas)

**[Candidate theorem · Four cases from one record rule](#port-states)**　Remember the incoming port and discount one parent. The resulting graph classifies static membership and one insertion, and detects exactly when fixed-size clique tests suffice. [Prior work and limits](docs/PRIORITY.md#port-states)

**[Candidate theorem · A common online boundary for Core, typed Truss and full cliques](#mutual)**　The number of independent cycles separates three parallel cases. Two smaller patterns already obstruct constant-time maintenance, even for every homomorphism-preserved test between clique participation and survival. [Prior work and scope](docs/PRIORITY.md#mutual)

**[Candidate theorem · Three thresholds from one type graph](#quota-flow)**　For one-way neighbour quotas, the types on cycles, reachable from cycles, and with incoming requests give three exact cuts. [Prior work and scope](docs/PRIORITY.md#quota-flow)

**[Candidate theorem · Two thresholds in one table](#peer-layers)**　For any fixed $1\le p\le q$, one rule has single-step AC⁰ threshold $p$ with old bits and online constant-time threshold $q$. [Prior work and limits](docs/PRIORITY.md#peer-layers)

**[Candidate theorem · Counting vertices or events](#total-quota)**　With the same graph and role quotas, changing just the total key can multiply the online threshold by the number of roles. [Comparison and limits](docs/PRIORITY.md#total-quota)

**[Candidate theorem · A matching test for overlapping roles](#cover-family)**　Without old membership bits, even one possible old promotion can encode a circuit. With those bits, maximal failing sets on a graph of types determine the unit exception. [Prior work and limits](docs/PRIORITY.md#cover-family)

**[Candidate theorem · One exception for multiple quotas](#role-product)**　With the untyped graph frozen and old bits supplied, unit XOR gives AC⁰ global detection and P-complete designated promotion when the peer condition fails. [Which parts have precedents?](docs/PRIORITY.md#role-product)

**[Candidate theorem · Exact thresholds for repeated events](#event-index)**　For post-edit multiplicity at least $q$, the global threshold drops to $B-1$ throughout $q<B\le2q$. [Proof and literature review](docs/PRIORITY.md#index)

**[Candidate contribution · Two queries on the same event graph](#event-product)**　At support two under universal reception, the online peer thresholds are **0 for any old promotion and 2 for membership**. [Conditions and prior work](docs/PRIORITY.md#events)

**[Candidate contribution · Every update keeps the graph fixed](#frozen-product)**　When each record needs $B$ distinct third vertices, exactly $B$ other peers suffice for constant-time maintenance under every nontrivial rule. [Assumptions](docs/FROZEN-PRODUCT.md#result) · [Prior work](docs/PRIORITY.md#online)

**[Candidate contribution · The entire untyped graph is frozen](#pair-classes)**　One additional type on an existing edge can encode undirected reachability, directed reachability or circuit evaluation. [The rule deciding L, NL or P](docs/PAIR-CLASSES.md#result) · [Prior work](docs/PRIORITY.md#online)

**[Our theorem across ranks · Who receives support?](#rooted)**　At unit demand, the same two-colour triangles can give AC⁰, NL-complete or P-complete membership. [One rule classifies all fixed record and witness sizes](docs/ROOTED.md#result)

**[Our classification theorem · When do repeated records encode direction?](#time-keys)**　When each record needs two distinct opposite vertices, a symmetric compatibility table decides whether global promotion with one peer and old bits is L-complete or NL-complete. [Read the proof](docs/TIME-KEYS.md#result)

**[Our unifying theorem · Peers, distinct keys and direction](#tag-channels)**　With one peer and the old table, global promotion at support two can be L-, NL- or P-complete. [One projection relates tagged Core and Truss](docs/TAG-CHANNELS.md#cone)

**[Our unifying theorem · From edges to records of any fixed rank](#rank-transfer)**　How many peers make a peeling query or a maximal birth test constant-time? [One reduction preserves both readings](docs/FROZEN-RANK.md#lift)

**[Our theorem · Peer thresholds for seven Core families](#channels)**　Why can $B-1$ peers settle an ordinary Core promotion immediately while directed Core still encodes a global computation? [Static, dynamic and parallel bounds](docs/CORE-CHANNELS.md#one)

**[Our unifying theorem · One path incidence matrix, three online lower bounds](#oracle)**　A broken path can be detected via a Core promotion, Truss membership or excess maximal clique births. Reductions across seven graph types give an unconditional amortized $\Omega(\log N/\log\log N)$ lower bound. [Models and parameters](docs/PATH-MATRIX.md#result)

**[Our theorem · Can freezing all higher ranks replace freezing edges?](#path)**　With one twin, even freezing vertices and all ranks from triangles up leaves an unconditional amortized $\Omega(\log\log N)$ lower bound for detecting multiple maximal clique births. Freezing complete edge levels for any fixed witness size $s\ge3$ gives worst-case $O(1)$. The threshold changes again for [at least three births](#flag).

[Fixed witness sizes and OMv](#order) · [Counting under full freezing](#links) · [Online promotions](#stream) · [Complete old decompositions](#pins)

**[Our unifying theorem](#lift)**　For ordinary cliques, transitive tournaments and uniform hypercliques, the first promotion threshold equals the minimum cost of one static support test. [Lean proof](Lean/Incidence/FaceBudget.lean) · [One arc attains three thresholds](#levels) · [When one lookup suffices](#tags)

**Three proof questions.** Which support changes can reach an old object? [The boundary theorem](docs/KEYED.md#boundary) limits where to look. With no losses, how many births can first change an old membership bit? [The rank-gap theorem](docs/GAP.md#result) gives the sharp threshold for unit demands and the decision complexity there. How much work is needed to list the changes themselves? [The extension theorem](#net-route) traces them through the same graph.

<a name="contributions"></a>

## Our results and proofs

**Proof order**　[Encode seven input models](docs/KEYED.md#model) → [locate the effect of one edit](docs/KEYED.md#boundary) → [count maximal births](#births) → [realize a promotion](#lift) → [encode the same path test](#oracle) → [compare seven Core families](#channels) → [transfer both readings across ranks](#rank-transfer) → [compare peer tags and roles](#tag-channels) → [classify compatibility tables](#time-keys) → [classify receiver dependencies](#rooted) → [freeze the entire untyped graph](#pair-classes) → [preserve every untyped edge online](#frozen-product) → [count full event triples](#event-product) → [index repeated events](#event-index) → [classify multiple quotas](#role-product) → [allow overlapping roles](#cover-family) → [compare total counts](#total-quota) → [separate parallel and online thresholds](#peer-layers) → [compute three cuts from type arrows](#quota-flow) → [allow mutual support](#mutual) → [allow asymmetric integer quotas](#port-states) → [solve incidence stars](#star-quotas) → [classify connected templates](#type-kernel) → [mix one-way and two-way requests](#mixed-ports) → [read one tree through three structures](#tree-probes) → [freeze higher ranks](#path) → [recover the new table from keys](#tags) → [build a computation from a local instance](docs/RANK-ISOLATION.md#host) → [enumerate the changes](#net-route). We give our own proofs below and identify earlier work in the [literature guide](docs/REFERENCES.md).

**How to read these contributions.** Project results identify the source of our proofs. Candidate contributions have a [specific comparison with prior work](docs/PRIORITY.md). Other claims have not yet been assessed individually. Each result distinguishes Lean coverage, written reductions and conditional bounds.

**One graph, two kinds of transfer.** In the [seven encodings](docs/KEYED.md#model), follow an object to a demand, then to a distinct key, a witness and its required objects. This gives two routes through our proofs.

- **Transfer a computation.** Even with cycles and duplicate witnesses, [membership in an explicit monotone system](THEOREMS.md#universal) reduces to one four-part Truss update with one maximal birth and zero losses. At bounded thresholds, size is linear in the explicit support table. Constructing that table from raw records has a separate cost.
- **Compare output changes.** Follow two witnesses through a shared object to see which replacements are possible. The [exchange theorem](#swaps) counts them for adjacent ranks. To transfer a complexity bound, we also [realize the witnesses and the update in the target model](docs/FACE-SWAPS.md#cost).

[Twins](#clones) · [First promotion](#births) · [Local to global](#lift) · [Substitution](#tags) · [Comparing gaps](#profile) · [Three thresholds](#levels) · [Exchange theorem](#swaps) · [Conflict width](#period) · [Growth](#growth) · [Point support](#balance) · [Arity transfer](#width) · [Packing](#packing) · [Width thresholds](#jump) · [Support four](#four) · [Support three](#three) · [Model separation](#anchor) · [Edit degree](#rank-cap) · [Net changes](#net-route)

<a name="masked-pairs"></a>

### What changes when a graph has an independent layer of triple constraints?

[Model](docs/MASKED-PAIRS.md#result) · [English proof](THEOREMS.md#masked-pairs) · [PDF, Sections 8–9](paper/fiber-rank.pdf) · [Prior work](docs/PRIORITY.md#masked-pairs)

Count a minimal obstruction if it becomes feasible on the other side. At bounded vertex degree in these changes, ask how many such obstructions a single outside vertex can [expose through larger constraints](docs/MASKED-PAIRS.md#tree). A logarithmic cap preserves the [cumulative output exponent](docs/MASKED-PAIRS.md#bound) and [parallel budget bounds](docs/MASKED-PAIRS.md#parallel). Under weak SETH for unrestricted CNF, [superlogarithmic caps](docs/MASKED-PAIRS.md#threshold) allow hard [matching updates](docs/MASKED-PAIRS.md#matching). On the [same 208-vertex graph](docs/MASKED-PAIRS.md#freeze), changing only the static triple layer gives one or four changes. Ordinary graphs still have [polynomial delay](docs/NET-ROUTE.md#result).

[Algorithm](scripts/masked_pairs.py) · [Tests](scripts/check_masked_pairs.py) · [Formal scope](docs/MASKED-PAIRS.md#scope)

[OverlapSelect](Lean/Incidence/OverlapSelect.lean) · [MaskedTree](Lean/Incidence/MaskedTree.lean) · [MaskedPairs](Lean/Incidence/MaskedPairs.lean)

<a name="edit-overlap"></a>

### Can unchanged solutions dominate the running time?

[Theorem](docs/EDIT-OVERLAP.md#result) · [English proof](THEOREMS.md#edit-overlap) · [PDF, Sections 5–7](paper/fiber-rank.pdf) · [Prior work](docs/PRIORITY.md#edit-overlap)

If a bounded-degree $r$-uniform hypergraph has $F$ maximal independent sets, only [a fraction decreasing as a power of $F$](docs/EDIT-OVERLAP.md#overlap) can also be maximal in a hypergraph of rank below $r$. This gives a [local list bound linear in actual changes](docs/EDIT-OVERLAP.md#charge). [Reporting global completions at every prefix](docs/EDIT-OVERLAP.md#prefix) limits the extra work of mixed batches to a quadratic term in the number of outputs. Space grows linearly with that number times an input polynomial.

[Algorithm](scripts/edit_overlap.py) · [Tests](scripts/check_edit_overlap.py) · [Formal scope](docs/EDIT-OVERLAP.md#scope)

[OverlapRepair](Lean/Incidence/OverlapRepair.lean) · [OverlapTree](Lean/Incidence/OverlapTree.lean) · [OverlapSelect](Lean/Incidence/OverlapSelect.lean) · [OverlapCharge](Lean/Incidence/OverlapCharge.lean) · [OverlapPrefix](Lean/Incidence/OverlapPrefix.lean)

<a name="fiber-rank"></a>

### Why is rank three the first hard case for delay?

[Theorem](docs/FIBER-RANK.md#result) · [English proof](THEOREMS.md#fiber-rank) · [PDF](paper/fiber-rank.pdf) · [Prior work](docs/PRIORITY.md#fiber-rank)

For fixed $r\ge3$, enumerating the first $k$ minimal transversals or maximal hypercliques takes [cumulative time](docs/FIBER-RANK.md#upper) $\operatorname{poly}(N)(k+1)^{r-1}$. Choosing [a separate failed test per block](docs/FIBER-RANK.md#local) lets us [count all nonsolution maxima](docs/FIBER-RANK.md#count). Under [weak SETH for unrestricted CNF](docs/FIBER-RANK.md#sat), the exponent cannot be reduced even for total time. At rank three this conditionally excludes polynomial delay, including [one frozen update](docs/FIBER-RANK.md#transfer).

[Known lists and large transversals](docs/FIBER-RANK.md#dual) · [Algorithm](scripts/fiber_rank.py) · [Tests](scripts/check_fiber_rank.py) · [Lean locality](Lean/Incidence/FiberRank.lean) · [Interpolation](Lean/Incidence/FiberTags.lean) · [Counting](Lean/Incidence/FiberCount.lean) · [Scope](docs/FIBER-RANK.md#scope)

<a name="edit-growth"></a>

### How much does concentrating edits at one vertex cost?

[Theorem](docs/EDIT-GROWTH.md#result) · [English proof](THEOREMS.md#edit-growth) · [Related work](docs/PRIORITY.md#edit-growth)

Let $\Delta$ be the maximum number of edited records incident to a vertex and $D$ the total number of births and losses. At fixed uniform rank $r\ge3$, [packing private witnesses](docs/EDIT-GROWTH.md#packing) gives total time $(N+D+2)^{O_r(1+\Delta)}$ from two snapshots of input length $N$. [Grouped insertions](docs/EDIT-GROWTH.md#groups) can force $N^{\Omega_r(\Delta)}$ local candidates with $D=1$.

For **any** deterministic algorithm, [weak SETH for unrestricted CNF](docs/EDIT-GROWTH.md#transfer) excludes $f(\Delta)N^{o(\Delta)}$ time to test $D>1$. Under this assumption, every nondecreasing unbounded degree cap rules out output-polynomial total time. SH alone gives a weaker exclusion for polylogarithmic caps.

[Lean packing](Lean/Incidence/EditPacking.lean) · [Lean reduction](Lean/Incidence/EditGroups.lean) · [Algorithm](scripts/rank_cap.py) · [Tests](scripts/check_edit_growth.py) · [Scope](docs/EDIT-GROWTH.md#scope)

<a name="window-fold"></a>

### How much can arrive in one tick?

[Rate theorem](docs/WINDOW-FOLD.md#result) · [English proof](THEOREMS.md#window-fold) · [Prior work](docs/PRIORITY.md#window-fold)

A window holds $N$ events. Each tick inserts and expires $R$ events together. The output is one bit indicating whether any surviving event changes membership at a chosen radius $D$ and fixed level $k\ge2$. The aggregate maximal cliques stay fixed. The [same matrix layout](docs/WINDOW-FOLD.md#layout) lets either [Core](docs/WINDOW-FOLD.md#core) or [Truss](docs/WINDOW-FOLD.md#truss) carry the computation while the other stays frozen.

| Parameter regime | Cost per atomic slide |
|---|---|
| Fixed $R,D$ | [Worst-case constant time](docs/WINDOW-FOLD.md#upper) |
| $R=1$, $D=\Theta(N^\delta)$ | [OMv](docs/WINDOW-FOLD.md#cost) excludes $O(N^{\min(\delta,1/2)-\epsilon})$ |
| $R=\Theta(N^\rho)$, sufficiently large constant $D$ | [OMv](docs/WINDOW-FOLD.md#cost) excludes $O(N^{\min(2\rho,1)-\epsilon})$ |

The variable exponents above are positive rationals up to one. See the [joint bound](docs/WINDOW-FOLD.md#cost), [clock](docs/WINDOW-FOLD.md#clock), [generator](scripts/window_fold.py), [physical checks](scripts/check_window_fold.py) and [proof limits](docs/WINDOW-FOLD.md#scope).

[WindowFold](Lean/Incidence/WindowFold.lean) · [WindowBands](Lean/Incidence/WindowBands.lean) · [WindowVolume](Lean/Incidence/WindowVolume.lean) · [WindowTicks](Lean/Incidence/WindowTicks.lean)

<a name="interval-peel"></a>

### When can peeling skip explicit witnesses?

[Interval theorem](docs/INTERVAL-PEEL.md#result) · [English proof](THEOREMS.md#interval-peel) · [Prior work](docs/PRIORITY.md#interval-peel)

A witness may credit one key across many consecutive demands. [Two layers of interval counts](docs/INTERVAL-PEEL.md#proof) handle overlapping rules and dependencies in $O(L\log(2+L))$ time and linear space for a description of length $L$. For [temporal events](docs/INTERVAL-PEEL.md#events), $L=O(N)$ for Core and $O(N+P)$ for Truss, counting all $P$ nearby incident pairs scanned. At rates at least $\sqrt N$ on the stated families, recomputing Core at a selected radius matches the lower exponent.

[Algorithm](scripts/interval_peel.py) · [Tests](scripts/check_interval_peel.py) · [Lean](Lean/Incidence/IntervalPeel.lean) · [Scope](docs/INTERVAL-PEEL.md#scope)

<a name="bitruss-peak"></a>

### Which edge needs an immediate answer?

[Thresholds](docs/BITRUSS-PEAK.md#result) · [English proof](THEOREMS.md#bitruss-peak) · [Literature comparison](docs/PRIORITY.md#bitruss-peak)

Insert one bipartite edge at a time with zero losses. Each number is the first allowed count of new maximal bicliques per insertion for which OMv rules out $O(N^{1/2-\epsilon})$ updates. $N$ bounds vertices plus final edges. The algorithm sees only edits.

| Butterfly support two | Worst case | Amortized |
|---|---:|---:|
| Report whether an old edge enters | [4](docs/BIPARTITE.md#switch) | [4](docs/BIPARTITE.md#switch) |
| Read the inserted edge, or maintain the layer with constant-time reads | **[3](docs/BITRUSS-PEAK.md#lower)** | [4](docs/BIPARTITE.md#feedback-read) |

At three births, [delayed replay](docs/BITRUSS-PEAK.md#clock) still locates old promotions in worst-case $O(N^{35/72}\log N)$. One write prefix can have [many alternative last edges](docs/BITRUSS-PEAK.md#host). Freezing every bicore quota pair with both thresholds at least two limits each vertex to two edits, restoring [constant worst-case time](docs/BITRUSS-PEAK.md#upper) for the whole layer.

[Checks and limits](docs/BITRUSS-PEAK.md#scope) · [Physical tests](scripts/check_bitruss_peak.py) · [PeakBox](Lean/Incidence/PeakBox.lean) · [PeakProbe](Lean/Incidence/PeakProbe.lean) · [PeakFreeze](Lean/Incidence/PeakFreeze.lean) · [PeakQuota](Lean/Incidence/PeakQuota.lean) · [PeakClock](Lean/Incidence/PeakClock.lean)

<a name="cube-depth"></a>

### What if every peeling query reads just one bit?

[Theorem](docs/CUBE-DEPTH.md#result) · [English proof](THEOREMS.md#cube-depth) · [Literature comparison](docs/PRIORITY.md#cube-depth)

In [seven graph models](docs/CUBE-DEPTH.md#hosts), take a hidden insertion batch with one record per switch. Each informative Core or Truss quota reveals one bit and every bit has a quota. No qualifying clique exists initially. The question is whether an exact strategy can decide clique existence within $k$ probes on every path. Clique size is part of the input.

| Budget and rounds | Complete class |
|---|---|
| Fixed $k$, any positive round allowance | [$\mathrm{coBH}_{2^{k+1}-1}$](docs/CUBE-DEPTH.md#rank) |
| Fixed $k\ge1$, full batch guaranteed positive | [$\mathrm{BH}_{2^{k+1}-2}$](docs/CUBE-DEPTH.md#rank) |
| Input $k\le\lfloor\log_2 N\rfloor$, encoding length $N$ | [$\Theta_2^P$](docs/CUBE-DEPTH.md#rank) |
| Input budget, one round | [$\Pi_2^P$](docs/CUBE-DEPTH.md#rounds) |
| Input budget, fixed $r\ge2$ rounds | [$\Sigma_{2r-1}^P$](docs/CUBE-DEPTH.md#rounds) |
| Input budget, supplied round limit or fully adaptive | [PSPACE](docs/CUBE-DEPTH.md#game) |

**Why hardness survives.** A [seven-bit monotone function](docs/CUBE-DEPTH.md#terminal) saves one query under a restriction. [Rows and columns](docs/CUBE-DEPTH.md#block) preserve a hard branch against every possible first probe. The resulting [positive depth-three formula](docs/CUBE-DEPTH.md#formula) has optimal depth $15n+6$ or $15n+7$ according to the truth of a formula with $n$ quantifier pairs. The [general circuit reduction](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/LIPIcs.STACS.2025.66/LIPIcs.STACS.2025.66.pdf#page=9) supplies the quantified-game approach.

[Recognizing the promise](docs/CUBE-DEPTH.md#recognition) · [Verification limits](docs/CUBE-DEPTH.md#scope) · [Six-bit enumeration](scripts/check_cube_depth.py) · [Budget checks](scripts/check_cube_rank.py) · [Boolean hierarchy](https://userpages.cs.umbc.edu/chang/papers/Q32/Q32.pdf#page=3)

Lean 4　[CubeSix](Lean/Incidence/CubeSix.lean) · [CubeTerminal](Lean/Incidence/CubeTerminal.lean) · [CubeBlock](Lean/Incidence/CubeBlock.lean) · [CubeFocus](Lean/Incidence/CubeFocus.lean) · [CubeChoice](Lean/Incidence/CubeChoice.lean) · [CubeGame](Lean/Incidence/CubeGame.lean) · [CubeFormula](Lean/Incidence/CubeFormula.lean) · [CubeRank](Lean/Incidence/CubeRank.lean)

<a name="chain-depth"></a>

### How hard is choosing the next core query?

[Exact classification](docs/CHAIN-DEPTH.md#result) · [English proof](THEOREMS.md#chain-depth) · [Literature comparison](docs/PRIORITY.md#chain-depth)

Each hidden switch inserts one record or each deletes one. Query one core level at a time to decide clique existence after the batch. Both the target size and the query budget are inputs. **Even when the full table always determines the answer, finding whether the budget suffices is PSPACE-complete.** This holds for graphs and whole-record cores of every fixed rank $s\ge2$.

Two switches sharing a center can yield only $00,10,11$ at its two levels. These [thresholds](docs/CHAIN-DEPTH.md#gate) and a [one-query gap](docs/CHAIN-DEPTH.md#end) encode a [quantified formula](docs/CHAIN-DEPTH.md#game) with $n$ pairs. Its [optimal depth](docs/CHAIN-DEPTH.md#cost) is $5n+3$ if true and $5n+4$ if false. The [graph construction](docs/CHAIN-DEPTH.md#host) preserves the cost even with access to both Core and Truss on the lifted graph, comparing persistent objects.

The [general circuit proof](docs/PRIORITY.md#chain-depth) already uses choice pairs and fallback tasks. The candidate contribution is the restriction to monotone targets with fixed threshold tests and its single-record realization.

[Formal scope](docs/CHAIN-DEPTH.md#scope) · [Optimal trees](scripts/check_chain_depth.py) · [Expanded hosts](scripts/check_chain_hosts.py) · [Earlier general circuit proof](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/LIPIcs.STACS.2025.66/LIPIcs.STACS.2025.66.pdf#page=7)

Lean 4　[ChainDepth](Lean/Incidence/ChainDepth.lean) · [ChainGuard](Lean/Incidence/ChainGuard.lean) · [ChainChoice](Lean/Incidence/ChainChoice.lean) · [ChainModel](Lean/Incidence/ChainModel.lean) · [ChainGame](Lean/Incidence/ChainGame.lean)

<a name="core-forest"></a>

### Which peeling levels can change together?

[Theorems](docs/CORE-FOREST.md#result) · [English proof](THEOREMS.md#core-forest) · [Literature comparison](docs/PRIORITY.md#core-forest)

For independent single-record insertions or deletions, [an unchanged level](docs/CORE-FOREST.md#cuts) separates lower and higher effects. If a level changes, every descendant in its [forest](docs/CORE-FOREST.md#image) must also change. Every such choice occurs. [Any forest can occur, and mixed edits can fail on three vertices](docs/CORE-FOREST.md#converse).

| Rounds for general clique recovery | Scalar Core | Ordinary Truss |
|---|---|---|
| 1 | $\Pi_2^P$ · [Final batch](docs/CORE-FOREST.md#probes) | $\Sigma_3^P$ · [Proof](docs/BATCH-GAME.md#result) |
| Fixed $r\ge2$ | $\Sigma_{2r-1}^P$ · [Round transfer](docs/CORE-FOREST.md#clock) | $\Sigma_{2r+1}^P$ · [Proof](docs/BATCH-GAME.md#result) |
| Supplied round limit | PSPACE · [Variable rounds](docs/CORE-FOREST.md#result) | PSPACE · [Proof](docs/BATCH-GAME.md#result) |
| Fully adaptive | PSPACE · [Chains](docs/CHAIN-DEPTH.md#cost) | PSPACE · [Proof](docs/BATCH-GAME.md#result) |

These are complete classes for an input budget and a hidden insertion batch. [Unique final list](docs/CORE-FOREST.md#probes) · [One extra round](docs/CORE-FOREST.md#clock) · [Truss proof](docs/BATCH-GAME.md#result).

[Simultaneous reduction](docs/CORE-FOREST.md#lift)　On $19n$ vertices each original core number reappears as a spoke support number and a shifted core number. Every original maximal clique has $n^2+1$ extensions. Each edit stays a single edge, with quadratic padding.

[Formal scope](docs/CORE-FOREST.md#scope) · [Forest checks](scripts/check_core_forest.py) · [Round checks](scripts/check_forest_clock.py) · [All layers and maximal cliques](scripts/check_forest_lift.py) · [Previous batch bounds](https://qiangshenghua.github.io/papers/TBD2024.pdf#page=5)

Lean 4 · [CoreForest](Lean/Incidence/CoreForest.lean) · [ForestLoss](Lean/Incidence/ForestLoss.lean) · [ForestProbes](Lean/Incidence/ForestProbes.lean) · [ForestClock](Lean/Incidence/ForestClock.lean) · [ForestLift](Lean/Incidence/ForestLift.lean)

<a name="menu-shift"></a>

### How much can one insertion tell us?

[Theorems](docs/MENU-SHIFT.md#result) · [English proof](THEOREMS.md#menu-shift) · [Literature review](docs/PRIORITY.md#menu-shift)

| Host | What stays fixed | What changes |
|---|---|---|
| Uniform hypergraph, rank $s\ge3$ | Same inputs, same optional records | [Compensate for existing pairs](docs/MENU-SHIFT.md#contact) to program [both support tables, one core bit and a clique verifier](docs/MENU-SHIFT.md#four) independently |
| Directed or temporal graph | One record per bit, any number of query rounds $r\ge1$ | Add auxiliary bits and [exactly $g=O(t)$ queries](docs/MENU-SHIFT.md#cost) to the optimum on $t$-bit rows. [Each quota reads at most one clique input](docs/MENU-SHIFT.md#degree) |

**[One query or impossible](docs/MENU-SHIFT.md#weight).** Even with just one distinct nonconstant observation, deciding recoverability of general clique existence is $\Pi_2^P$-complete for ordinary, uniform, directed and event cores at every fixed positive budget.

The second construction uses [frameproof codes](https://epubs.siam.org/doi/10.1137/S0895480101384633) to [decode differences](docs/MENU-SHIFT.md#code) and [handle every mask](docs/MENU-SHIFT.md#guard). The first uses the [hyper-triangle definition](https://www.vldb.org/pvldb/vol18/p2185-qin.pdf#page=2) and independent peeling. [Formal scope](docs/MENU-SHIFT.md#scope) · [Mask checks](scripts/check_menu_shift.py) · [Host checks](scripts/check_menu_hosts.py)

Lean 4 · [MenuShift](Lean/Incidence/MenuShift.lean) · [MenuCode](Lean/Incidence/MenuCode.lean) · [MenuGuard](Lean/Incidence/MenuGuard.lean) · [MenuContact](Lean/Incidence/MenuContact.lean) · [MenuWeight](Lean/Incidence/MenuWeight.lean)

<a name="batch-game"></a>

### What changes when the target is any qualifying clique?

**[Candidate classification](docs/BATCH-GAME.md#result)**　A query reports whether an old object gained membership at one quota after a hidden batch. Each round is simultaneous. Decide if the worst-case **total** number of queries can fit the input budget. General clique size is part of the input. [English proof](THEOREMS.md#batch-game) · [Priority review](docs/PRIORITY.md#batch-game)

| Rounds | Designated switch | General clique | Proof |
|---|---|---|---|
| 1 | $\Sigma_2^P$ | $\Sigma_3^P$ | [Quantifiers](docs/BATCH-GAME.md#upper) |
| 2 | $\Sigma_4^P$ | $\Sigma_5^P$ | [Order of play](docs/BATCH-GAME.md#slots) |
| Fixed $r\ge1$ | $\Sigma_{2r}^P$ | $\Sigma_{2r+1}^P$ | [All input masks](docs/BATCH-GAME.md#rails) |
| Unrestricted | PSPACE | PSPACE | [Depth](docs/EXACT-PROBES.md#depth) |

Entries are complete classes under the [host and packet assumptions](docs/BATCH-GAME.md#result). Ordinary [Truss](docs/BATCH-GAME.md#support) uses one edge per input. See [degree pairs and time](docs/BATCH-GAME.md#degree) and [variable parts with unary budgets](docs/BATCH-GAME.md#parts). For one-edge scalar Core, even [unlimited recovery](docs/BATCH-GAME.md#scalar) of general clique existence is $\Pi_2^P$-complete. For input budgets see [bounded rounds](#core-forest) and [fully adaptive queries](#chain-depth).

[Formal scope](docs/BATCH-GAME.md#scope) · [Strategy search](scripts/check_batch_game.py) · [19-part graph](scripts/check_batch_parts.py) · [Precedent for even levels](https://doi.org/10.1016/j.tcs.2008.08.034)

Lean 4 · [BatchSlots](Lean/Incidence/BatchSlots.lean) · [BatchTiming](Lean/Incidence/BatchTiming.lean) · [BatchGame](Lean/Incidence/BatchGame.lean) · [BatchRails](Lean/Incidence/BatchRails.lean) · [BatchVisible](Lean/Incidence/BatchVisible.lean)

<a name="exact-probes"></a>

### Can peeling layers reveal a clique exactly?

**[Candidate classification](docs/EXACT-PROBES.md#result)**　A hidden batch contains an optional record that completes a specified clique. A query asks if any old object gained membership at one quota. The graph fixes the available questions. The algorithm must answer correctly on every batch. [English proof](THEOREMS.md#exact-probes) · [Prior work](docs/PRIORITY.md#exact-probes)

| Question | Result | Proof |
|---|---|---|
| How many queries on an ordinary graph? | Single-edge Core gives one or no solution. Truss can require $2^d+1$ fixed versus $d+1$ adaptive. | [Core exchange](docs/EXACT-PROBES.md#scalar) · [Two additional columns](docs/EXACT-PROBES.md#pair) |
| Can a strategy fit a given budget? | In the fixed-dimensional models realizing arbitrary menus, fixed selection is $\Sigma_2^P$-complete and adaptive depth is PSPACE-complete. | [Depth reduction](docs/EXACT-PROBES.md#depth) · [Degree](docs/EXACT-PROBES.md#degree) · [Support](docs/EXACT-PROBES.md#support) |
| What if the number of parts varies? | Both become NEXP-complete with binary budgets. | [Addressed quotas](docs/EXACT-PROBES.md#parts) |
| What does parallelism buy? | At $d=4$, allowing one through five rounds gives minimum total costs **17, 8, 7, 6, 5**. | [Exact round formula](docs/EXACT-PROBES.md#rounds) · [Earlier tree bound](https://arxiv.org/pdf/1104.5098#page=7) |

[Formal scope and open cases](docs/EXACT-PROBES.md#scope) · [Exhaustive checks](scripts/check_exact_probes.py) · [Physical graph](scripts/check_probe_channels.py) · [Circuit-DT](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/LIPIcs.STACS.2025.66/LIPIcs.STACS.2025.66.pdf#page=4)

Lean 4 · [ExactMarker](Lean/Incidence/ExactMarker.lean) · [ExactTree](Lean/Incidence/ExactTree.lean) · [ExactScalar](Lean/Incidence/ExactScalar.lean) · [ExactRails](Lean/Incidence/ExactRails.lean) · [ExactRounds](Lean/Incidence/ExactRounds.lean)

<a name="probe-cover"></a>

### Which layers detect every batch?

**[Candidate classification across seven graph models](docs/PROBE-COVER.md#result)**　A probe asks whether any old object gained membership at one quota since initialization. Choose at most $k$ quotas before seeing the batch. Every nonempty change must register. [Prior work](docs/PRIORITY.md#probe-cover) · [English proof](THEOREMS.md#probe-cover)

| Model | Complexity of choosing probes | Proof |
|---|---|---|
| Scalar core, graphs and uniform hypergraphs | P-complete for one record per bundle, $\Theta_2^P$-complete for any fixed cap ≥2, $\Sigma_2^P$-complete for unrestricted bundles | [Layer bound](docs/PROBE-COVER.md#packets) · [Clique alarms](docs/PROBE-COVER.md#alarm) |
| Directed, signed, bipartite with both quotas ≥2, fixed multipartite Core, event Core | $\Sigma_2^P$-complete even with one record per input | [Degree pairs](docs/PROBE-COVER.md#pairs) · [Time](docs/PROBE-COVER.md#time) |
| Truss, fixed dimensions except three-part positive quotas | $\Sigma_2^P$-complete | [Shared switches](docs/PROBE-COVER.md#support) · [Cone](docs/PROBE-COVER.md#cone) |
| Bipartite Core allowing one, three-part Truss | NP-complete | [Why small quotas matter](docs/PROBE-COVER.md#fringe) |
| Variable parts, either table | $\Sigma_2^P$-complete for unary $k$, NEXP-complete for binary $k$ | [Encoding a column](docs/PROBE-COVER.md#index) |

[Hidden batches can need $m/2+1$ deterministic probes or just two randomized probes](docs/PROBE-COVER.md#cover) · [Covering matrix](docs/PROBE-COVER.md#family) · [Formal scope](docs/PROBE-COVER.md#scope) · [Construction](scripts/probe_program.py) · [Small instances](scripts/check_probe_cover.py) · [Cross-model checks](scripts/check_probe_channels.py)

Lean 4 · [ProbePalette](Lean/Incidence/ProbePalette.lean) · [ProbeCover](Lean/Incidence/ProbeCover.lean) · [ProbeCost](Lean/Incidence/ProbeCost.lean) · [ProbeIndex](Lean/Incidence/ProbeIndex.lean)

<a name="three-profiles"></a>

### Three exact counts on one multipartite graph

**[Candidate theorem](docs/THREE-PROFILES.md#result)**　With variable parts and positive quotas, one star edge per input realizes three separate counts of accepted pairs $(Y,w)$ with $Y\subseteq X$, all zero initially. Only one old vertex and one old edge can gain profiles. Each gain is a new Pareto maximum. [Prior work and limits](docs/PRIORITY.md#three-profiles)

[Unique transversal](docs/THREE-PROFILES.md#choices) · [Assignment code](docs/THREE-PROFILES.md#code) · [Degree isolation](docs/THREE-PROFILES.md#core) · [Endpoint tests](docs/THREE-PROFILES.md#support) · [Parsimonious #P bounds, batch patterns and online cost](docs/THREE-PROFILES.md#cost) · [English proof](THEOREMS.md#three-profiles) · [Scope](docs/THREE-PROFILES.md#scope) · [Graph generator](scripts/three_profiles.py) · [Tests](scripts/check_three_profiles.py)

Related papers · [Multilayer cores](https://fgullo.github.io/files/papers/CIKM17_MLCores.pdf#page=3) · [FirmTruss](https://www.vldb.org/pvldb/vol16/p505-behrouz.pdf#page=4) · [Sun et al.](https://www.comp.hkbu.edu.hk/~xinhuang/publications/pdfs/SIGMOD2026-BiCore.pdf#page=19)

Lean 4 · [QuotaBirth](Lean/Incidence/QuotaBirth.lean) · [QuotaOrder](Lean/Incidence/QuotaOrder.lean)

<a name="arc-budget"></a>

### Directed graphs and the size of the host

**[Candidate theorem](docs/ARC-BUDGET.md#result)**　To save $q$ arcs from $2m$, a host of size polynomial in the description and $2^q$ suffices. Some polynomial-size functions force $2^{\Omega(q)}$ vertices even with arbitrary endpoints. Applies separately to bidirected cliques and to transitive tournaments on oriented inputs. The leading constant is open. [Priority review](docs/PRIORITY.md#arc-budget)

[Fixed test circuit](docs/ARC-BUDGET.md#tests) · [Witness count](docs/ARC-BUDGET.md#merge) · [Cycle and flow](docs/ARC-BUDGET.md#support) · [Degree quotas](docs/ARC-BUDGET.md#degree) · [Complexity and proof scope](docs/ARC-BUDGET.md#cost) · [English proof](THEOREMS.md#arc-budget) · [Component tests](scripts/check_arc_budget.py)

Related papers · [D-core maintenance](https://doi.org/10.1109/ICDE65448.2025.00058) · [Parallel D-core](https://www.vldb.org/pvldb/vol17/p2654-luo.pdf#page=1) · [D-truss](https://www.vldb.org/pvldb/vol16/p2199-tian.pdf#page=3)

Lean 4 · [ArcMerge](Lean/Incidence/ArcMerge.lean) · [ArcChunk](Lean/Incidence/ArcChunk.lean) · [ArcOffset](Lean/Incidence/ArcOffset.lean)

<a name="trace-budget"></a>

### Overlap determines the cost of shared inputs

**[Candidate theorems](docs/TRACE-BUDGET.md#result)**　Fix rank $r\ge2$ and require $s<r$ common vertices in every optional record. One host realizes two arbitrary monotone circuits false at zero and an existential verifier on all input subsets. They report changes to old induced core numbers, changes to old simplex supports and existence of a large clique, respectively. [Priority review](docs/PRIORITY.md#trace-budget)

**Prescribed records.** For $m\ge2q+1$, the first $q$ inputs can use specified single records iff every nonempty subset of them occurs as the exact set containing some vertex outside the common root. [Witness unions](docs/TRACE-BUDGET.md#merge) · [Necessity](docs/TRACE-BUDGET.md#cells) · [Sufficiency](docs/TRACE-BUDGET.md#layout)

**Free choice.** Put $d=r-s$, $b=1+\lfloor\log_2 d\rfloor$. With $m\ge(2b+4)^3$ the exact worst-case cost is $2m-b$ optional records. For $d\le2$ this already holds from $m\ge14$. The remaining intermediate sizes are open in general. [One test circuit for all choices](docs/TRACE-BUDGET.md#codes)

| Free vertices per record | 1 | 2 or 3 | 4 to 7 | 8 to 15 |
|---|---|---|---|---|
| [Large-input cost](docs/TRACE-BUDGET.md#result) | $2m-1$ | $2m-2$ | $2m-3$ | $2m-4$ |

[Degree isolation](docs/TRACE-BUDGET.md#degree) · [Simplex support with intersection levels frozen](docs/TRACE-BUDGET.md#simplex) · [Batch and online bounds](docs/TRACE-BUDGET.md#cost) · [English proof](THEOREMS.md#trace-budget) · [Verification limits](docs/TRACE-BUDGET.md#scope) · [Construction](scripts/trace_budget.py) · [Tests](scripts/check_trace_budget.py)

Lean 4 · [TraceUnion](Lean/Incidence/TraceUnion.lean) · [TraceCell](Lean/Incidence/TraceCell.lean) · [TraceCount](Lean/Incidence/TraceCount.lean) · [TraceTest](Lean/Incidence/TraceTest.lean) · [TraceGate](Lean/Incidence/TraceGate.lean)

<a name="single-input"></a>

### One record, three queries

**[Candidate representation theorem](docs/SINGLE-INPUT.md#result)**　Choose two monotone circuits false on empty input and one existential verifier. In each row, one graph works for every subset of the same $m$ optional star records. The circuits decide whether any entry changes in the respective old tables. The verifier decides clique existence. Disjoint nonempty inputs make $m$ optimal. [Priority review](docs/PRIORITY.md#single-input)

| Host and proof | Core table | Truss table | Clique query |
|---|---|---|---|
| [Balanced signed graph](docs/SINGLE-INPUT.md#signed) | Positive and negative degree lower bounds $a,b\ge1$ | Balanced triangles | Total size, no faction quotas |
| [Two dates](docs/SINGLE-INPUT.md#time) | Old events, every radius | Old events, every radius | One contact per pair in the fixed two-date window |
| [Bipartite graph](docs/SINGLE-INPUT.md#quota) | Both quotas $\ge2$ | [Butterflies](docs/SINGLE-INPUT.md#wing) | [Ordered biclique](docs/SINGLE-INPUT.md#selector) |

A unit shore quota would reveal every insertion. The temporal construction allows late arrivals. [Sun et al.](https://doi.org/10.1145/3786618) already reduce multiple peeling tasks to Bi-Core. Their [edge–butterfly graph](https://www.comp.hkbu.edu.hk/~xinhuang/publications/pdfs/SIGMOD2026-BiCore.pdf#page=7) can gain many incidences per edit. Here the budget counts original records shared by all three queries.

[English proof](THEOREMS.md#single-input) · [Batch and online bounds](docs/SINGLE-INPUT.md#patterns) · [Formal scope](docs/SINGLE-INPUT.md#scope) · [Signed and temporal](scripts/single_input.py) · [Tests](scripts/check_single_input.py) · [Bipartite](scripts/one_cell.py) · [Tests](scripts/check_one_cell.py)

Lean 4 · [SoloQuota](Lean/Incidence/SoloQuota.lean) · [SoloWindow](Lean/Incidence/SoloWindow.lean) · [SoloBoard](Lean/Incidence/SoloBoard.lean)

<a name="high-core"></a>

### Sharing inputs across three structures

**[Candidate theorem](docs/HIGH-CORE.md#result)**　Use one host for every subset of $m\ge14$ disjoint input bundles. Two independent monotone circuits, both false on empty input, specify whether the complete Core and Truss tables change relative to their initial entries. Specify clique existence by a monotone NP verifier. Count only optional edges. [Priority review](docs/PRIORITY.md#high-core)

| Exact worst-case total | One center | Any endpoints |
|---|---|---|
| [Core promotions restricted to 2 through 3](docs/STAR-PAIR.md#barrier) | $2m$ | $2m$ |
| [Unrestricted Core levels](docs/HIGH-CORE.md#lift) | $2m-1$ | [$2m-2$](docs/HIGH-CORE.md#two) |
| [Single timestamp, comparing old events](docs/HIGH-CORE.md#time) | $2m-1$ | $2m-2$ |

A higher layer lets one input serve all three queries. [Aligning levels](docs/HIGH-CORE.md#align) and [merging witnesses](docs/HIGH-CORE.md#merge) bound how often this can happen. The [lower-bound family](docs/HIGH-CORE.md#family) uses finite verification at 14–68 and a uniform argument from 69.

[English proof](THEOREMS.md#high-core) · [Formal scope](docs/HIGH-CORE.md#scope) · [Construction](scripts/high_core.py) · [Verification](scripts/check_high_core.py)

Lean 4 · [StarLevel](Lean/Incidence/StarLevel.lean) · [StarSplice](Lean/Incidence/StarSplice.lean) · [StarFork](Lean/Incidence/StarFork.lean) · [StarObserved](Lean/Incidence/StarObserved.lean) · [StarShare](Lean/Incidence/StarShare.lean)

<a name="star-pair"></a>

### Which combinations can a batch produce?

**[Candidate theorem](docs/STAR-PAIR.md#result)**　The two complete tables change according to independently chosen monotone circuits initially false. The clique bit can simultaneously realize a monotone NP predicate. The [one-edge obstruction](docs/STAR-PAIR.md#barrier) explains why the signed result below needs different hypotheses. [Priority review](docs/PRIORITY.md#star-pair)

Start without the target clique. Choose any subset of two-edge bundles on one star. The three bits record changes from the initial Core and Truss tables and current clique existence, in that order. Nonconstant entries are completeness classes.

| Desired bits | Five vertices | Variable target $k\ge5$ |
|---|---|---|
| [000](docs/STAR-PAIR.md#patterns) | Always | Always |
| [001 or 111](docs/STAR-PAIR.md#patterns) | P | NP |
| [011 or 101](docs/STAR-PAIR.md#patterns) | NP | NP |
| [010, 100 or 110](docs/STAR-PAIR.md#patterns) | NP | $\Sigma_2^P$ |

[Online](docs/STAR-PAIR.md#online), even one edge per input with both tables always frozen suffices for the OMv lower bound for five-clique existence. It measures optional edges.

[English proof](THEOREMS.md#star-pair) · [Core feedback](docs/STAR-PAIR.md#rings) · [Truss support](docs/STAR-PAIR.md#truss) · [Clique protection](docs/STAR-PAIR.md#selector) · [Proof scope](docs/STAR-PAIR.md#scope) · [Host](scripts/star_pair.py) · [Tests](scripts/check_star_pair.py)

Lean 4 · [StarBarrier](Lean/Incidence/StarBarrier.lean) · [StarFeedback](Lean/Incidence/StarFeedback.lean) · [StarSwitch](Lean/Incidence/StarSwitch.lean) · [StarPattern](Lean/Incidence/StarPattern.lean)

<a name="causes"></a>

### From a single change to every subset of the edits

**[Candidate representation theorem](docs/CAUSES.md#shared)**　Use one globally balanced signed graph, lower degree quotas of one positive and three negative neighbors, balanced triangle support three and total clique target $k\ge7$. Give each of three switches its own output. The eight subsets give all eight answer triples. Independence covers the designated bits. [Priority review](docs/PRIORITY.md#causes)

**How many edits are indispensable?** Let $d$ be the largest size of a minimal true batch. The [seven models](docs/CAUSES.md#models) share the following [classification](docs/CAUSES.md#result) for deciding $d\le b$ from the host and edit list. Entries give completeness classes.

| Query | $b=1$ | Fixed $b\ge2$ | Input $b$ |
|---|---|---|---|
| [Core or Truss membership](docs/CAUSES.md#peeling) | P | coNP | coNP |
| [Clique existence, variable target](docs/CAUSES.md#oracle) | $\Theta_2^P$ | $\Theta_2^P$ | $\Pi_2^P$ |

With correct small-batch answers supplied, the second row becomes coNP-complete for fixed $b$. For [online maintenance](docs/CAUSES.md#online) with that table and a width promise, $d\le1$ gives constant time. At $d\le2$ OMv excludes amortized $O(m^{1-\epsilon})$ even on false histories for $m$ optional records. Fixed-target Clique has a separate AC⁰ recognition bound.

[English proof](THEOREMS.md#causes) · [Single-edge selector](docs/CAUSES.md#selector) · [Formal scope](docs/CAUSES.md#scope) · [Construction](scripts/causes.py) · [Shared graph tests](scripts/check_causes.py) · [Transfers](scripts/check_cause_models.py)

Lean 4 · [CauseTable](Lean/Incidence/CauseTable.lean) · [CauseKeyed](Lean/Incidence/CauseKeyed.lean) · [CauseOracle](Lean/Incidence/CauseOracle.lean) · [CauseHub](Lean/Incidence/CauseHub.lean) · [CauseClique](Lean/Incidence/CauseClique.lean)

<a name="fan"></a>

### One insertion, arbitrarily many completed simplices

**[Candidate threshold](docs/FAN.md#result)**　For $J_1$, freeze old simplex participation and supply the old joint table. Let $\ell$ count subsumed maximal faces and $D$ count old promotions. [Priority review](docs/PRIORITY.md#fan)

| Rank | Detecting any promotion or membership of the new record |
|---|---|
| 2–4 | [AC⁰ for all budgets](docs/BLEND.md#unit) |
| 5 | [AC⁰ for $\ell\le4$](docs/FAN.md#rule), [P-complete at $\ell=5$](docs/FAN.md#gate). [Freezing layer two](docs/FAN.md#geometry) restores AC⁰ at every budget |
| 6 and above | [P-complete even at zero losses](#six) |

At five with bounded degree the local rule updates the entire table in constant time for $D\le2$ per step. At five losses OMv [rules out](docs/FAN.md#cost) amortized $O(N^{1/2-\epsilon})$ immediate updates even if only unchanged histories with $D=0$ must be fast.

[English proof](THEOREMS.md#fan) · [Withdrawing witnesses](docs/FAN.md#strip) · [Transfer checks](docs/FAN.md#trace) · [Decision and construction](scripts/fan.py) · [Checks](scripts/check_fan.py)

Lean 4 · [FanStrip](Lean/Incidence/FanStrip.lean) · [FanPrune](Lean/Incidence/FanPrune.lean) · [FanRead](Lean/Incidence/FanRead.lean) · [FanLoss](Lean/Incidence/FanLoss.lean) · [FanGate](Lean/Incidence/FanGate.lean)

<a name="five"></a>

### Rank five separates three questions about one insertion

**[Candidate theorems](docs/FIVE.md#result)**　For $J_1$, freeze old simplex participation and complete at most one simplex. Let $D$ count old records entering the joint solution. The [hard instances](docs/FIVE.md#blocks) even [freeze all separate face tests](docs/FIVE.md#freeze). [Priority review](docs/PRIORITY.md#five)

| Input | What can be computed? |
|---|---|
| Correct old table | [Global promotion, new membership and $\min(D,3)$](docs/FIVE.md#rule) in uniform AC⁰. Specified promotion and $D\ge4$ are [P-complete](docs/FIVE.md#cost) |
| [No old table](docs/FIVE.md#cost) | Global promotion and new membership are P-complete |
| [Online at bounded degree](docs/FIVE.md#cost) | Worst-case constant full updates when $D\le2$ at every step. Even just requiring speed on $D\le3$ histories, OMv rules out amortized $O(N^{1/2-\epsilon})$ for immediate global answers |

[English proof](THEOREMS.md#five) · [Replacement](docs/FIVE.md#transfer) · [Eight-point proof](docs/FIVE.md#trace) · [Limits](docs/FIVE.md#scope) · [Construction](scripts/five.py) · [Finite classification](scripts/five_certificate.py) · [Checks](scripts/check_five.py)

Lean 4 · [FiveRead](Lean/Incidence/FiveRead.lean) · [FivePrune](Lean/Incidence/FivePrune.lean) · [FiveTrace](Lean/Incidence/FiveTrace.lean) · [FiveCap](Lean/Incidence/FiveCap.lean) · [FiveBlocks](Lean/Incidence/FiveBlocks.lean)

<a name="quiet"></a>

### From a specified record to the whole joint solution

**[Candidate theorem](docs/QUIET.md#result)**　For the joint unit test $J_1$, compile [seven explicit support models](docs/QUIET.md#compiler) to one bounded-degree uniform hypergraph. Every edit creates one maximal face with no losses. While the answer stays false, **even the new record stays out**. The first true step promotes a linear number of old records. [Priority review](docs/PRIORITY.md#quiet)

| Assumptions | Result |
|---|---|
| $p\ge6$, separate simplex, intersection and vertex core levels frozen | [Three simplices](docs/QUIET.md#site) [need a reader to survive](docs/QUIET.md#contact). Any old promotion, a specified promotion and membership of the inserted record are P-complete even given the old table |
| $p\ge7$, additionally [all uniform face tests frozen](docs/QUIET.md#freeze) | Same hardness. Static membership is P-complete. AC⁰ fails even for the zero versus linear gap |

[Online](docs/QUIET.md#cost)　OMv excludes amortized $O(N^{1/2-\epsilon})$ updates for each immediate answer even on histories where the joint solution never changes.

[English proof](THEOREMS.md#quiet) · [中文证明](docs/QUIET.md#result) · [Limits](docs/QUIET.md#scope) · [Construction](scripts/quiet.py) · [Checks](scripts/check_quiet.py)

Lean 4 · [QuietJoin](Lean/Incidence/QuietJoin.lean) · [QuietCut](Lean/Incidence/QuietCut.lean) · [QuietFlow](Lean/Incidence/QuietFlow.lean) · [QuietHit](Lean/Incidence/QuietHit.lean) · [QuietFreeze](Lean/Incidence/QuietFreeze.lean)

<a name="rank-switch"></a>

### The first promotion under frozen simplex participation

**[Candidate theorems](docs/RANK-SWITCH.md#result)**　In a $p$-uniform hypergraph, $J_1$ requires one complete simplex and one intersection triangle on the same surviving records. Every construction has bounded degree, one maximal birth and no losses. [Priority review](docs/PRIORITY.md#rank-switch)

| What stays fixed on old objects? | What can change? |
|---|---|
| Simplex participation alone | [No old promotion through rank four](docs/BLEND.md#unit). [First example at five](docs/RANK-SWITCH.md#five) |
| Separate simplex, intersection and vertex core levels | At $p\ge6$ [one input](docs/RANK-SWITCH.md#switch) reaches a [specified old record](docs/RANK-SWITCH.md#off). Deciding promotion is P-complete even given the old table |
| Additionally [all face tests at every rank](docs/RANK-SWITCH.md#freeze) | Promotion at six. Same specified hardness at $p\ge7$ |

[Static, parallel and online](docs/RANK-SWITCH.md#cost)　In the two hard ranges, static membership is P-complete and AC⁰ fails even for one update. OMv excludes amortized $O(N^{1/2-\epsilon})$ updates with a single final fixed-target query in $O(N^{1-\epsilon})$. The [two-point terminal](docs/RANK-SWITCH.md#scope) changes on its own. [Three simplices](#quiet) give the global lower bound.

[English proof](THEOREMS.md#rank-switch) · [中文证明](docs/RANK-SWITCH.md#result) · [Construction](scripts/rank_switch.py) · [Checks](scripts/check_rank_switch.py)

Lean 4 · [RelayJoin](Lean/Incidence/RelayJoin.lean) · [RelayBudget](Lean/Incidence/RelayBudget.lean) · [RelaySwitch](Lean/Incidence/RelaySwitch.lean) · [RelayFreeze](Lean/Incidence/RelayFreeze.lean)

<a name="blend"></a>

### Two supports on the same surviving records

**[Candidate theorems](docs/BLEND.md#result)**　In a simple $p$-uniform hypergraph let $J_T$ keep the largest record set where every record participates in one or more complete simplices and at least $T$ intersection triangles. Test either condition alone at threshold one in AC⁰. At $p=2$ they coincide. [Prior work](docs/PRIORITY.md#blend)

| Case | Consequence |
|---|---|
| $p\ge3$, fixed $T\ge1$ | [Static membership and promotion](docs/BLEND.md#cost) are P-complete even at bounded degree. OMv excludes amortized $O(N^{1/2-\epsilon})$ global updates |
| $p=3,4$, $T=1$, old simplex presence bits frozen | [No old promotion](docs/BLEND.md#unit). Only the inserted record can enter, exactly when it lies in a simplex. Its [online cost](docs/RIDGE-STREAM.md#lower) can still reach the conditional square-root bound |
| $p\ge3$, sufficiently large fixed $T$ | Hardness persists under [separate freezing](docs/BLEND.md#freeze) of all face rules and intersection levels, [one birth and no losses](docs/BLEND.md#backup) |

[Seven explicit encodings](docs/KEYED.md#model) → [Shared input switches](docs/BLEND.md#compiler) → [Two demands](docs/BLEND.md#ports) → [Unlabelled hypergraph](docs/BLEND.md#geometry)

[English proof](THEOREMS.md#blend) · [Scope and open cases](docs/BLEND.md#scope) · [Construction](scripts/blend.py) · [Checks](scripts/check_blend.py)

Lean 4 · [BlendUnit](Lean/Incidence/BlendUnit.lean) · [BlendCover](Lean/Incidence/BlendCover.lean) · [BlendPairs](Lean/Incidence/BlendPairs.lean) · [BlendFlow](Lean/Incidence/BlendFlow.lean) · [BlendFeedback](Lean/Incidence/BlendFeedback.lean) · [BlendScale](Lean/Incidence/BlendScale.lean) · [BlendFreeze](Lean/Incidence/BlendFreeze.lean)

<a name="tensor-batch"></a>

### How past maximal faces speed up later insertions

**[Candidate theorem](docs/TENSOR-BATCH.md#result)**　In a simple $p$-uniform hypergraph fix rank $p\ge3$, at most $K$ births per step and at most $d$ insertions per $(p-1)$-set after the preload. Allow losses. $N$ bounds points plus final records. With polynomial preprocessing and space, report every birth and any fixed raw extension count in deterministic worst-case time. [Priority review](docs/PRIORITY.md#tensor-batch)

| Rank | Update time and remaining gap |
|---|---|
| [Triples](docs/TENSOR-BATCH.md#triple) | $O(N^{0.6635})$. At $K=4$ the [OMv interval](docs/WINDOWS.md#single) for reporting, fourth-birth detection and six-point parity is $[1/3,0.6635]$ |
| [Higher ranks](docs/TENSOR-BATCH.md#higher) | $O(N^{5p/(5p+8)})$, with $O(N^{1/\sqrt{2}+\epsilon})$ at rank four. Compare the [direct search](docs/FORK.md#search) for smaller budgets |

**Proof idea**　The births of each insertion give a [constant number of Cartesian products](docs/TENSOR-BATCH.md#boxes) describing compatibility with future records. [Decode the weighted neighbors](docs/TENSOR-BATCH.md#decode) and [publish a block at a time](docs/TENSOR-BATCH.md#schedule). [The arithmetic step](docs/TENSOR-BATCH.md#product) uses preprints by [Chan et al.](https://arxiv.org/pdf/2611.06813#page=5) and [Uznański](https://arxiv.org/pdf/2610.10494#page=2).

[English proof](THEOREMS.md#tensor-batch) · [Formalized steps and open questions](docs/TENSOR-BATCH.md#scope) · [Reference code](scripts/tensor_batch.py) · [Checks](scripts/check_tensor_batch.py)

Lean 4 · [BatchBox](Lean/Incidence/BatchBox.lean) · [BatchWeight](Lean/Incidence/BatchWeight.lean) · [BatchTriangle](Lean/Incidence/BatchTriangle.lean) · [BatchProduct](Lean/Incidence/BatchProduct.lean) · [BatchCost](Lean/Incidence/BatchCost.lean)

<a name="windows"></a>

### Counting, reporting and one parity bit

**[Candidate theorem](docs/WINDOWS.md#result)**　Fix rank $p$, birth cap $K\ge3$ and insertion cap $d$ per $(p-1)$-set. Let $L=\min(p,K-1)$ and $c_i$ count $(p+i)$-faces through the insertion before peeling. [Priority review](docs/PRIORITY.md#windows)

| Input and output | Result |
|---|---|
| [Birth count](docs/WINDOWS.md#count) or [one bit](docs/WINDOWS.md#parity) $\left(\sum_{i=2}^L c_i\right)\bmod 2$ | Recover all birth identifiers with $O(\log(2N))$ [induced instances](docs/WINDOWS.md#trace) keeping $p,K,d$. Allow losses and changes of old levels |
| [Only the last order or threshold](docs/WINDOWS.md#single) | For triples and $K=4$, six-point parity, detecting a fourth birth and reporting all births have the same polynomial exponent under OMv. Extra scan $O(1+h)$ for longest birth $h$ |
| [Frozen lower bounds](docs/WINDOWS.md#cone) | At $K=3,d=1$, any fixed XOR of raw orders including one above one has exponent $1/p$ under OMv |
| [Explicit parallel input](docs/WINDOWS.md#parallel) | Birth vectors in AC⁰. Support parity outside AC⁰ even with a single birth and frozen old memberships |

[English proof](THEOREMS.md#windows) · [Seven input models](docs/WINDOWS.md#scope) · [Decoder](scripts/window_index.py) · [Checks](scripts/check_windows.py)

Lean 4 · [WindowTrace](Lean/Incidence/WindowTrace.lean) · [WindowDecode](Lean/Incidence/WindowDecode.lean) · [WindowParity](Lean/Incidence/WindowParity.lean) · [WindowCone](Lean/Incidence/WindowCone.lean) · [WindowBits](Lean/Incidence/WindowBits.lean)

<a name="couples"></a>

### One fixed graph for dynamic hypercliques

**[Candidate theorem](docs/COUPLES.md#result)**　Use each possible insertion as a vertex. Two vertices are adjacent when every other required record in their union is preloaded. Fix rank $p$, birth budget $K$ and insertion cap $d$ per $(p-1)$-set. [Priority assessment](docs/PRIORITY.md#couples)

| Readout | Cost or limitation |
|---|---|
| [Earlier active neighbors](docs/COUPLES.md#graph) | Equivalent to birth identifiers with constant overhead for $p=3,d=1$. Explicit prefix bits in AC⁰ |
| [Disjoint neighbors](docs/COUPLES.md#repair) and [their count](docs/COUPLES.md#degree) | Recover identifiers from the list and $c_p$ from the degree, or conversely, within $O(1+\min(m,h^{p-2}))$ extra work |
| [Matching condition](docs/COUPLES.md#filter) | For $p=3,K=4,d=1$, $O(N^{1/3}\log N)$ worst-case time. Even counting has exponent at least $1/3$ under OMv on [frozen hosts](docs/COUPLES.md#ice) |
| [Fixed OR buckets](docs/COUPLES.md#load) | [Some instances](docs/COUPLES.md#random) in this class require $\Theta(N^{2/3}/\log N)$ bucket accesses. This bound is unconditional and specific to that model |

Here $m$ counts prior edits, $h$ is the longest birth and $N$ bounds points plus final records. The unrestricted triple exponent remains open. [English proof](THEOREMS.md#couples) · [Construction](docs/COUPLES.md#host) · [Scope](docs/COUPLES.md#scope) · [Index](scripts/couple_index.py) · [Host](scripts/couple_host.py) · [Checks](scripts/check_couples.py)

Lean 4 · [CoupleGraph](Lean/Incidence/CoupleGraph.lean) · [CoupleDecode](Lean/Incidence/CoupleDecode.lean) · [CoupleRepair](Lean/Incidence/CoupleRepair.lean) · [CoupleTrace](Lean/Incidence/CoupleTrace.lean) · [CoupleBatch](Lean/Incidence/CoupleBatch.lean) · [CoupleHost](Lean/Incidence/CoupleHost.lean) · [CoupleIce](Lean/Incidence/CoupleIce.lean) · [CoupleLoad](Lean/Incidence/CoupleLoad.lean)

<a name="sections"></a>

### From raw support to maximal solutions

**[Candidate theorem](docs/SECTIONS.md#result)**　Insert one $p$-set $E$ per step. Let $B\le K$ count new maximal faces and $c_i$ count all $(p+i)$-point faces containing $E$ before peeling. Fix $p\ge2,K\ge3$ and, for online bounds, an insertion cap $d$ per $(p-1)$-set. [Prior work and exclusions](docs/PRIORITY.md#sections)

| Information available | What it determines |
|---|---|
| [Only the current sets of extension points](docs/SECTIONS.md#rank) | Exact worst-case order $\min(p,K)$ for AC⁰ reconstruction, even with [no losses](docs/SECTIONS.md#pair) and [all old ranks frozen](docs/SECTIONS.md#ice) |
| [One weighted extension sum](docs/SECTIONS.md#score) and access to current records | Orders through $\min(p,K-1)$ suffice for all birth identifiers in constant extra time after polynomial preprocessing |
| [Unweighted counts](docs/SECTIONS.md#switch) | For $K=p+1,d=1$, convert $B$ and $c_p$ in either direction with $O(1+\min(m,h^{p-2}))$ extra work per insertion |

Here $m$ counts prior insertions and $h$ is the longest current birth. [An overlap bound](docs/SECTIONS.md#cells) yields a tight conditional exponent at link width two. The general rank-three case remains open. [English proof](THEOREMS.md#sections) · [Scope](docs/SECTIONS.md#scope) · [Index](scripts/section_index.py) · [Construction](scripts/section_host.py) · [Checks](scripts/check_sections.py)

Lean 4 · [SectionRead](Lean/Incidence/SectionRead.lean) · [SectionRank](Lean/Incidence/SectionRank.lean) · [SectionCode](Lean/Incidence/SectionCode.lean) · [SectionCell](Lean/Incidence/SectionCell.lean) · [SectionSwitch](Lean/Incidence/SectionSwitch.lean) · [SectionBoundary](Lean/Incidence/SectionBoundary.lean) · [SectionIce](Lean/Incidence/SectionIce.lean)

<a name="fork"></a>

### Two new maximal faces versus three

**[Candidate theorem](docs/FORK.md#result)**　Insert one $p$-set at a time, $p\ge2$. Fix $p$, the birth budget $K$ and the number $d$ of edits allowed per $(p-1)$-set. The initial graph is unrestricted. [Literature comparison](docs/PRIORITY.md#fork)

| Question | Result after polynomial preprocessing |
|---|---|
| [How much history fits in a face?](docs/FORK.md#capacity) | $O_{p,K}(d^p)$ edits, tight in the power of $d$ even for one birth per step |
| [What can two identifiers tell us?](docs/FORK.md#seed) | For $K\le2$, recover both sets as identifiers, their lengths and overlap in worst-case $O(1)$. Listing points costs extra. |
| [How hard is a third birth?](docs/FORK.md#search) | For $K=3$, worst-case $O(1+\min(m,h))$ for $m$ prior edits and longest birth $h$. [OMv excludes](docs/FORK.md#cost) amortized $O(N^{1/p-\epsilon})$ even for the bit $B>2$. |

The [matrix graph](docs/FORK.md#bridge) has $d=1$ and no losses. [Freezing](docs/FORK.md#freeze) and [lifting to rank $p$](docs/FORK.md#lift) preserve old face membership for every common monotone extension rule at each rank. $N$ bounds points plus records. [English proof](THEOREMS.md#fork) · [Seven models, parallel circuits and open cases](docs/FORK.md#scope) · [Index](scripts/fork_index.py) · [Graph generator](scripts/fork_host.py) · [Tests](scripts/check_fork.py)

Lean 4 · [ForkCover](Lean/Incidence/ForkCover.lean) · [ForkBound](Lean/Incidence/ForkBound.lean) · [ForkSeed](Lean/Incidence/ForkSeed.lean) · [ForkMask](Lean/Incidence/ForkMask.lean) · [ForkBridge](Lean/Incidence/ForkBridge.lean) · [ForkLayer](Lean/Incidence/ForkLayer.lean) · [ForkCone](Lean/Incidence/ForkCone.lean)

<a name="ridge-stream"></a>

### One new facet, three online readouts

**[Candidate classification](docs/RIDGE-STREAM.md#result)**　Insert rank-$p$ records for fixed $p\ge2$. Each insertion creates one maximal face of size at most $p+1$ with zero losses. The lower bound holds even when [old membership bits at every face rank](docs/RIDGE-STREAM.md#freeze) stay frozen. Let $N$ bound vertices plus records, $m\le N$ bound operations after polynomial preprocessing, and $d$ bound the number of insertions sharing any fixed $p-1$ points. [Related work](docs/PRIORITY.md#ridge-stream)

$$
z=\min\{m,d,(N^{p-1}/m^{p-2})^{1/p}\}.
$$

| [Readout](docs/RIDGE-STREAM.md#read) | Cost from the first online operation |
|---|---|
| [Birth length or the new simplex Truss level](docs/RIDGE-STREAM.md#join) | $O_p(mz)$ total, even without the length cap |
| [Exact participation increase at a requested point](docs/RIDGE-STREAM.md#host) | $O_p(mz)$ total, even without the length cap when $d=m$ |
| [Did participation increase?](docs/RIDGE-STREAM.md#read) | Worst-case constant per operation under the length cap |

[OMv excludes](docs/RIDGE-STREAM.md#lower) $O(mz/N^\epsilon)$ in the first two rows at fixed polynomial scales. For $p=3$ and $d=m$, average cost reaches $N^{1/2}$ at $m=\sqrt N$ and falls to $N^{1/3}$ at $m=N$, up to polynomial exponents. [Model restrictions](docs/RIDGE-STREAM.md#models) · [English proof](THEOREMS.md#ridge-stream) · [Prior work](docs/PRIORITY.md#ridge-stream) · [Audit scope](docs/RIDGE-STREAM.md#scope)

Lean 4 · [RidgeRead](Lean/Incidence/RidgeRead.lean) · [RidgeJoin](Lean/Incidence/RidgeJoin.lean) · [RidgeLevel](Lean/Incidence/RidgeLevel.lean) · [RidgeMatrix](Lean/Incidence/RidgeMatrix.lean) · [RidgeCost](Lean/Incidence/RidgeCost.lean) · [RidgeWindow](Lean/Incidence/RidgeWindow.lean) · [Indexes and hosts](scripts/ridge_index.py) · [Tests](scripts/check_ridge_index.py)

<a name="sparse-stream"></a>

### What can earlier edits tell us about a new maximal face?

**[One history bound for seven graph types](docs/SPARSE-STREAM.md#history)**　Insert one rank-$p$ record per step, at most $\Delta$ per point and at most $K$ births per step. A current face contains at most $(p\Delta)^2(1+\lfloor\log_p K\rfloor)$ of these edits. For fixed parameters, [a precomputed index](docs/SPARSE-STREAM.md#index) reports changes in time linear in the total length of births plus one in six dense face models. No peer is supplied.

**[Bipartite exception](docs/SPARSE-STREAM.md#result)**　Count maximal rectangles with empty shores allowed. Assume $L=0$ losses and every bicore with both thresholds at least two frozen. This [forces $\Delta\le2$](docs/SPARSE-STREAM.md#stars). The lower bounds also [freeze all old Bitruss levels](docs/SPARSE-STREAM.md#hosts). Let $B$ count births in a step and $U,Q$ denote amortized update and worst-case read time. Local queries ask about the increase since preload and require no immediate report.

| Interface | [Upper bounds](docs/SPARSE-STREAM.md#trade) | [Limits under OMv](docs/SPARSE-STREAM.md#lower) |
|---|---|---|
| [Immediate birth count](docs/SPARSE-STREAM.md#stars) | Constant for $K\le2$, $O(\sqrt N)$ otherwise | Even $B>2$ rules out $O(N^{1/2-\epsilon})$ at $K=3$ |
| [Local sign, or exact increase at $K\le3$](docs/SPARSE-STREAM.md#trade) | $U=O(\lceil N/t\rceil),Q=O(t)$ for $1\le t\le N$ | Exponents satisfy $u+q\ge1$ |
| [Exact increase at $K\ge4$](docs/SPARSE-STREAM.md#hosts) | Same through $t=\lceil\sqrt N\rceil$, plus $(1,N)$ | Also $u\ge1/2$ or $q\ge1$, even with one final read of a fixed point |

$N$ counts vertices and records. The exponent pairs refer to polynomial bounds on $U,Q$ after polynomial preprocessing. [English proof](THEOREMS.md#sparse-stream) · [Prior work](docs/PRIORITY.md#sparse-stream) · [Audit scope](docs/SPARSE-STREAM.md#scope)

Lean 4 · [SparseHistory](Lean/Incidence/SparseHistory.lean) · [SparseMask](Lean/Incidence/SparseMask.lean) · [SparseStars](Lean/Incidence/SparseStars.lean) · [SparseMiddle](Lean/Incidence/SparseMiddle.lean) · [SparseIce](Lean/Incidence/SparseIce.lean) · [SparseMatrix](Lean/Incidence/SparseMatrix.lean) · [SparseBudget](Lean/Incidence/SparseBudget.lean) · [Index](scripts/sparse_stream.py) · [Hosts](scripts/sparse_hosts.py) · [Tests](scripts/check_sparse_stream.py)

<a name="contact-filters"></a>

### Can the total truss level hide a hard subproblem?

Take three pairwise intersecting hyperedges with no common point. Sort the three intersection sizes as $(a,b,c)$. Select the shapes to count, then peel by that support. Each auxiliary edge may touch at most one original point.

**[Exact criterion](docs/CONTACT-FILTERS.md#result)**　A fixed augmentation with $O_p(n)$ total points can freeze every old level through arbitrary insertions exactly when a shape of minimum $a+b+c$ among those counted has $a=b=1$. The [obstruction](docs/CONTACT-FILTERS.md#limit) starts with one record. The [construction](docs/CONTACT-FILTERS.md#build) gives one [deletion order](docs/CONTACT-FILTERS.md#count) for all passing choices.

| What is counted? | What follows? |
|---|---|
| [All shapes](docs/CONTACT-FILTERS.md#rows) | The conditional $N^{1/p}$ exponent for local maximal-face counts survives even when intersection trusses and every face rank freeze together. |
| [Only $(1,2,2)$ at rank four](docs/CONTACT-FILTERS.md#sparse) | This shape still simulates ordinary graph truss peeling while every other exact shape and the aggregate level stay frozen. |
| [Any single shape with $b\ge2$](docs/CONTACT-FILTERS.md#hard) | At fixed support at least two, static membership and one-step promotion are P-complete. OMv excludes amortized $O(N^{1/2-\epsilon})$ global promotion updates. |

[English proof](THEOREMS.md#contact-filters) · [Prior work](docs/PRIORITY.md#contact-filters) · [Audit scope](docs/CONTACT-FILTERS.md#scope)

Lean 4 · [ContactTest](Lean/Incidence/ContactTest.lean) · [ContactGeometry](Lean/Incidence/ContactGeometry.lean) · [ContactScale](Lean/Incidence/ContactScale.lean) · [ContactBudget](Lean/Incidence/ContactBudget.lean) · [ContactPeel](Lean/Incidence/ContactPeel.lean) · [ContactLift](Lean/Incidence/ContactLift.lean) · [ContactPacking](Lean/Incidence/ContactPacking.lean) · [Counts](scripts/contact_filters.py) · [Tests](scripts/check_contact_filters.py)

<a name="facet-rows"></a>

### What can one new maximal solution encode?

Suppose the global count goes up by exactly one on each insertion. Which vertices gained a solution? An arbitrary row of a Boolean matrix can answer that question, even when every old Core, Truss and higher-rank label stays fixed. The [construction](docs/FACET-ROWS.md#freeze) uses two missing transversals per row and works at any fixed record rank $p\ge2$.

| Task | Result |
|---|---|
| [Static and parallel](docs/FACET-ROWS.md#upper) | One edit with a fixed birth budget gives the complete change lists or overflow in AC⁰ on explicit relations. |
| [Online reporting](docs/FACET-ROWS.md#upper) | With one supplied post-edit peer and at most $K$ births, write all births and losses in time linear in the point names emitted. Solution length may grow. |
| [Online query at any point](docs/FACET-ROWS.md#cost) | Constant time to read net growth with $O_{p,K}(N^{1/p})$ updates. Even with one birth and zero losses, OMv rules out amortized $O(N^{1/p-\epsilon})$ for update plus query. |
| [Biclique exception](docs/FACET-ROWS.md#rectangle) | A same-shore peer forces at least one distinct loss per birth. Without peers, two births suffice for the lower bound with all Bitruss levels frozen and every core with both quotas at least two unchanged. |

$N$ counts points and records. The online index uses polynomial preprocessing for fixed $p,K$. [Seven models](docs/FACET-ROWS.md#models) · [中文证明](docs/FACET-ROWS.md#result) · [English proof](THEOREMS.md#facet-rows) · [Prior work](docs/PRIORITY.md#facet-rows) · [Audit scope](docs/FACET-ROWS.md#scope)

Lean 4 · [FacetDebt](Lean/Incidence/FacetDebt.lean) · [FacetGate](Lean/Incidence/FacetGate.lean) · [FacetBlocks](Lean/Incidence/FacetBlocks.lean) · [FacetFreeze](Lean/Incidence/FacetFreeze.lean) · [FacetPeer](Lean/Incidence/FacetPeer.lean) · [Index](scripts/facet_rows.py) · [Tests](scripts/check_facet_rows.py)

<a name="tree-probes"></a>

### When do Core, Truss and Clique answer the same question?

Take a preloaded rooted tree of height $L-3$. Mark a point by one edge insertion on an ordinary graph with one post-insertion peer. Has anyone in the subtree of $v$ been marked, including $v$ itself? [All three tests](docs/TREE-PROBES.md#graph) return that bit on the same graph.

| Structure | Read at $v$ |
|---|---|
| [Core](docs/TREE-PROBES.md#graph) | Is $v$ in the $(L+3)$-core? |
| [Truss](docs/TREE-PROBES.md#graph) | Does edge $zv$ survive at triangle support two? |
| [Clique](docs/TREE-PROBES.md#graph) | Does $o_v$ occur in more maximal cliques than at initialization? |

Every insertion creates two maximal cliques and destroys none. Two extra vertices per group freeze all old labels while preserving the clique test. [A separate construction](docs/TREE-PROBES.md#rows) even allows a single birth to record any row of a public matrix. The total count increments by one, yet testing growth at an arbitrary vertex has an amortized $\Omega(\log N/\log\log N)$ obstruction on update plus query, even with adaptive reads.

**What if the query must choose all addresses before reading?** On a perfect binary tree, for fixed $q$ nonadaptive query probes the optimal update cost is $\Theta_q(H^{1/q})$ with $H=\log N/\log\log N$. [The index](docs/TREE-PROBES.md#upper) stores the first path entering each block. [The lower bound](docs/TREE-PROBES.md#lower) allows adaptive updates and a public clock. The optimal sum is $\Theta(\log\log N)$. For ordinary 2-core and bipartite $(2,2)$-core, two peers are necessary and sufficient for constant-time membership in this model. The one-peer **adaptive** question remains open.

[Model](docs/TREE-PROBES.md#result) · [English proof](THEOREMS.md#tree-probes) · [Prior work](docs/PRIORITY.md#tree-probes) · [Audit scope](docs/TREE-PROBES.md#scope)

Lean 4 · [ProbeRanks](Lean/Incidence/ProbeRanks.lean) · [ProbeCount](Lean/Incidence/ProbeCount.lean) · [ProbeBlocks](Lean/Incidence/ProbeBlocks.lean) · [ProbeFaces](Lean/Incidence/ProbeFaces.lean) · [ProbeRows](Lean/Incidence/ProbeRows.lean) · [Index](scripts/tree_probes.py) · [Graphs](scripts/three_readouts.py) · [Tests](scripts/check_tree_probes.py)

<a name="mixed-ports"></a>

### Which components can make an insertion hard?

[Paired ports](docs/MIXED-PORTS.md#cover) encode both ends of a record, including zero reverse demand. Draw $a\to b$ when type $a$ needs live neighbours of type $b$. For each strongly connected component $S$, [compute its static class and global cut](docs/MIXED-PORTS.md#blocks) $(K_S,g_S)$. Let $w_S$ be its largest request including exits and $d_S$ the largest request anywhere it can reach, including itself. A source pair has two types and no arrow entering from outside.

| Question | Take the hardest $K_S$ among these components |
|---|---|
| [Static membership](docs/MIXED-PORTS.md#result) | All |
| [Raw global promotion](docs/MIXED-PORTS.md#parallel) | Outside source pairs or $t<w_S$ |
| [Raw designated promotion](docs/MIXED-PORTS.md#parallel) | Outside source pairs or $t<d_S$ |
| [Global with old bits](docs/MIXED-PORTS.md#switch) | $t<g_S$ |
| [Designated with old bits](docs/MIXED-PORTS.md#parallel) | $t<d_S$ |

Use AC⁰, L, NL, P in order, default AC⁰. After one insertion the marked endpoint has $t$ other same-type peers with identical labelled neighbourhoods, with one name supplied if positive. **Example.** Two types each need two of the other. One also reads a third type once, which needs five of a fourth. With two peers, detecting any promotion is in AC⁰ while testing a particular point is L-complete, even with old bits.

After preprocessing, [global reporting on negative histories](docs/MIXED-PORTS.md#blocks) has constant worst-case time exactly at $t\ge\max_S g_S$. [Membership on arbitrary histories](docs/MIXED-PORTS.md#online) has a separate rule. **Open for adaptive reads.** One peer for a source pair with quotas $(2,2)$ and exits of at most one reduces both ways to [subtree occupancy under permanent marks](docs/MIXED-PORTS.md#pair). The [spanning forest criterion](https://arxiv.org/pdf/2509.13584#page=39) is prior work.

[Role-labelled Truss and clique enumeration](docs/MIXED-PORTS.md#scope) · [English proof](THEOREMS.md#mixed-ports) · [Prior work](docs/PRIORITY.md#mixed-ports)

Lean 4 · [MixedCover](Lean/Incidence/MixedCover.lean) · [MixedBlock](Lean/Incidence/MixedBlock.lean) · [MixedReach](Lean/Incidence/MixedReach.lean) · [MixedHull](Lean/Incidence/MixedHull.lean) · [Classifier](scripts/mixed_ports.py) · [Switches](scripts/mixed_wires.py) · [Tree index](scripts/two_core_stream.py) · [Tests](scripts/check_mixed_ports.py)

<a name="type-kernel"></a>

### How far can one incidence graph take us?

Use a connected simple type graph with at least three types. A live $a$ point needs $k_{ab}>0$ live neighbours of each adjacent type $b$. Repeatedly delete types whose remaining row sum is below two. Call the remainder $C$. A tight remainder has every row sum equal to two. Let $M$ be the original maximum. For a remaining edge or star subtract one in each leaf-to-centre direction within $C$, then take the maximum of the **entire** adjusted table to obtain $D$.

| Remainder | Static membership | Global $g$ | Member |
|---|---|---|---|
| [Empty](docs/TYPE-KERNEL.md#half) | AC⁰ | $\min_r g_r$ | $M$ |
| [Edge](docs/TYPE-KERNEL.md#upper) | L-complete if tight, P-complete otherwise | $D$ | $M$ |
| [Star with at least two edges](docs/TYPE-KERNEL.md#wires) | NL-complete if tight, P-complete otherwise | $D$ | $M$ |
| [Other nonempty](docs/TYPE-KERNEL.md#trim) | NL-complete if tight, P-complete otherwise | $M$ | $M$ |

For an empty remainder, [minimize over legal roots](docs/TYPE-KERNEL.md#result). The formula combines the largest demand below the root, the half threshold and competition between two children that have children of their own. The cuts count other same-type peers with identical neighbourhoods after one edge insertion. Supply one name for a positive promise. [Global reporting and membership](docs/TYPE-KERNEL.md#lower) charge all-negative and arbitrary histories respectively after preprocessing. The static column covers raw single edits. With old bits each test enters AC⁰ at its cut and retains the static classification below it.

**Four-type example.** On $A-B-C-D$, let $B$ need six $A$ neighbours and three $C$ neighbours. All other demands are one. Static membership is in AC⁰. One peer suffices for global reporting and six are necessary for arbitrary membership. Attach a new leaf to $A$ with demand one in both directions. The global cut rises to three while the other two entries stay fixed. [Calculation](docs/TYPE-KERNEL.md#result)

[One clique representation and exact birth enumeration](docs/TYPE-KERNEL.md#clique) · [English proof](THEOREMS.md#type-kernel) · [Prior work](docs/PRIORITY.md#type-kernel) · [Scope](docs/TYPE-KERNEL.md#scope)

[Lean projection](Lean/Incidence/KernelPeel.lean) · [Root test](Lean/Incidence/KernelCut.lean) · [Row admission](Lean/Incidence/KernelEntry.lean) · [Two-sided gates](Lean/Incidence/KernelGate.lean) · [Classifier](scripts/type_kernel.py) · [Circuits](scripts/kernel_wires.py) · [Tests](scripts/check_type_kernel.py)

<a name="star-quotas"></a>

### How can a static AC⁰ problem have two different online thresholds?

A named hyperedge needs $a_i$ vertices of each colour. A colour-$i$ vertex needs $b_i$ hyperedges. Insert one incidence. The [type graph is a star](docs/STAR-QUOTAS.md#result) with at least two colours. Put $H=\{i:b_i\ge2\}$, $A=\max a_i$, $B=\max b_i$ and $c=\max_{i\notin H}a_i$ (zero if empty).

| Template | Static membership | Global $g$ | Member $m$ |
|---|---|---|---|
| $H=\varnothing$ | [AC⁰](docs/STAR-QUOTAS.md#projection) | $0$ | $A$ |
| $H=\{h\},a_h=1$ | [AC⁰](docs/STAR-QUOTAS.md#half) | $\max(c,\lfloor B/2\rfloor)$ | $\max(A,B)$ |
| $H=\{h\},a_h\ge2$ | [L-complete at $(2,2)$, else P-complete](docs/STAR-QUOTAS.md#parallel) | $\max(c,a_h-1,B-1)$ | $\max(A,B)$ |
| $\lvert H\rvert\ge2$ | [NL-complete for two heavy colours both $(1,2)$, else P-complete](docs/STAR-QUOTAS.md#parallel) | $\max(A,B-1)$ | $\max(A,B)$ |

Mark either endpoint of the inserted incidence. Each cut gives the minimum number of other vertices of the same type with identical neighbourhoods after insertion needed to guarantee constant time. Supply one representative name when the promise is positive. [Global promotion](docs/STAR-QUOTAS.md#upper) charges all-negative histories after preprocessing. [Membership](docs/STAR-QUOTAS.md#lower) charges all histories. [One graph for all participating names and constant-delay births](docs/STAR-QUOTAS.md#clique) in the first two rows · [English proof](THEOREMS.md#star-quotas) · [Prior work](docs/PRIORITY.md#star-quotas)

[Lean projection](Lean/Incidence/StarLayers.lean) · [One edit](Lean/Incidence/StarEdit.lean) · [Half threshold](Lean/Incidence/StarCache.lean) · [Lists](Lean/Incidence/StarTrace.lean) · [Index](scripts/star_quotas.py) · [Tests](scripts/check_star_quotas.py) · [Scope](docs/STAR-QUOTAS.md#scope)

<a name="port-states"></a>

### Four cases for one graph of remaining demands

A record uses port $i$ at one end and $\bar i$ at the other. Each port requires its own number of distinct live neighbours. After arrival through $i$, a request on $\bar i$ can count the parent once. [Draw the remaining demands](docs/PORT-STATES.md#result) as weighted arrows between ports. A turn uses a different port. In cyclic strongly connected components, count only internal slots. Take the first applicable row.

| Class | Static membership and both promotion questions after one insertion |
|---|---|
| P-complete | [Some state needs at least two internal slots](docs/PORT-STATES.md#gates) |
| NL-complete | [An internal turn exists](docs/PORT-STATES.md#upper) |
| L-complete | [A cycle remains, with returns only](docs/PORT-STATES.md#upper) |
| AC⁰ | [No cycle. Fixed-size clique tests suffice exactly here](docs/PORT-STATES.md#clique) |

One [three-type path](docs/PORT-STATES.md#example) realizes AC⁰, NL and P as a single quota rises. The table allows correct old bits and imposes no peer promise. [Online bounds](docs/PORT-STATES.md#online) distinguish starting empty from timing after preprocessing. [Typed triangles, butterflies and hyperedges](docs/PORT-STATES.md#transfer) · [English proof](THEOREMS.md#port-states) · [Review](docs/PRIORITY.md#port-states)

[Lean messages](Lean/Incidence/PortMessages.lean) · [Depth](Lean/Incidence/PortDepth.lean) · [Components](Lean/Incidence/PortShape.lean) · [Position tree](Lean/Incidence/PortWitness.lean) · [Classifier](scripts/port_states.py) · [Checks](scripts/check_port_states.py) · [Scope](docs/PORT-STATES.md#scope)

<a name="mutual"></a>

### Which cycles matter when one edge supports both ends?

Fix a connected simple graph of types. Each vertex needs one live neighbour of each required type. Complete unconstrained pairs of different types. Read [Core vertices and typed triangle spokes](docs/MUTUAL.md#result) or participation in cliques using all types. On trees these answers agree. On any cyclic template one edge can create [order $n^{h-2}$ full cliques from zero](docs/MUTUAL.md#gap) on $h$ types with all survival bits frozen.

| Type graph | Parallel survival | Online global cut | Online member cut |
|---|---|---|---|
| Vertex or edge | [AC⁰](docs/MUTUAL.md#walk) | 0 | 0 |
| Star with ≥2 leaves | [AC⁰](docs/MUTUAL.md#walk) | 0 | 1 |
| Other tree | [AC⁰](docs/MUTUAL.md#walk) | 1 | 1 |
| One independent cycle | [NL-complete](docs/MUTUAL.md#gates) | 1 | 1 |
| ≥2 independent cycles | [P-complete](docs/MUTUAL.md#gates) | 1 | 1 |

The parallel column covers static membership and both promotion questions without old answers. Full-clique participation stays in AC⁰. Each cut is the **minimum number of peers for constant time**. A peer shares the marked endpoint’s type and post-insertion open neighbourhood. Supply one name when the promise is positive. [Online proof](docs/MUTUAL.md#online) charges all-negative histories for global promotion and all histories for membership after preprocessing. [English proof](THEOREMS.md#mutual) · [Prior work](docs/PRIORITY.md#mutual)

For example, take two triangles sharing a type. Keep live vertices that can reach a left triangle along required edges. This [strict intermediate test](THEOREMS.md#mutual) has the same online cuts.

[Lean messages and trees](Lean/Incidence/MutualSupport.lean) · [Copies](Lean/Incidence/MutualEdit.lean) · [Frozen witness](Lean/Incidence/MutualGap.lean) · [Matrix](Lean/Incidence/MutualMatrix.lean) · [Algorithms](scripts/mutual_support.py) · [Tests](scripts/check_mutual_support.py) · [Scope](docs/MUTUAL.md#scope)

<a name="quota-flow"></a>

### How many peers suffice for each task?

Draw $a\to b$ if type $a$ requires $k_{ab}>0$ live outgoing neighbours of type $b$. Only the tail receives support. Insert one arc. Count other same-type vertices matching the marked endpoint’s incoming and outgoing stars after insertion. For each row below take the **largest outgoing quota** over the indicated types, including arrows leaving that set.

| Exact threshold | Types to inspect | Task |
|---|---|---|
| $g$ | On a directed cycle | [Global promotion with old bits in AC⁰](docs/QUOTA-FLOW.md#upper) and [constant-time global reporting](docs/QUOTA-FLOW.md#online) on all-negative histories |
| $d$ | Reachable from a cycle | [Designated promotion with old bits in AC⁰](docs/QUOTA-FLOW.md#circuit) |
| $m$ | With positive indegree | [Constant-time membership on all histories](docs/QUOTA-FLOW.md#forest) |

Any positive $g\le d\le m$ occurs on [six types](docs/QUOTA-FLOW.md#example). Below the cuts, [branching distinguishes NL and P completeness](docs/QUOTA-FLOW.md#result), and [two matrix reductions](docs/QUOTA-FLOW.md#lower) give unconditional online lower bounds. [English proof](THEOREMS.md#quota-flow)

[One-way Core, marked triangles and butterflies](docs/QUOTA-FLOW.md#ports) share this classification under the stated encoding. The untyped graph and its maximal solutions remain frozen. [Prior work and limits](docs/PRIORITY.md#quota-flow)

[Lean paths](Lean/Incidence/QuotaCuts.lean) · [One edit](Lean/Incidence/QuotaUpdate.lean) · [Forest](Lean/Incidence/QuotaForest.lean) · [Gates](Lean/Incidence/QuotaGate.lean) · [Projection](Lean/Incidence/QuotaPorts.lean) · [Algorithms](scripts/quota_flow.py) · [Tests](scripts/check_quota_flow.py) · [Formal scope](docs/QUOTA-FLOW.md#scope)

<a name="peer-layers"></a>

### Can a constant-depth update still be expensive online?

**Yes.** For $p=1,q=5$, one other peer suffices to recover all new membership bits in parallel. Even four peers cannot guarantee constant time for online membership. A peer has the same typed star after the edit. One pair gains a second type, so the untyped graph stays frozen.

[One fixed event-counting table for each $1\le p\le q$](docs/PEER-LAYERS.md#family) · [Full statement](docs/PEER-LAYERS.md#result) · [English proof](THEOREMS.md#peer-layers)

| Other peers | Both promotion bits with old membership | Online global and membership | Evidence |
|---|---|---|---|
| $t<p$ | P-complete, outside AC⁰ | $\Omega(\log N/\log\log N)$ | [Parity projection](docs/PEER-LAYERS.md#parallel) |
| $p\le t<q$ | AC⁰ | $\Omega(\log N/\log\log N)$ | [Layers](docs/PEER-LAYERS.md#graph) · [Three-part matrix](docs/PEER-LAYERS.md#matrix) |
| $q\le t$ | AC⁰ | $O(1)$ | [Copying](docs/TWIN-STREAM.md#copy) · [Cost](docs/PEER-LAYERS.md#cost) |

Static membership and both raw promotion bits remain P-complete. Online lower bounds are amortized, global on all-negative histories and membership on arbitrary histories. The total is redundant here. [When the bounds must coincide](docs/PEER-LAYERS.md#bound) · [Comparison with dynamic queries](docs/PRIORITY.md#peer-layers)

[Lean dependencies](Lean/Incidence/PeerSupport.lean) · [Layers](Lean/Incidence/PeerLayers.lean) · [Quotas](Lean/Incidence/PeerQuota.lean) · [Matrix](Lean/Incidence/PeerMatrix.lean) · [Generator and algorithm](scripts/peer_layers.py) · [Tests](scripts/check_peer_layers.py) · [Formal scope](docs/PEER-LAYERS.md#scope)

<a name="total-quota"></a>

### When do two triangles count only once?

A balanced and an unbalanced triangle can share a third vertex. Require $k$ of each and a total of $2k$. Counting events needs **$k$ other peers** for constant time. Counting third vertices needs **$2k$**. Peers have identical typed stars after adding a second type to a pair. The untyped graph stays frozen.

For positive role quotas with maximum $M$, sum $K$ and total $T>M$, let every event pay exactly one role at each receiver. [Model and theorem](docs/TOTAL-QUOTA.md#result) · [English proof](THEOREMS.md#total-quota)

| Total key | Exact peer threshold | Proof |
|---|---|---|
| Third vertex | $T$ | [Replacement](docs/TOTAL-QUOTA.md#upper) · [Vertex switch](docs/TOTAL-QUOTA.md#point) |
| Event triple | $M+\max(0,T-K)$ | [Event switch](docs/TOTAL-QUOTA.md#event) · [Redundant case](docs/ROLE-PRODUCT.md#result) |

Static membership and raw promotion are P-complete. With old bits both promotion tests are in AC⁰ at the threshold and above. Below it both are P-complete except for the global bit in the redundant unit XOR case. [Online bounds](docs/TOTAL-QUOTA.md#online) time global updates on all-negative histories and membership on all histories.

[Overlapping roles and minimal bags](docs/TOTAL-QUOTA.md#cap) · [Core, Truss and Clique](docs/INCIDENCE.md#exterior) · [Lean clipping and exterior stability](Lean/Incidence/RecipeCap.lean) · [Arithmetic](Lean/Incidence/TotalBand.lean) · [Dependencies](Lean/Incidence/TotalBridge.lean) · [Generator](scripts/total_quota.py) · [Checks](scripts/check_total_quota.py) · [Written reduction and formal scope](docs/TOTAL-QUOTA.md#scope)

**What was known?** [SynCore](https://www.vldb.org/pvldb/vol18/p1412-gao.pdf#page=3) combines local and global degree requirements. [Threshold queries](https://chercheurs.lille.inria.fr/staworko/papers/staworko-vldb22.pdf#page=6) already use bounded counts. The candidate concerns the two exact thresholds under a fixed graph. [Evidence and open priority checks](docs/PRIORITY.md#total-quota)

<a name="cover-family"></a>

### Can a single old record encode the answer?

**Yes, even with any fixed number of matching peers.** Add a second type on an existing pair. A triangle may fill several roles at each receiver but must miss at least one on the nonempty productive alphabet. For any positive quotas, static membership and both raw promotion questions are P-complete. Only the specified old probe can change. [Model](docs/COVER-FAMILY.md#result) · [Single-probe proof](docs/COVER-FAMILY.md#probe) · [English proof](THEOREMS.md#cover-family)

For a common quota $H$, count opposite vertices or event triples. Both online thresholds are $H$ other peers. Global timing covers all-negative histories and membership timing covers arbitrary histories. With correct old bits, the following bounds hold.

| Post-edit case | Any old promotion | Designated promotion | Proof |
|---|---|---|---|
| $t\ge H$ peers | AC⁰ | AC⁰ | [Exchange and online bounds](docs/COVER-FAMILY.md#online) |
| $t<H$, unit matching case | AC⁰ | P-complete | [Matching test](docs/COVER-FAMILY.md#matching) · [Local decision](docs/COVER-FAMILY.md#star) |
| $t<H$, all others | P-complete | P-complete | [Switch construction](docs/COVER-FAMILY.md#switch) · [Exhaustion](docs/COVER-FAMILY.md#exhaust) |

**Example.** With three colours, requiring any two can allow a constant-depth global test. Requiring all three can encode circuit evaluation on the same type graph. After merging identical rows, check whether every maximal set that fails a demand is a matching. [What may be new?](docs/PRIORITY.md#cover-family)

[Lean projection](Lean/Incidence/CoverProbe.lean) · [Padding](Lean/Incidence/CoverPad.lean) · [Common family](Lean/Incidence/CoverFamily.lean) · [Matching](Lean/Incidence/CoverMatching.lean) · [Star test](Lean/Incidence/CoverStar.lean) · [Written reductions and limits](docs/COVER-FAMILY.md#scope) · [Generator](scripts/cover_family.py) · [Checks](scripts/check_cover_family.py)

<a name="role-product"></a>

### When does global detection have a simpler test?

**Candidate theorem.** Add a second type to an existing pair. Every triangle can pay at most one role per receiver, and every role has a positive quota. With at least two roles and a nonempty productive alphabet, static membership is P-complete. With vertex or event keys both online interfaces need exactly **the maximum quota $H$** other peers for constant time. Global timing covers all-negative histories and membership timing covers arbitrary histories. The table gives one-step results with correct old bits. [Model and label criterion $F$](docs/ROLE-PRODUCT.md#result) · [English proof](THEOREMS.md#role-product)

| Post-edit condition | Any old promotion | Designated promotion | Proof |
|---|---|---|---|
| Enough peers ($F$) | AC⁰ | AC⁰ | [Exchange and state graph](docs/ROLE-PRODUCT.md#graph) · [RoleBridge](Lean/Incidence/RoleBridge.lean) |
| $F$ fails, unit XOR | AC⁰ | P-complete | [XOR characterization](docs/ROLE-PRODUCT.md#xor) · [RoleParity](Lean/Incidence/RoleParity.lean) · [ParityStar](Lean/Incidence/ParityStar.lean) |
| $F$ fails, other rules | P-complete | P-complete | [Two switches](docs/ROLE-PRODUCT.md#switch) · [Circuit proof](docs/ROLE-PRODUCT.md#circuit) |

**Example.** Requiring one balanced and one unbalanced triangle per signed record is unit XOR. Without old bits both questions are P-complete for [every sample](docs/COVER-FAMILY.md#probe). Lean checks the local lemmas and XOR criterion. The reductions are written proofs.

[Online lower bounds and timing](docs/ROLE-PRODUCT.md#online) · [Four parts and fixed ranks](docs/ROLE-PRODUCT.md#lift) · [Prior work](docs/PRIORITY.md#role-product) · [Generator](scripts/role_product.py) · [Tests](scripts/check_role_product.py) · [Audit scope](docs/ROLE-PRODUCT.md#scope)

<a name="event-index"></a>

### How does event multiplicity change the online threshold?

**Candidate theorem.** Each step adds one event on an existing pair, bringing its multiplicity to at least $q\ge2$. Count every event triple and let all three records receive support. For fixed support $B$, the entries below are the **fewest other peers** needed for worst-case constant time. A peer has an identical post-edit typed star and is nonadjacent to the marked vertex. Supply a representative when the threshold is positive. Global detection is timed on histories with no old promotion. Membership is timed on all histories. [Exact model](docs/EVENT-INDEX.md#result) · [English proof](THEOREMS.md#event-index)

| Support | Global | Membership | Proof and formal lemmas |
|---|---:|---:|---|
| $B<q$ | 0 | 0 | [Saturation](docs/EVENT-INDEX.md#lower) |
| $B=q$ | 0 | $B$ | [Local criterion](docs/EVENT-PRODUCT.md#local) |
| $q<B<2q$ | $B-1$ | $B$ | [Trace the weighted Core](docs/EVENT-INDEX.md#trace) · [EventRollback](Lean/Incidence/EventRollback.lean) |
| $B=2q$ | $B-1$ | $B$ | [One history lookup](docs/EVENT-INDEX.md#key) · [EventHistory](Lean/Incidence/EventHistory.lean) · [EventBand](Lean/Incidence/EventBand.lean) |
| $B>2q$ | $B$ | $B$ | [Matching lower bounds](docs/EVENT-INDEX.md#lower) |

For a second event ($q=2$), **support three needs two peers and support four needs three** for global detection. The same [one-step decision with supplied old bits](docs/EVENT-PRODUCT.md#parallel) is P-complete when preprocessing counts. At four, two edits can work together even when neither works alone. [Example](docs/EVENT-INDEX.md#algorithm)

[Link projection](docs/EVENT-INDEX.md#link) · [Global criterion](docs/EVENT-INDEX.md#query) · [EventStream](Lean/Incidence/EventStream.lean) · [Audit scope](docs/EVENT-INDEX.md#scope) · [Literature comparison](docs/PRIORITY.md#index) · [Index](scripts/event_index.py) · [Tests](scripts/check_event_index.py)

<a name="event-product"></a>

### Can changing the counting key separate two queries?

Keep every untyped pair fixed. Insert a second type on an existing pair. Count **full triples of records** instead of distinct third vertices. Under universal reception this is the [temporal event support of Oettershagen et al.](https://arxiv.org/pdf/2309.11843#page=4) with all dates in one window and ties allowed. Updates may arrive out of order. [Model and theorem](docs/EVENT-PRODUCT.md#result) · [English proof](THEOREMS.md#event-product)

**Candidate contribution.** At support two with old bits supplied, detecting any old promotion is in uniform AC⁰. Asking about one specified old record is P-complete even with one peer. [Without old bits or a peer guarantee both problems are P-complete](docs/EVENT-PRODUCT.md#parallel). The table gives the fewest other identical stars required for constant time online. Global time is charged on streams without old promotions. Membership covers all streams.

| Rule and support | Global | Membership | Proof |
|---|---:|---:|---|
| Productive, some pattern fails full reception | $B$ | $B$ | [Transfer on the same hosts](docs/EVENT-PRODUCT.md#transfer) |
| Universal, $B=1$ | 0 | 0 | [Triangle existence](docs/EVENT-PRODUCT.md#result) |
| Universal, $B=2$ | **0** | **2** | [Local test](docs/EVENT-PRODUCT.md#local) · [EventStar](Lean/Incidence/EventStar.lean) |
| Universal, $B=3,4$ | $B-1$ | $B$ | [Ring switches](docs/EVENT-PRODUCT.md#terminal) · [Index](docs/EVENT-INDEX.md#algorithm) |
| Universal, $B\ge5$ | $B$ | $B$ | [Private hubs](docs/EVENT-PRODUCT.md#grid) · [EventGate](Lean/Incidence/EventGate.lean) |

[Unconditional and OMv costs](docs/EVENT-PRODUCT.md#cost) · [Priority review](docs/PRIORITY.md#events) · [Formal scope](docs/EVENT-PRODUCT.md#scope) · [Generator](scripts/event_product.py) · [Checks](scripts/check_event_product.py)

<a name="frozen-product"></a>

### What if the underlying graph stays fixed throughout the stream?

Every insertion adds a second type on an existing pair. Require $B$ distinct opposite vertices per live record and at least $t$ other peers after each update. A peer has the same typed star after renaming and is nonadjacent to the marked endpoint. Give one representative if $t>0$. Both parameters and the alphabet are fixed. [Model and theorem](docs/FROZEN-PRODUCT.md#result) · [English proof](THEOREMS.md#frozen-product)

**Candidate contribution.** For every productive table with some pattern that does not give all three records support, **both online thresholds are exactly $t=B$**. One interface detects any old rise, charging histories with no such rise. The other answers arbitrary membership queries on all histories. In the deterministic word RAM, both take worst-case constant time above or at threshold. Below threshold the unconditional amortized lower bound is $\Omega(\log N/\log\log N)$ on updates or updates plus queries respectively. [Upper bounds and trivial tables](docs/FROZEN-PRODUCT.md#upper) · [Costs and separate OMv bounds](docs/FROZEN-PRODUCT.md#cost)

| How does a matrix entry become a peeling decision? | Proof | Lean lemmas |
|---|---|---|
| $B=1$ · Compare the lists of pairs that support each type | [One common hub](docs/FROZEN-PRODUCT.md#unit) | [UnitSwitch](Lean/Incidence/UnitSwitch.lean) |
| $B\ge2$ · No strict dependency can return | [Separate row and column hubs](docs/FROZEN-PRODUCT.md#grid) | [SplitHub](Lean/Incidence/SplitHub.lean) |
| $B\ge2$ · A strict dependency can return | [Replicate a blocked path](docs/FROZEN-PRODUCT.md#switch) | [FrozenSwitch](Lean/Incidence/FrozenSwitch.lean) |

[Prior dynamic bounds and what changes here](docs/PRIORITY.md#online) · [Formal scope](docs/FROZEN-PRODUCT.md#scope) · [Generator](scripts/frozen_product.py) · [Tests](scripts/check_frozen_product.py)

<a name="pair-classes"></a>

### What can change when every untyped edge stays fixed?

Give an existing pair a second type. The untyped graph keeps **every Core and Truss level and every maximal clique**. Can an old typed record rise? Require two distinct opposite vertices per record, one peer with the same typed star after insertion and the old membership bits. A triangle needs three live records, but its type pattern decides which of them receive support. [Theorem and definitions](docs/PAIR-CLASSES.md#result) · [English proof](THEOREMS.md#pair-classes)

**One graph explains the three answers.** On the [face incidence graph](docs/INCIDENCE.md#model), follow a receiver through its witness to each other required record. After pruning unusable types, a step to a nonreceiver is strict. A return path can also pass through co-receivers. Without such feedback we can [detect the first rise](docs/PAIR-CLASSES.md#first) and [project the star to a Core](docs/PAIR-CLASSES.md#link).

| First applicable condition | Any old rise? | Our proof and Lean lemmas |
|---|---|---|
| A strict step has a return path | P-complete | [Feedback circuit](docs/PAIR-CLASSES.md#feedback) · [PairRelay](Lean/Incidence/PairRelay.lean) |
| Two types sharing a co-receiver have incomparable lists of co-receiver and base types | NL-complete | [Directed paths](docs/PAIR-CLASSES.md#fork) · [FirstRise](Lean/Incidence/FirstRise.lean) · [PairLift](Lean/Incidence/PairLift.lean) |
| Remaining productive rules with selective reception or rejection | L-complete | [Compress walk interiors](docs/PAIR-CLASSES.md#walk) · [PairClass](Lean/Incidence/PairClass.lean) · [PairWalk](Lean/Incidence/PairWalk.lean) |
| Every position always receives, or no type can survive | Always no | [Frozen graph proof for all rows](docs/PAIR-CLASSES.md#frozen) · [PairShadow](Lean/Incidence/PairShadow.lean) |

With two symbols, accept 000 alone for L. Accept 000, 001 and 111 in full for NL. Also let 011 support just the 0 for P. The last rule has only one strict direction, but 001 lets the dependency return. These examples illustrate completeness results without assuming that the classes differ.

[Static, single-step and online bounds across ranks](docs/PAIR-CLASSES.md#matrix) · [Formal scope](docs/PAIR-CLASSES.md#scope) · [Classifier](scripts/pair_classes.py) · [64 binary tables and physical tests](scripts/check_pair_classes.py)

<a name="rooted"></a>

### Which edges get support from the same triangle?

Each $p$-set carries at most one typed record. A complete $s$-vertex witness needs all its records alive but can support a subset specified by their types. When one contribution suffices, draw arcs from receiver types to the remaining types. **How many remaining positions can one witness require in the same strongly connected component?** Count two positions even if their types coincide. [All fixed ranks](docs/ROOTED.md#result) · [English proof](THEOREMS.md#rooted)

Compare two-colour triangles. Insert one record with old membership bits and no peer requirement. The third column also bounds clique size by three and allows just one new maximal clique.

| Who receives support? | Static membership and global promotion | Global promotion with one birth | Proof and Lean coverage |
|---|---|---|---|
| All positions in every triangle | AC⁰ | AC⁰ | [Remove internal dependencies](docs/ROOTED.md#reduce) · [RootPeel](Lean/Incidence/RootPeel.lean) |
| Only the two majority edges of a mixed triangle | NL-complete | NL-complete | [From forced bits to paths](docs/ROOTED.md#pin) · [RootSlice](Lean/Incidence/RootSlice.lean) |
| Only the single minority edge of a mixed triangle | P-complete | Always no | [Wiring](docs/ROOTED.md#host) · [Circuit](docs/ROOTED.md#hard) · [RootWire](Lean/Incidence/RootWire.lean) · [RootBudget](Lean/Incidence/RootBudget.lean) |

**What does one more birth buy?** With two births and zero losses, the last row already gives P-completeness. For demand $b$, if each witness supports at most one record, promotion needs at least $b+1$ births. The construction attains the bound whenever a nonempty solution is possible under such a rule. Here the maximum clique size is at most $s$. [Budget proof](docs/ROOTED.md#budget)

[Online thresholds and exceptions](docs/ROOTED.md#time) · [Formal scope](docs/ROOTED.md#scope) · [Type classifier](scripts/rooted.py) · [64 binary rule tables and physical checks](scripts/check_rooted.py)

<a name="time-keys"></a>

### When do repeated records encode direction?

Insert one record at $x$. Supply all old membership bits at support two and a peer with the same incident records as $x$ after insertion. **Does any old record become live?** Each triangle must satisfy a fixed nonempty symmetric rule on the three record types. Count distinct opposite vertices unless stated otherwise.

For each type $a$, list the pairs of types that can complete it to a witness. Connect types occurring together. **If these lists are nested by inclusion within each component, the problem is L-complete. Otherwise it is NL-complete, even with just two records per pair.** [Classification](docs/TIME-KEYS.md#result) · [English proof](THEOREMS.md#time-keys)

| What changes in the same incidence graph? | Global promotion | Proof and Lean coverage |
|---|---|---|
| Count full triples, or allow only one record per pair | L-complete | [Project to a Core](docs/TIME-KEYS.md#link) · [EventLink](Lean/Incidence/EventLink.lean) |
| Nested lists, arbitrarily many records per pair | L-complete | [Keep one representative](docs/TIME-KEYS.md#chain) · [KeyChain](Lean/Incidence/KeyChain.lean) |
| Incomparable lists within one component | NL-complete | [Encode directed paths](docs/TIME-KEYS.md#fork) · [PortWalk](Lean/Temporal/PortWalk.lean) |
| Temporal radius $d\ge1$, ties allowed, input span bounded by $d$ or by $d+1$ | L-complete or NL-complete, respectively | [Three dates suffice](docs/TIME-KEYS.md#clock) · [SlotClock](Lean/Temporal/SlotClock.lean) |
| Require both cycle and flow, or both sign parities, one witness each | AC⁰ with one peer, P-complete without a peer promise | [Two-role proof](docs/TIME-KEYS.md#roles) · [RoleTile](Lean/Temporal/RoleTile.lean) |

**Why the counting rule matters.** In a diamond of two directed paths, the two outgoing contacts at the source can have the same physical endpoint. Counting both leaves a cycle in the local graph. Deduplicating removes the source and the entire cycle peels away. The L and NL completeness results make no assumption that L and NL differ.

**Connection to our frozen-label separation.** In the [online lower bound](docs/TIME-KEYS.md#online), even one new maximal pair interval per insertion, zero losses and frozen Core levels at every radius coexist with hard Truss detection. This holds for arbitrary timestamp insertions, frequency one and window width at most the Truss radius.

[Static, one-step and online table](docs/TIME-KEYS.md#matrix) · [Proof scope](docs/TIME-KEYS.md#scope) · [Constructions](scripts/time_keys.py) · [1,024 compatibility tables](scripts/check_time_keys.py)

<a name="tag-channels"></a>

### How many distinct labels do peers need?

Fix a record rank $p\ge2$ and gap $h\ge1$. Every record uses complete $(p+h)$-vertex extensions as witnesses. Demand $i$ counts distinct **multisets of labels on the added vertices** and needs $b_i$ keys. Mark an endpoint $x$ of the inserted record and supply a sample of post-update structural peers. Fix the equality pattern of labels within the sample and with $x$. Other peers are allowed.

**Exact online criterion**　[Check each demand separately](docs/TAG-CHANNELS.md#result). The sample must match the marked label or supply at least $b_i$ distinct labels. Then [one lookup](docs/TAG-CHANNELS.md#copy) at any representative suffices even if none matches in every coordinate. One failed test gives an [unconditional amortized lower bound](docs/TAG-CHANNELS.md#stream). Native [D-Truss](docs/ROLE-CONE.md#result) counts third vertices separately for cycles and flows. For positive quotas $(c,f)$ the exact online threshold is $\max(c,f)$ other peers. Both results cover global promotion on negative histories and membership on arbitrary histories.

**Given the old target bits, one insertion and one promised peer.** Ask whether any old object or a designated one enters the target layer. Completeness results do not assume that L, NL and P are distinct.

| Model | Global | Designated | Proof |
|---|---|---|---|
| Ordinary triangles, support two | L-complete | P-complete | [Neighbourhood core](docs/TAG-CHANNELS.md#low) · [Remote query](docs/TAG-CHANNELS.md#remote) |
| Triangles, two labels required, peer differs from the marked point | NL-complete | P-complete | [Directed reachability](docs/TAG-CHANNELS.md#low) · [State recursion](Lean/Incidence/TagWalk.lean) |
| Two demands for two labels each, peer differs in at least one | P-complete | P-complete | [Two-demand circuit](docs/TAG-CHANNELS.md#gates) |
| Untagged support two, $p\ge3$ or $h\ge2$ | P-complete | P-complete | [Two starting cases](docs/TAG-CHANNELS.md#higher) · [Rank transfer](docs/TAG-CHANNELS.md#anchor) |
| D-Truss, positive quotas of maximum two | P-complete | P-complete | [Role projection](docs/ROLE-CONE.md#projection) · [Complete old table](docs/ROLE-CONE.md#table) |

[Raw, old-table and online bounds](docs/TAG-CHANNELS.md#result) · [English proof](THEOREMS.md#tag-channels) · [Directed proof](THEOREMS.md#role-cone) · [D-Truss online lower bound](docs/ROLE-CONE.md#online) · [Implementation](scripts/tag_channels.py) · [Tag checks](scripts/check_tag_channels.py) · [Role checks](scripts/check_role_cone.py)

<a name="rank-transfer"></a>

### Which frozen labels make maximal births easy to detect?

Insert a missing $p$-set into a simple uniform hypergraph. Mark one endpoint. A peer has the same incident records after removing the centre. Supply one representative when peers are promised. In the [online model](docs/FROZEN-RANK.md#result), the numbers below are the **minimum other peers for worst-case constant time**. Fix $p\ge2$, $q\ge1$ and $h\ge1$. Let $D$ count new maximal cliques. A complete $(p,p+h)$ level gives every threshold for peeling records by their surviving size-$(p+h)$ clique extensions.

| Frozen old labels | $D>1$ | $D>q$, fixed $q\ge2$ | Proof |
|---|---:|---:|---|
| None required, even allowing every other rank and intersection triples to be frozen | 2 | 2 | [Rank lift](docs/FROZEN-RANK.md#lift) · [Guards](docs/FROZEN-RANK.md#guards) |
| Complete $(p,p+h)$ levels for any one fixed gap | **1** | 2 | [Index](docs/FROZEN-RANK.md#index) · [Lower bound](docs/FROZEN-RANK.md#lower) |

**What changes across tasks?** With one fewer peer the birth test costs amortized $\Omega(\log\log N)$ even with zero losses. For [peeling at support $B\ge2$](docs/FROZEN-RANK.md#peel), the online threshold is **$B$ peers** for both membership and detecting any old promotion on negative histories. For $B\ge3$, a single promotion test with the old table changes from P-complete to uniform AC⁰ at this same threshold. The [single explicit birth test](docs/KNOWN-GAP.md#static) already lies in uniform AC⁰.

[English proof](THEOREMS.md#rank-transfer) · [中文证明](docs/FROZEN-RANK.md#result) · [Graph case](docs/PATH-PEEL.md#result) · [Two counting bounds](docs/FROZEN-RANK.md#dense) · [Why the index is complete](docs/FROZEN-RANK.md#grow) · [Implementation](scripts/frozen_rank.py) · [Checks](scripts/check_frozen_rank.py) · [Predecessor paper](https://arxiv.org/pdf/cs/0603043#page=4) · [Reachability paper](https://arxiv.org/pdf/1010.3783#page=4)


<a name="channels"></a>

### When can one peer lookup maintain Core across seven graph types?

**Our theorem.** Insert one record and mark one of its points. Entries are the minimum numbers of other peers for worst-case constant time. All quotas are fixed and positive with maximum $B$. Peers have identical post-insertion record stars including attributes and never co-occur. Supply one representative when peers are promised. The global flag detects any old promotion, charging only histories without promotions. Membership allows any target at any time.

| Core input | Global flag | Membership | Main proof |
|---|---:|---:|---|
| Undirected, $B\ge3$ | $B-1$ | $B$ | [Endpoint support](docs/CORE-CHANNELS.md#scalar) |
| Directed, in- and outdegree | $B$ | $B$ | [One-way dependencies](docs/CORE-CHANNELS.md#typed) |
| Bipartite, $2\le a\le B$, $B\ge3$ | $B-1$ | $B$ | [Unequal quotas](docs/CORE-CHANNELS.md#ports) |
| At least three parts, one quota per other part | $B$ | $B$ | [Part transfer](docs/CORE-CHANNELS.md#typed) |
| Temporal event Core, $B\ge2$, radius at least one | $B-1$ | $B$ | [Local survival](docs/CORE-CHANNELS.md#time) · [Level two](docs/CORE-CHANNELS.md#two) |
| Signed, positive and negative degree minima | $B$ | $B$ | [Signs](docs/CORE-CHANNELS.md#typed) · [Alternating paths](docs/CORE-CHANNELS.md#static) |
| Uniform induced degree, fixed rank at least three, $B\ge2$ | $B-1$ | $B$ | [Hyperedge switch](docs/CORE-CHANNELS.md#ports) |

**Why the gap of one?** With a single degree requirement the marked point and $B-1$ peers can support all endpoints together. A second demand lets a gate receive input in one channel and forward it in another. The last unit of support closes a feedback loop. Temporal events admit a separate local peeling test at each endpoint and two count comparisons for detecting promotions.

**Three complexities.** One fewer peer gives an [unconditional amortized lower bound](docs/CORE-CHANNELS.md#online) in the deterministic exact model. The [one-step matrix](docs/CORE-CHANNELS.md#one) distinguishes raw inputs from supplied old tables. At the threshold, directed, signed and multipartite Core admit AC⁰ tests with a table, while the raw problems remain NL-complete or P-complete. [Full old profiles](docs/CORE-CHANNELS.md#profiles) · [NC¹ window circuits](docs/CORE-CHANNELS.md#parallel)

[中文证明](docs/CORE-CHANNELS.md#result) · [English proof](THEOREMS.md#channels) · [Lean and evidence](docs/CORE-CHANNELS.md#scope) · [Hosts](scripts/demand_cycle.py) · [Window index](scripts/star_window.py) · [Typed tests](scripts/check_demand_cycle.py) · [Degree tests](scripts/check_scalar_ports.py) · [Event tests](scripts/check_star_window.py)

<a name="oracle"></a>

### One reachability problem, three readouts

**Our path incidence theorem.** In a layered butterfly network each source–sink pair has a unique path. Make arcs the rows and paths the columns. Encode missing arcs by single-record insertions, then ask whether each successive path is broken. The same matrix yields the same bit in different [face incidence graphs](docs/INCIDENCE.md#model). Even when only negative histories are timed, we can extract a state where all remaining misses are cheap and a timeout certifies a hit.

| Readout | What happens when a path breaks? | Proofs and thresholds |
|---|---|---|
| Core | The return arc closes a cycle and the source gate survives | [Seven realizations](docs/PATH-MATRIX.md#core) · [Gates](docs/TWIN-STREAM.md#gates) |
| Truss | A row–column cell gains full support or a set of logical edges survives | [Global and designated bits](docs/PATH-MATRIX.md#peel) · [Thresholds for five models](#stream) |
| Clique | Maximal births exceed a fixed budget | [Seven reductions](docs/PATH-MATRIX.md#birth) · [Peer counts](#links) · [Additional freezes](docs/PATH-MATRIX.md#freeze) |

**Unconditional amortized lower bound of $\Omega(\log N/\log\log N)$.** This applies below the peer thresholds for [maximal births](#links) and [peeling](#stream). Use deterministic exact word RAM, polynomial preprocessing and space, with $N$ bounding vertices plus records. For membership add update and query costs. The [seven Core transfers](docs/PATH-MATRIX.md#core) and [exact peer thresholds](#channels) specify the model assumptions. The next result treats the stronger promise of simultaneous freezing at arbitrarily high ranks.

[中文定理](docs/PATH-MATRIX.md#result) · [English proof](THEOREMS.md#oracle) · [Negative histories](docs/PATH-MATRIX.md#proof) · [Reachability paper](https://arxiv.org/pdf/1010.3783#page=4) · [Lean interface](Lean/Incidence/ProbeSnapshot.lean) · [Checks](scripts/check_path_matrix.py) · [Scope](docs/PATH-MATRIX.md#scope)


<a name="path"></a>

### Which ranks of the same incidence graph make queries easier?

**Our path theorem.** Replace each node of a perfect binary tree by a nonempty independent group and join ancestor groups to descendant groups. Let $a$ be the maximum number of internal groups with multiple copies on a root-to-leaf path. All ranks $d>a$ keep their baseline peeling levels. At each rank $d\le a$ an old face can rise. The [path criterion](docs/PATH-PEEL.md#tree) and [hub projection](docs/PATH-PEEL.md#cone) transfer this distinction to Core, Truss and higher ranks on one graph. [Independent groups](docs/PATH-PEEL.md#guard) let us protect lower ranks as well.

**Application to maximal cliques.** Insert one edge per step in a simple graph. Are more than $q$ maximal cliques born? Entries give the minimum number of other twins needed for worst-case $O(1)$ updates. Twins share the marked endpoint’s open neighbourhood after insertion. Supply one representative when twins are promised. At each rank separately we can freeze all old membership bits for all extension sizes and all monotone joint tests.

| Old values held fixed | $q=1$ | Fixed $q\ge2$ | Proofs |
|---|---:|---:|---|
| None, or any ranks except edges, including vertices and all $r\ge3$ together | 2 | 2 | [Path encoding](docs/PATH-PEEL.md#signal) · [Two-peer algorithm](docs/LINK-INDEX.md#peel) |
| Complete $(2,s)$ levels for one fixed $s\ge3$, optionally with any other ranks | **1** | 2 | [Edge index](docs/FROZEN-ORDER.md#index) · [Zero peers](docs/PATH-PEEL.md#zero) · [All ranks](docs/PATH-PEEL.md#all) |

**Unconditional lower bound.** Use a deterministic exact word RAM with polynomial preprocessing and space, with $N$ bounding vertices plus edges. One fewer peer costs $\Omega(\log\log N)$ amortized even with zero losses, charging every step. The [snapshot reduction](docs/PATH-PEEL.md#snapshot) uses the [coloured predecessor lower bound](https://arxiv.org/pdf/cs/0603043#page=4). The matching upper bound is specific to the two-phase tree construction. An explicit single edit remains in [AC⁰](docs/KNOWN-GAP.md#static). The next section gives a stronger conditional rate for fixed finite sets of witness sizes.

[中文定理与证明](docs/PATH-PEEL.md#result) · [English proof](THEOREMS.md#path) · [Tree index](scripts/path_index.py) · [Tests](scripts/check_path_index.py) · [Model transfers, Lean and open questions](docs/PATH-PEEL.md#scope)


<a name="order"></a>
<a name="flag"></a>

### Which frozen levels make maximal clique queries easier?

**Our unifying theorem.** On the [face incidence graph](docs/INCIDENCE.md#model), fix an object rank $r$. Coordinate $i$ counts incident $(r+i)$ cliques whose rank-$r$ faces all survive. Combine the first $b$ coordinates for any fixed $b\ge1$. Core uses $r=1,i=1$ and Truss uses $r=2,i=1$. The same separation holds when triangles give way to cliques of any fixed size.

Insert one edge per step in an ordinary graph. Do more than $q$ maximal cliques appear? Entries give the minimum number of other twins for worst-case $O(1)$ updates after polynomial preprocessing. The marked endpoint has the promised twins after insertion and one representative is supplied. Freezing concerns every old object at every step.

| What stays frozen | $q=1$ | Fixed $q\ge2$ | Proof |
|---|---:|---:|---|
| Vertices only, from Core to all joint tests | 2 | 2 | [Core alone](docs/FROZEN-FLAG.md#lower) · [All vertex tests](docs/FROZEN-ORDER.md#reserve) · [Two-peer algorithm](docs/LINK-INDEX.md#peel) |
| Complete edge levels for any one fixed order | **1** | 2 | [Two obstructions](docs/FROZEN-FLAG.md#dense) · [Triangle index](docs/FROZEN-FLAG.md#index) · [Counting all orders](docs/FROZEN-ORDER.md#cut) · [Index](docs/FROZEN-ORDER.md#index) |
| All joint tests at both ranks separately | **1** | 2 | [No-peer lower bound](docs/FROZEN-ORDER.md#zero) · [One-peer lower bound](docs/FROZEN-ORDER.md#hub) |

**Why does the distinction matter?** Two local patterns that can split a maximal clique would raise every edge support coordinate together. Excluding them reduces the Truss uniqueness test to [one bit and at most two counters](docs/FROZEN-FLAG.md#index), even with [unbounded births and losses](docs/FROZEN-FLAG.md#many). From budget two onward, a single deletion order can [freeze all joint tests](docs/FROZEN-ORDER.md#hub) while births encode a Boolean product.

Upper bounds are unconditional. With one fewer peer, [OMv][omv] excludes amortized $O(N^{1/2-\epsilon})$ updates even without losses, for fixed $\epsilon>0$ and size bound $N$ on vertices plus records. A single snapshot admits a [parallel AC⁰ test](docs/KNOWN-GAP.md#static). The result transfers to [balanced cliques, variable parts and specified projections](docs/FROZEN-ORDER.md#models).

**Strict separation.** For any higher order, [all its edge levels can stay positive and fixed while the same old edge rises at every smaller order](docs/FROZEN-ORDER.md#separate). The last insertion can produce arbitrarily many births.

**Growing witness size.** With $(2,b+2)$ frozen, budget one and one peer take $O(1+\min\{b,\sqrt N\})$ time. The [matching exponent for polynomial growth](docs/FROZEN-ORDER.md#growth) allows an empty target layer.

[中文证明](docs/FROZEN-ORDER.md#result) · [English proof](THEOREMS.md#order) · [三角形起点](docs/FROZEN-FLAG.md#result) · [English base case](THEOREMS.md#flag) · [Index](scripts/frozen_flag.py) · [Tests](scripts/check_frozen_order.py) · [Base tests](scripts/check_frozen_flag.py) · [Lean coverage](docs/FROZEN-ORDER.md#audit) · [Base lemmas](docs/FROZEN-FLAG.md#audit)


<a name="links"></a>

### When does counting births take constant time?

**Our result on maximal faces.** One edge or hyperedge arrives. Did more than a fixed $q\ge1$ maximal solutions appear? The [same extension graph](docs/LINK-INDEX.md#link) gives a fixed-budget [AC⁰ test](docs/KNOWN-GAP.md#static) on one explicit snapshot and different thresholds for repeated insertions without freezing. Here every step is timed, with polynomial preprocessing and a representative supplied when twins are promised.

| Maximal solutions | Other twins needed for constant time | Proof |
|---|---:|---|
| Three-part cliques | 1 | [Constant delay at bounded size](docs/LINK-INDEX.md#height) · [Matching rates](docs/LINK-INDEX.md#rates) |
| Ordinary cliques and variable-part cliques | 2 | [Peel the maximal-clique table](docs/LINK-INDEX.md#peel) · [Matrix](docs/LINK-INDEX.md#matrix) |
| Mutual cliques, transitive tournaments, balanced cliques, fixed-window cliques | 2 | [Precise insertion models](docs/LINK-INDEX.md#models) |
| Fixed-rank hypercliques | 2 | [Closed neighbourhoods](docs/LINK-INDEX.md#rows) · [Rank transfer](docs/LINK-INDEX.md#models) |
| Maximal bicliques | $\infty$ | [Copies on the same shore can coexist](docs/LINK-INDEX.md#rectangle) |

The [constant-time thresholds are unconditional](docs/PATH-MATRIX.md#birth). [OMv][omv] gives stronger exponents. For ordinary cliques, one peer still permits a [lower bound with every Core and Truss label frozen](docs/LINK-INDEX.md#freeze) at every fixed $q\ge2$. With two peers, the comparison takes $O(q^2)$ time even for polynomial budgets.

[中文证明](docs/LINK-INDEX.md#result) · [English proof](THEOREMS.md#links) · [Indices](scripts/link_index.py) · [Checks](scripts/check_link_index.py) · [Formal scope](docs/LINK-INDEX.md#audit)

<a name="stream"></a>

### How many twins make repeated updates cheap?

**Our online theorem.** After each insertion the marked point has at least $t$ other twins. The marked point may change. Each entry is the smallest $t$ giving constant time under the stated assumptions. In the range of the [one-step theorem](#pins), these values coincide with its two old-table thresholds. The proofs use a [shared matrix construction](docs/TWIN-STREAM.md#matrix) for hardness and [composition of vertex maps](docs/TWIN-STREAM.md#copy) for maintenance.

| Model | Any promotion | Membership |
|---|---:|---:|
| [Undirected Core, $B\ge3$](docs/TWIN-STREAM.md#gates) | $B-1$ | $B$ |
| [Triangle Truss, $B\ge2$](docs/TWIN-STREAM.md#matrix) | $B$ | $B$ |
| [D-Truss, $(B,B)$, $B\ge2$](docs/TWIN-STREAM.md#transfer) | $B$ | $B$ |
| [Bitruss, $B\ge2$](docs/TWIN-STREAM.md#wing) | $B-1$ | $B$ |
| [Intersection Hypertruss, rank ≥3, $B\ge2$](docs/TWIN-STREAM.md#star) | $B$ | $B+1$ |

**Time guarantees.** One polynomial preprocessing phase, fixed parameters, one twin supplied per insertion. The first column charges histories with no old promotion at level $B$. The second supports any point query on every history. The [thresholds are unconditional](docs/PATH-MATRIX.md#peel). Below each threshold, [OMv rules out](docs/TWIN-STREAM.md#cost) amortized $O(N^{1/2-\epsilon})$ updates for any fixed $\epsilon>0$. The membership lower bound needs only a single fixed probe that stays false in the charged histories. $N$ bounds vertices plus records.

**One twin at support two.** With correct old bits, the single-step global Truss question is [L-complete](docs/TWIN-STREAM.md#low). The online lower bound already applies. The same [online thresholds](docs/TWIN-STREAM.md#transfer) for triangle support hold in three-part graphs, balanced triangles in signed graphs and temporal graphs allowing simultaneous events.

**Clique on the same inputs.** For any fixed twin requirement, [just two numbers encode all peeling labels](docs/TWIN-STREAM.md#birth) while maximal clique births encode a Boolean product. A single comparison is in TC⁰. Maintaining that one bit still faces the conditional lower bound.

[中文证明](docs/TWIN-STREAM.md#result) · [English proof](THEOREMS.md#stream) · [Indices](scripts/twin_stream.py) · [Checks](scripts/check_twin_stream.py) · [Formal scope](docs/TWIN-STREAM.md#audit)

<a name="clones"></a>
<a name="pins"></a>

### Which promotions are still hard with the complete old decomposition?

**Our result.** Fix support $B\ge3$, or $B\ge2$ for Bitruss. After one insertion the edited point $x$ has at least $t$ other twins. “Any” asks whether some old object enters level $B$. “Specified” asks about one particular old object. D-Truss inserts one arc and requires $B$ distinct third vertices for each of cycles and transitive triangles.

**How to read the table.** A number $s$ means uniform AC⁰ at $t\ge s$ and P-completeness at $t<s$. The symbol $\infty$ means P-completeness for every fixed $t$. The last column gives the number of twins needed to freeze all old bits avoiding $x$.

| Model | Raw, any | Raw, specified | Old table, any | Old table, specified | Freeze |
|---|---:|---:|---:|---:|---:|
| [Undirected Core](docs/CLONES.md#core) | $B$ | $B$ | $B-1$ | $B$ | $B$ |
| [Triangle Truss](docs/CLONES.md#cone) | $\infty$ | $\infty$ | $B$ | $B$ | $B$ |
| [D-Truss](docs/CLONES.md#flow) · [Full table](docs/PINS.md#directed) | $\infty$ | $\infty$ | $B$ | $B$ | $B$ |
| [Bitruss](docs/PINS.md#wing) · [Four maximal biclique births](docs/PINS.md#ports) | $B$ | $B$ | $B-1$ | $B$ | $B+1$ |
| [Intersection Hypertruss](docs/PINS.md#intersection) · [Switch](docs/PINS.md#switch) | $\infty$ | $\infty$ | $B$ | $B+1$ | $B+1$ |

**One old level and all old levels give the same boundaries.** The [algorithm](docs/PINS.md#pin) reads only the target level. The reductions supply [every old level](docs/PINS.md#tables), including every directed threshold pair. At $B=3$ in Bitruss, two twins plus old bits suffice for the global query. Three suffice for a specified query without old bits. Four guarantee freezing away from $x$.

[中文证明](docs/PINS.md#result) · [English proof](THEOREMS.md#pins) · [Checks](scripts/check_pins.py) · [Formal scope](docs/PINS.md#audit)

**Without the old bits**, [Core at $B-1$](docs/CLONES.md#raw) and [Truss even at $B$](docs/CLONES.md#cone) remain P-complete. The same [replacement proof](docs/CLONES.md#cover) gives [static compression for seven models](docs/CLONES.md#models) and [table recovery after mixed edits](docs/CLONES.md#read).

**Sharp freezing bounds across all seven inputs.** For $B\ge2$, to freeze every object avoiding $x$, the worst case needs $B$ other copies for Core and triangle or simplex support, and $B+1$ for butterfly and intersection support. [Matching examples](docs/CLONES.md#sharp)

**What about Clique?** We can freeze **every** old Core and Truss level, lose no maximal cliques and still make the births correspond one-to-one with the maximal cliques of any input graph. [Construction and #P-completeness](docs/CLONES.md#facets)

[中文证明](docs/CLONES.md#result) · [English proof](THEOREMS.md#clones) · [Physical graph checks](scripts/check_clones.py) · [Lean scope and open cases](docs/CLONES.md#audit)

<a name="births"></a>

### How many maximal cliques must appear before an old object can survive?

**First promotion model.** Insert one record of size $p$. Faces have size at most $s$. Each surviving $r$-face needs at least $k$ surviving $s$-faces. Let $\beta$ count the fewest maximal births permitting an old object to enter level $k$, including short maximal faces. Write $\beta_d$ when varying $d$. Fix $2\le p\le r<s,\ k\ge2$ and set $d=r-p,\ q=s-r,\ h=\lceil\log_2 k\rceil$.

<a name="lift"></a>

**Our unifying theorem · One static test determines the minimum cost of a real promotion.** Remove the edited record from each face containing it. The remainders form the link. Put $m=s-p$ and write the $m$-faces of a candidate link as rows. Can we keep a nonempty set of rows so that each occurring $d$-set occurs at least $k$ times? Among passing links, the fewest maximal faces, including short ones, is exactly $\beta$. Any passing link on $n$ points yields a new host on at most $n+pk$ points where one insertion promotes an old object **with no losses and no increase in the birth budget**.

Ordinary cliques, transitive tournaments and uniform hypercliques share this proof. They differ in which links are allowed. At fixed $d,m,k$, the **3-uniform minimum ≤ transitive minimum ≤ ordinary minimum**. The [table below](#levels) shows two strict inequalities, one strict inequality and equality throughout. This theorem compares attainable budgets. For the decision problem on a given host see [reductions and scope](docs/FACE-LIFT.md#scope).

[中文证明](docs/FACE-LIFT.md#result) · [English proof](THEOREMS.md#lift) · [Lean comparison](Lean/Incidence/FaceBudget.lean) · [Snapshot checks](scripts/check_face_lift.py)

<a name="tags"></a>

### How much computation can an old table save?

**Our substitution theorem · One substitutable endpoint recovers the entire new table.** Each demand counts distinct keys. Suppose the post-edit rows admit the required key-preserving substitutions at endpoint $x$. Objects avoiding $x$ freeze. Objects containing it need only the old bit at the substituted set. If every endpoint is substitutable, all old bits freeze. Leave just one endpoint without a substitute and the [original minimum birth budget](docs/TAGGED.md#budget) is still attainable.

| Same keyed Truss instance | Complexity |
|---|---|
| [Graph and substitutes](docs/TAGGED.md#hard) | At support ≥3, static membership and one-step promotion remain P-complete by a reduction from bipartite Core. |
| [Also given the correct old table](docs/TAGGED.md#read) | Uniform AC⁰ recovers all new bits, including newly feasible objects. |
| [Insertions with a certified partner each time](docs/TAGGED.md#online) | Three old counts give the promotion count. Fixed-rank updates take $O(1+\Delta\log n)$ time where $\Delta$ includes all new survivors. |

[中文证明](docs/TAGGED.md#result) · [Different partners](docs/TAGGED.md#partner) · [English proof](THEOREMS.md#tags) · [Executable index](scripts/tag_index.py) · [Checks](scripts/check_tagged.py) · [Scope](docs/TAGGED.md#audit)

<a name="profile"></a>

**Our theorem · Prescribed parts can raise the promotion threshold exponentially.** Insert one edge at identical object rank, witness rank and support. Take $q\ge3,\ d\ge q-2,\ k=5\cdot2^{q-2}$. The minimum number of maximal births in a prescribed $s$-partite graph divided by the ordinary minimum is at least **$(6/5)^{q-2}$**. At $r=5,s=10,k=40$, ordinary graphs can promote an old object with 625 births. The partite model needs at least 1,080. With zero losses and at most 625 births, one-step promotion is P-complete in the first model and constantly false in the second. [Pentagon product proof](docs/FACE-PROFILE.md#separation) · [Lean](Lean/Incidence/FacePentagons.lean)

**Our theorem · Exact ordinary thresholds at gap three.** Insert one edge at gap $q=3$ with the same clique size cap in both models. The table counts maximal births needed to promote an old object. The ordinary column holds for every $d\ge1$, the partite column for sufficiently large $d$.

| Support | Ordinary graph | Exactly $s$ parts |
|---|---:|---:|
| [9](docs/FACE-PROFILE.md#cycles) | $25\cdot3^{d-1}$ | $27\cdot3^{d-1}$ |
| [10](docs/FACE-KERNEL.md#formula) | $25\cdot3^{d-1}$ | $36\cdot3^{d-1}$ |

**Why 25?** In the common neighborhood of the edited endpoints, join two pentagons by all cross edges. A maximal clique chooses one edge per pentagon, giving $5\times5$ possibilities. At $d=1$ each outside point has ten extensions. Below 25 births old promotion is impossible. At exactly 25 designated promotion is [P-complete](docs/FACE-PROFILE.md#audit).

**How far does the same proof reach?** Set $c=\lceil k^{1/q}\rceil$ and take the largest integer $0\le a<q$ with $(c-1)^a c^{q-a}\ge k$. The eventual ordinary threshold divided by $c^{d+q}$ can be computed on at most $\max(0,3a-1)$ positions. Increasing the gap by one while multiplying support by $c$ never decreases this constant. Once the gap reaches the position bound it stays fixed. The proof transfers to [balanced, synchronous and width-two uniform models](docs/FACE-PROFILE.md#audit). [中文证明](docs/FACE-PROFILE.md#result) · [English proof](THEOREMS.md#profile) · [Physical edits](scripts/check_face_profile.py)

<a name="levels"></a>

**Our theorem · One arc attains three exact thresholds.** Fix $s=p+3$. Each new witness has three points outside the inserted record. As the object rank falls, the same triples must support pairs, then single points, then just the empty set. These are the minimum numbers of new maximal faces.

| Required external support | $(d,q,k)$ | 3-uniform hypercliques | Transitive tournaments | Ordinary cliques |
|---|---|---:|---:|---:|
| [Each pair](docs/FACE-LEVELS.md#middle) | $(2,1,3)$ | 18 | **21** | 27 |
| [Each point](docs/FACE-LEVELS.md#uniform) | $(1,2,9)$ | 21 | **21** | 27 |
| [Empty set](docs/FACE-LEVELS.md#host) | $(0,3,21)$ | 21 | **21** | 21 |

A single arc insertion on 13 vertices reaches all three directed minima with zero losses. For pair support three, the optimal tournament on used points is unique up to relabelling. The 18-birth uniform optimum selects two of four points and one of three. [Proof](THEOREMS.md#levels) · [中文证明](docs/FACE-LEVELS.md#result) · [Lean](Lean/Incidence/FaceThreeLevels.lean) · [Shared edit](Lean/Incidence/FaceJoint.lean) · [All nine edits](scripts/check_face_series.py)

**How do these counts translate into complexity?** The table measures output changes. Below the minimum, no old object can enter the surviving set. At the minimum with zero losses, the following results hold separately for each cell. The three directed minima share one example, while the hardness proofs use separate reductions.

| Task | Result for fixed parameters in each cell |
|---|---|
| [Static membership](docs/FACE-BRANCH.md#cost) | Deciding whether a given object belongs to the largest surviving set is P-complete. |
| [Dynamic promotion](docs/FACE-LEVELS.md#host) | One-step promotion of a given old object is P-complete even with the old table and the full birth list. [Online reporting](docs/ONLINE.md#time) also has an OMv-conditional lower bound. |
| [Parallel decomposition](docs/FACE-BRANCH.md#cost) | A uniform NC algorithm for all labels would imply P = NC. |

**Beyond three points.** Write $S(q)=21^{\lfloor q/3\rfloor}3^{q\bmod 3}$. For every gap and $2^q<k\le S(q)$, the ratio of the ordinary minimum to the directed minimum grows exponentially with $d$. At $q=1,k=3$ we narrow the directed growth rate to **$\sqrt[6]{21600}/2$ through $\sqrt[3]{21}$**. Its exact value remains open. [Proof and scope](docs/FACE-LEVELS.md#rate)

<a name="swaps"></a>

**Our exchange theorem · Three models separate exponentially.** Set $q=1$ and let $m=d+1$ count points outside the inserted record in a full witness. Join two active witnesses when they differ by one point. Counting these exchanges gives an exact growth rate for uniform hypercliques at **every support**. In transitive tournaments the order restricts which exchanges can coexist. Even with the same maximum conflict size of three, the two growth rates differ for every $k>2$.

| Model at $k=4$ | Minimum births for $m=2t$ | At $m=4$ | Reason |
|---|---:|---:|---|
| 3-uniform hypercliques | $10^t$ | **100** | [Two points from each group of five](docs/FACE-SWAPS.md#rigid) |
| Transitive tournaments | $12^t$ | **144** | [Two sources force adjacent slots](docs/FACE-SWAPS.md#directed) |
| Ordinary cliques | $16^t$ | **256** | [One point from each group of four](docs/FACE-SWAPS.md#build) |

The comparison fixes $d,q,k$. The record sizes are 3, 2 and 2. Below each minimum no old object can be promoted. At the minimum, deciding a designated promotion is **P-complete even with zero losses**. These numbers count output changes. [Static, dynamic and parallel consequences](docs/FACE-SWAPS.md#cost) · [Three physical edits](scripts/check_face_swaps.py)

**General law.** Delete the edited record from all faces containing it to obtain its link. Width at most $w$ means every infeasible set contains one of size at most $w$ that is already infeasible. Put $b=w-1$. For unrestricted uniform hypercliques with $2\le w\le p$, the rate $\lim_{m\to\infty}\beta_{m-1}^{1/m}$ is $\binom{k+b-1}{b}^{1/b}$. At multiples of $b$ its $m$th power is exact. For transitive tournaments with even $k$ the rate is $k\sqrt3/2$. Lean proves both lower bounds and the local uniform construction. The equality classification, limits and complexity transfers have written proofs. [English proof](THEOREMS.md#swaps) · [中文证明](docs/FACE-SWAPS.md#result)

<a name="period"></a>

**Our theorem · A common growth rate within a support range.** Write $R_w(n)=w^{\lfloor n/(w-1)\rfloor}(1+n\bmod(w-1))$. For unrestricted uniform hypercliques with this width bound, $2\le w\le p$ and $2\le k\le R_w(q)$, the minimum satisfies **$\lim_{d\to\infty}\beta_d^{1/d}=w^{1/(w-1)}$**. The same law holds for ordinary cliques at width two and transitive tournaments at width three. [Theorem](docs/FACE-PERIOD.md#result) · [English proof](THEOREMS.md#period)

**When do two more ranks triple the threshold?** At $k=R_3(q)$, both transitive tournaments and width-at-most-three uniform hypercliques ($p\ge3$) have $\beta_d=R_3(d+q)$ for every $d$ at odd gaps and for $d\ge q+6$ at even gaps. For $r=7,s=10,k=6$, **81** maximal births suffice for P-complete one-step promotion in the directed model. Ordinary cliques need **256** births for promotion to be possible. [Exact ranges and complexity](docs/FACE-PERIOD.md#cost) · [Physical checks](scripts/check_face_period.py)

<a name="growth"></a>

**Our theorem · Ordinary graphs eventually grow like partite graphs.** Fix $q,k$ and increase both ranks by one at a time. Put $c=\lceil k^{1/q}\rceil$. In ordinary graphs ($p=2,\ d=r-2$), the minimum eventually satisfies **$\beta_{d+1}=c\beta_d$**. In an optimal common neighborhood restricted to active points, all but a bounded number of points fall into independent groups of size $c$ joined to everything outside their group. The remaining graph determines the constant. [Structure](docs/FACE-GROWTH.md#result) · [English proof](THEOREMS.md#growth) · [Finite starting bound](docs/FACE-GROWTH.md#kernel)

**One exception at gap two.** For $q=2$ the eventual cost is $c^{d+1}\lceil k/c\rceil$ in both ordinary and $s$-partite graphs except at **$k=5$**. A five-cycle lets ordinary graphs attain $5\cdot3^d$ for every $d$. The partite minimum is eventually $6\cdot3^d$. [All supports](docs/FACE-GROWTH.md#closed) · [Transfers, complexity and Lean scope](docs/FACE-GROWTH.md#audit) · [Physical edits](scripts/check_face_growth.py)

<a name="width"></a>

**Our theorem · Local conflicts determine the minimum record arity.** The link of the inserted record $E$ consists of the outside sets that can appear with it. Its width is at most $w$ if each forbidden set contains a forbidden subset of at most $w$ points. In a $p$-uniform hypergraph without part restrictions, fix $2\le w\le p$. Under this width cap the first-promotion threshold equals the unrestricted minimum at record, object and witness sizes $w,w+d,w+d+q$. This holds for every $k\ge2$. [Transfer proof](docs/FACE-WIDTH.md#transfer) · [English](THEOREMS.md#width) · [Lean equivalence](Lean/Incidence/FaceRecode.lean)

**Three thresholds within one graph type.** Fix four-uniform hypergraphs, five-point objects, seven-point witnesses and support three. Width caps 2, 3 and 4 give minima **7, 5 and 4**. Each example inserts one four-point record, promotes a designated old object and loses no maximal face. [Width test](docs/FACE-WIDTH.md#test) · [Reproduce all three](scripts/check_face_width.py) · [Complexity and wiring](docs/FACE-WIDTH.md#cost)

<a name="balance"></a>

**Our theorem · One outside point, every support.** Set $d=1$, $m=q+1$ and take the smallest $n$ with $\binom{n-1}q\ge k$. In the uniform model above, $w\ge m+1$ gives **$\beta=\lceil nk/m\rceil$**. If $n=m+2$, width $m$ still attains this price exactly when $2k\le m^2$. [Proof](docs/FACE-BALANCE.md#result) · [English](THEOREMS.md#balance) · [Width bound at any rank](docs/FACE-BALANCE.md#width)

<a name="packing"></a>

**Our theorem · From one edit to a set packing.** How many witnesses can we omit while still promoting an old object? Remove the edited record from each active new witness. The remaining rows have $m=d+q$ points each. Every $d$-set used by a row must occur at least $k$ times. Let $a$ be the least positive integer with $K=\binom{q+a}q\ge k$, and put $n=m+a,\ u=K-k$. Here is what the incidence graph forces.

| In a uniform hypergraph without part restrictions | First-promotion threshold |
|---|---|
| $k=K,\ d\ge1$ | $\beta=\binom nm$ exactly when $w\ge m+1$. Equality forces the whole link. [Counts at every rank](docs/FACE-PACKING.md#rigid) |
| $(a+1)u\le K,\ w\ge m+1$ | $\beta=\binom nm-P$ where $P$ is the most rows we can omit on $n$ points while omitting at most $u$ through any $d$-set. [Compression proof](docs/FACE-PACKING.md#packing) |
| $q=1,\ d\ge1$ | For every support $k$, $\beta=\binom{d+k}{d+1}$ exactly when $w\ge d+2$. [Lean equivalence](Lean/Incidence/FaceBinomial.lean) |

**A test of the theory.** Fix $d=q=2,\ p\ge w\ge5$. For $k=2$ through $10$ the exact costs are **4, 5, 11, 14, 15, 25, 28, 33, 35**. [Why seven works beyond the density condition and nine needs an extra row](docs/FACE-PACKING.md#examples)

**What changes across graph types?** For $d=q=1$, set $c=\lceil k/2\rceil$. Uniform hypergraphs with $p\ge w\ge3$, transitive tournaments in oriented graphs and ordinary cliques give **$\binom{k+1}2$, $c(2k-c)$ and $k^2$**. At support five these are **15, 21 and 25**. Below each threshold old promotion is impossible. At equality even one-step promotion is P-complete with zero losses. [Three models](docs/FACE-PACKING.md#models) · [English proof](THEOREMS.md#packing) · [Static, dynamic and parallel implications](docs/FACE-PACKING.md#cost) · [Reproduce](scripts/check_face_packing.py)

<a name="jump"></a>

**Our theorem · When does width change the first-promotion threshold?** Keep the same uniform model without part restrictions. Let $d\ge1,\ k\ge3,\ n=2d+k$. Write each active new witness as a row and each used outside point as a column. Pinning a point excludes rows. At equality in the second case, each column excludes at most two rows. A column missing from two rows gives an edge between them.

| Width cap | Lower bound on births | Exactly when the bound is attained |
|---|---:|---|
| $w\ge d+k$ | $d+k$ | $q\ge k-1$. [Pinning argument](docs/FACE-JUMP.md#linear) |
| $w<d+k$ | $n$ | $q\ge d+k-2$ and $2w\ge n$, with $4\mid n$ also required if $2w=n$. [Lower bound](docs/FACE-JUMP.md#jump) · [Why squares are forced](docs/FACE-JUMP.md#parity) · [Construction](docs/FACE-JUMP.md#cycles) |

**Why one more birth?** When $n=2w$ and $w=2a+3$, squares cannot partition all the rows. For $d+q\ge4+6a$, [a Fano plane and squares](docs/FACE-JUMP.md#plane) attain exactly $n+1$. Fix $(p,r,s,k)=(7,10,17,4)$. Width caps 5, 6 and 7 give minima **11, 10 and 7**. [Theorem and open ranges](docs/FACE-JUMP.md#result) · [Costs](docs/FACE-JUMP.md#cost) · [English proof](THEOREMS.md#jump) · [Lean equivalences](Lean/Incidence/FaceExact.lean) · [Physical edit test](scripts/check_face_jump.py)

<a name="four"></a>

**Our separation · Direction still matters at the same width.** Fix $r-p=1,k=4$ and cap faces at size $s$. Use $p=2$ for pairs and $p=3$ for triples. Columns vary the gap $q=s-r$. Directed and three-uniform models both allow three-point conflicts. At gap two, the required triples cannot all be oriented as the only cycles. One step later a seven-vertex tournament restores equality.

| Input and faces | $q=1$ | $q=2$ | $q\ge3$ | Proof |
|---|---:|---:|---:|---|
| Ordinary cliques, balanced cliques, simultaneous sets at a pair’s first occurrence | 16 | 8 | 8 | [Adjacent ranks](docs/FACE-FOUR.md#adjacent) · [Pair filtering](docs/FACE-ANCHOR.md#cut) |
| Transitive subtournaments | 12 | **8** | 7 | [Five-vertex obstruction](docs/FACE-FOUR.md#gap) · [Seven vertices](docs/FACE-FOUR.md#seven) · [Lean](Lean/Incidence/FaceSeven.lean) |
| Unrestricted three-uniform hypercliques | 10 | **7** | 7 | [Full comparison](docs/FACE-FOUR.md#result) · [English](THEOREMS.md#four) |
| Simultaneous sets with an earlier occurrence of the edited pair | 1 | 1 | 1 | [History](docs/FACE-HISTORY.md#result) · [Reductions and tests](docs/FACE-FOUR.md#scope) |

<a name="three"></a>

**Our theorem · A formula for support three.** Fix $k=3,\ q\ge2$. Merge points that always occur together in active witnesses. The key step takes $d=2p-3$ and assumes fewer than $2p^2$ births. Then the minimal conflicts among these columns share a common point in each connected component. Combining maximal choices independently across components turns the support constraint into an exact birth count. [Columns](docs/FACE-COMPONENTS.md#quotient) · [Components](docs/FACE-COMPONENTS.md#count) · [English](THEOREMS.md#components)

| Family | Minimum births $\beta$ | Proof and construction |
|---|---|---|
| Unrestricted $p$-uniform hypergraphs, $p\ge3$. Write $d+2=u(p-1)+a,\ 0\le a<p-1$ | $p^u(a+1)$. Subtract one exactly when $d=p-2$ and $q\ge p-1$ | [Theorem](docs/FACE-CRITICAL.md#result) · [Lean lower bound](Lean/Incidence/FaceThree.lean) · [Cycle covers](docs/FACE-CRITICAL.md#ring) · [English](THEOREMS.md#critical) |
| Transitive subtournaments and three-uniform hypercliques, $d=2v+b,\ b\in\{0,1\}$ | **5** for $d=1$, otherwise $3^{v+1}2^b$ | [Why eighteen](docs/FACE-ODD.md#columns) · [Lean lower bound](Lean/Incidence/FaceOdd.lean) · [English](THEOREMS.md#odd) |

At $r=5,s=7$, adding an arc needs **18** births, compared with **32** for an ordinary edge. [Reproduce both promotions](scripts/check_face_thresholds.py) · [Ordinary graph proof](docs/FACE-CUBE.md#three). We give our own derivations here. Priority in the literature remains to be checked.

<a name="anchor"></a>

**One example across models.** Fix $r=4,s=6,k=3$ and insert one pair record. Count each vertex set once. How many maximal faces must appear before an old four-vertex face can enter level three?

| Feasible faces | Minimum births | Why the answer changes |
|---|---|---|
| Ordinary cliques, balanced cliques with arbitrary signs, simultaneous cliques on the first occurrence of a pair | **16** | [Pairwise compatibility after fixing the endpoints](docs/FACE-ANCHOR.md#cut) · [Proof](docs/FACE-CUBE.md#three) |
| Transitive tournaments in an oriented graph | **9** | [Directed triangles reduce the budget](docs/FACE-ANCHOR.md#three) · [English](THEOREMS.md#anchor) |
| Simultaneous cliques when the pair occurred at one or at least two earlier times | **3** or **1** | [Each earlier time pins at most two more points](docs/FACE-HISTORY.md#lower) · [English](THEOREMS.md#history) |

[Reproduce the four examples from records](scripts/check_face_thresholds.py) to check the designated promotion and zero losses. These temporal results count simultaneous vertex sets. [Event and interval models](docs/TEMPORAL.md) use different identities.

**General separation.** At support two the ratio of the ordinary to the transitive threshold is $(4/3)^{\lfloor(r-1)/2\rfloor}$. With $t$ earlier occurrences of the edited pair the simultaneous threshold is $2^{\max(0,r-1-2t)}$. [Directed construction](docs/FACE-ANCHOR.md#width) · [Single event](docs/FACE-HISTORY.md#mask) · [Reduction and freezing](docs/FACE-HISTORY.md#host)

**More parameter ranges**

| Model and range | Minimum births $\beta$ | Our proof |
|---|---|---|
| Ordinary graphs, $p=2,\ k\le2^q,\ d\ge5$ | $2^{d+h}$ | [Conflicts and rounding](docs/FACE-CUBE.md#proof) · [English](THEOREMS.md#cube) |
| $k=3,\ d=1,\ q\ge2$ | **6** for partite hypergraphs with $p\ge3$, **7** for ordinary graphs, **8** for partite graphs | [Why parts matter](docs/FACE-CUBE.md#three) |
| $s$-partite $p$-uniform hypergraphs, fixed $p,q,k$ and sufficiently large $d$ | $c\,m^d$ with $m=\lceil k^{1/q}\rceil$. Computing $c$ takes only $q$ coordinates | [Starting rank](docs/FACE-KERNEL.md#result) · [Closed forms](docs/FACE-KERNEL.md#formula) · [English](THEOREMS.md#kernel) |

**One number connects three complexity axes.** Below $\beta$, every old membership at this level freezes. At $\beta$ with zero losses, static membership and one-step promotion are P-complete. Uniform NC decomposition would imply P = NC. Online promotion flags face a conditional square-root lower bound under OMv. [Costs and reductions](docs/FACE-CUBE.md#cost) · [Freezing the other ranks](docs/RANK-ISOLATION.md#theorem) · [Model transfers](docs/FACE-COPIES.md#transfer)

**Ordinary and partite graph proofs.** Lean checks [binary rounding](Lean/Incidence/FaceCube.lean), [the promotion bound and saturation by step five](Lean/Incidence/FaceDyadic.lean) and [section counting lemmas](Lean/Incidence/FaceKernel.lean). The matching constructions, full stabilization theorem and complexity reductions have written proofs. [Graph checks](scripts/check_face_cube.py) · [Partite solver](scripts/check_face_kernel.py) · [Open questions](ATLAS.md#open)

<a name="rank-cap"></a>

### What makes a batch of hyperedges hard?

**Our projection theorem.** Split the vertices in two. For a family with minimal obstructions of size at most $r$, the intersection of at most $r$ simpler projections recovers each target projection. This gives a [parallel static algorithm](docs/RANK-CAP.md#split) and a [lower bound on the number of actual changes](docs/EDIT-DEGREE.md#charge). Both use the extension arcs of the same face incidence graph. [English proof outline](THEOREMS.md#rank-cap)

The budget query lists every answer if there are at most $K$ and signals overflow otherwise. The batch query counts births and losses together. Fix the uniform rank $r\ge3$. A vertex's **edit degree** counts only the changed records containing it.

| Query | Fixed budget | Polynomial budget |
|---|---|---|
| Static maximal hypercliques or one insertion | [AC⁰](docs/KNOWN-GAP.md#static) | [$\mathrm{NC}^{2r-1}$](docs/RANK-CAP.md#result) |
| Any batch with bounded edit degree | [AC⁰](docs/EDIT-DEGREE.md#fixed) | [$\mathrm{NC}^{2r-1}$](docs/EDIT-DEGREE.md#upper) |
| Growing edit degree | [Conditional bounds for $K=1$](docs/EDIT-GROWTH.md#transfer) | [Size and depth](docs/EDIT-GROWTH.md#upper) |
| One unbounded vertex, all others edited at most once | [Overflow at $K=1$ is NP-complete](docs/EDIT-DEGREE.md#star) | [NP-hard with one birth and three frozen peeling labels](docs/EDIT-DEGREE.md#result) |
| Maximal k-plexes, fixed $k$, any batch | [AC⁰](docs/KNOWN-GAP.md#apply) | [$\mathrm{NC}^{2k+1}$ and polynomial joint delay](docs/KNOWN-GAP.md#defect) |

For instance, at rank three, any matching of inserted triples admits the parallel algorithm. Letting the triples share a single vertex suffices to encode SAT. NC⁵ budget circuits coexist with a [conditional quadratic output bound](docs/FIBER-RANK.md#dual).

[Lean join](Lean/Enumeration/RankJoin.lean) · [Counting](Lean/Enumeration/RankCharge.lean) · [SAT](Lean/Enumeration/StarBatch.lean) · [List completion](Lean/Enumeration/KnownGap.lean) · [Defects](Lean/Enumeration/DefectRegion.lean) · [Rank tests](scripts/check_rank_cap.py) · [Star tests](scripts/check_star_batch.py) · [Fixed budgets](scripts/check_constant_cap.py) · [Defect tests](scripts/check_defect_delta.py)

<a name="net-route"></a>

### When can we list the changes without listing all old solutions?

**Our extension theorem.** Compare two explicit snapshots on the same vertices. Report every lost and new maximal solution exactly once, in any order. Write $D$ for their total number. A budget query lists all $D$ answers if $D\le K$ and reports overflow otherwise, for polynomially bounded $K$. [English proof outline](THEOREMS.md#net-route) · [中文证明](docs/NET-ROUTE.md#result)

| Arbitrary batches | Sequential enumeration | Parallel budget query |
|---|---|---|
| Ordinary, bidirected, multipartite and balanced cliques | [Joint polynomial delay and space](docs/NET-ROUTE.md#criterion) | [NC³](docs/NET-CAP.md#split) |
| Induced transitive tournaments | [Same guarantee via a cut in the order](docs/NET-ROUTE.md#walk) | [NC⁴](docs/NET-CAP.md#pivot) |
| Interval cliques with a frequency threshold | [Same guarantee including both endpoints](docs/NET-ROUTE.md#time) | [NC³](docs/NET-CAP.md#apply) |
| Closed bicliques allowing empty shores | [Polynomial delay and space on either side](docs/NET.md#biclique) | [NC²](docs/NET-CAP.md#rows) |
| Uniform hypercliques, fixed $r\ge3$ | [One birth and exactly one loss per satisfying assignment](docs/SUN-BATCH.md#sat) | [Deciding $D>1$ is NP-complete](docs/SUN-BATCH.md#result) |

[For a fixed budget](docs/KNOWN-GAP.md#apply) the first four rows admit AC⁰, with fixed frequency in the interval row.

**A second restriction on the last row.** Insert records sharing $r-2$ vertices with disjoint remaining pairs. The hardness survives [three frozen peeling labels](docs/SUN-BATCH.md#freeze). Sharing $r-1$ vertices [reduces the delay question to static transversal enumeration](docs/SUN-BATCH.md#cover). At rank three the [quadratic exponent](docs/FIBER-RANK.md#transfer) is conditionally optimal.

[Lean path argument](Lean/Enumeration/NetRoute.lean) · [Regions](Lean/Enumeration/NetRegion.lean) · [Intervals](Lean/Enumeration/NetSpan.lean) · [Merge](Lean/Enumeration/NetMerge.lean) · [SAT correspondence](Lean/Enumeration/SunBatch.lean) · [Enumeration tests](scripts/check_net_route.py) · [Hypergraph tests](scripts/check_sun_batch.py)

### Can the same window hide two different computations?

**Our result for one event per tick.** Slide a fixed-width window one tick at a time. Its aggregate graph and every maximal clique can stay identical. Only one radius and one threshold can change on surviving events. We can choose whether Core or Truss carries the computation. [English theorem](THEOREMS.md#slide) · [中文证明](docs/SLIDE.md#result)

| Radius and target | Static membership and one-step change | Online maintenance |
|---|---|---|
| Fixed radius, Core and Truss | [NC¹ via boundary tables](docs/SLIDE.md#band) | [Worst-case O(1) change flag](docs/SLIDE.md#queue) |
| One sixth of window width, Core level 2 | [NL-complete](docs/SLIDE-CORE.md#two) | [All Truss labels frozen](docs/SLIDE-CORE.md#cost) |
| Same radius, Core level ≥3 | [P-complete](docs/SLIDE-CORE.md#gate) | [All Truss labels frozen](docs/SLIDE-CORE.md#result) |
| Same radius, Truss support ≥2 | [P-complete](docs/SLIDE.md#proof) | [All Core labels frozen](docs/SLIDE.md#core) |

For the last three rows, [OMv rules out truly sub-square-root updates](docs/SLIDE.md#cost) even charging only histories with every surviving label frozen. The width grows with input size. [Lean composition](Lean/Incidence/BandPeel.lean) · [Lean timing](Lean/Temporal/SlideClock.lean) · [Boundary tests](scripts/check_band_peel.py) · [Core tests](scripts/check_slide_core.py) · [Truss tests](scripts/check_slide.py)

### How many sign flips suffice with one lost and one new balanced clique?

Flip $t$ signs together, preserving each flipped edge's raw support. With old labels, detecting any change at a fixed Truss level $k\ge2$ is [in AC⁰ for $t\le k$](docs/BATCH-CAP.md#upper) and [P-complete at $k+1$](docs/BATCH-CAP.md#star). If every flipped edge that actually changes triangle witnesses has raw support at most $k$, the boundary moves to [$k+2$](docs/BATCH-CAP.md#tight). [General test](docs/BATCH-CAP.md#test) · [English theorem](THEOREMS.md#batch-cap) · [Lean](Lean/Incidence/BatchCap.lean) · [Tests](scripts/check_batch_cap.py)

### Can an edit hide a computation without changing support counts?

**Our witness exchange theorem.** Use the same incidence graph for a sign flip and an event retiming. Hold the edited object's triangle count fixed. The answer depends on which old labels the algorithm receives and which labels it must compare. [Theorem in English](THEOREMS.md#exchange) · [中文证明](docs/EXCHANGE.md#result)

For a sign flip, $D$ counts lost plus born maximal balanced cliques. Each row asks whether any Truss label changes. Fix support $k\ge2$.

| What the algorithm gets and checks | Easy range | First P-complete examples |
|---|---|---|
| Graph only, all levels | $D\le2$ frozen | [$D=3$, raw support $k$](docs/EXCHANGE.md#probe) |
| Correct old labels, all levels | [$D\le3$, check one layer](docs/EXCHANGE.md#test) | [$D=4$, raw support $k$](docs/EXCHANGE.md#signed) |
| Correct old labels, only level $k$, raw support $k+1$ | $D\le2$ frozen | [$D=3$, the pivot drops a higher level](docs/EXCHANGE.md#three) |
| Correct old labels, retime one event, all radii | No changed triangle witnesses | [One replacement at radius 3](docs/EXCHANGE.md#time) |

In the temporal construction all Core labels and all maximal cliques over the full horizon stay fixed. Only one Truss threshold at one radius can change. [Shared feedback construction](docs/EXCHANGE.md#host) · [Online bounds and FIFO](docs/EXCHANGE.md#cost) · [Lean table test](Lean/Incidence/Exchange.lean) · [Lean switch](Lean/Incidence/LiteralSwitch.lean) · [Tests](scripts/check_exchange.py) · [Proof scope](docs/EXCHANGE.md#audit)

### What makes a small change computationally hard?

**Our two-pass test for arbitrary positive quotas.** Every missing group of colors can demand a different number of witnesses. First peel only new objects. Then exempt just the old objects in the remaining new witnesses and test how much support they can obtain together. A shortfall identifies where a circuit can enter the graph. For full cliques, replacement vertices can supply additional support. [Theorem](THEOREMS.md#quota) · [Test](docs/QUOTA.md#test) · [Full cliques](docs/QUOTA.md#common)

**One example separates graph types and ranks.** Take objects one point larger than the inserted record. Require $d\ge2$ witnesses for one group of $h$ colors disjoint from the record, and one for every other group. Keep at least one spare color and lose no maximal face. In every model the first possible promotion costs $d$ births. The table counts the births at which the global promotion flag with old bits becomes P-complete.

| Face model | Add one or two colors | Add three or more |
|---|---|---|
| [Ordinary, balanced or simultaneous clique](docs/QUOTA-COUNT.md#jump) | $2d$ | $d+1$ |
| [Transitive tournament or record rank ≥3](docs/QUOTA.md#transfer) | $d+1$ | $d+1$ |

At the stated budget [all other positive profiles at these ranks can freeze](docs/QUOTA.md#isolate). [Static, dynamic and parallel consequences](docs/QUOTA.md#cost) · [When full births are forbidden](docs/QUOTA-COUNT.md#star) · [Proof status](docs/QUOTA.md#audit)

### One incidence graph, three complexity questions

**Our result for arbitrary rank gaps.** Assign one color to each of $p$ parts. A face uses each color at most once and has every size-$e$ subset recorded. A full face uses all colors. A short face misses at least one.

Keep an $r$-face if **every** set of $h$ missing colors extends it to an active $(r+h)$-face. All $r$-subsets of an active face must survive. Insert one record with zero maximal face losses. An old promotion occurs when a previously existing object starts surviving. For $e\le r+h<p$ the first possible old promotion costs exactly **$\max(1,r-e+2)$ maximal face births**. [中文证明](docs/GAP.md#result) · [Theorem and scope](THEOREMS.md#gap)

| What can change? | Example with six parts, edge records, triples extended by two colors |
|---|---|
| At most two births | [All old target bits freeze](docs/GAP.md#cover). |
| Three births | [Two full cliques and one short clique](docs/GAP.md#switch) can encode circuit evaluation. [All scalar levels can freeze](docs/GAP.md#freeze), including Core and Truss. |
| Full cliques must also freeze | [Eight births are necessary and sufficient](docs/GAP-SHORT.md#cycle). The extra cost can differ by an unbounded amount across graph types. |

At the sharp budget, static membership and one-step promotion are P-complete. The three-part unit vertex core on ordinary graphs is the [NL-complete exception](docs/GAP.md#three). Both cases have an [online lower bound under OMv](docs/GAP.md#cost). [Proof status](docs/GAP.md#audit)

### When can an old table tell us whether anything changes?

**Our general test.** For an insertion in a keyed incidence graph, exempt old objects and peel only new ones. Collect the old objects involved in the new witnesses that remain usable. If all collected objects are guaranteed to survive after the edit, looking up their old bits decides whether any old object gains membership. The same test gives every new object's answer. [Theorem](docs/KEYED.md#port) · [Lean proof](Lean/Incidence/KeyedPort.lean)

**Three thresholds from one test.** Peel triangles in a five-part graph. In each missing part, require enough vertices extending a triangle to a four-clique whose triangles all survive. Insert one edge with zero losses. Fix the other three demands at $(1,2,1)$. Every entry below counts newly born maximal cliques.

| Endpoint demands | First new survivor $\beta$ | First old promotion $\alpha$ | P-completeness budget $\gamma$ for the global flag with an old table |
|---|---|---|---|
| $(1,1)$ | 2 | 2 | [4](docs/PART-LINK.md#examples) |
| $(2,1)$ | 2 | 2 | [2](docs/PART-LINK.md#host) |

In the first row two births can change old answers, yet the flag is in uniform AC⁰ through three births. Raising just one endpoint demand lets two births encode a circuit. [Derivation and reproducible examples](docs/PART-LINK.md#examples)

For every fixed $r\ge3,p\ge r+2$ and positive profile, finite search on the common neighborhood determines all three budgets. At all ones they are $(1,r,r)$. At $\gamma$, static membership and one-step promotion are P-complete, all other positive profiles can freeze, and online updates face a conditional square-root barrier under OMv. [Classification](docs/PART-LINK.md#result) · [English theorem](THEOREMS.md#part-link) · [Verification scope](docs/PART-LINK.md#audit)

**An unbounded gap across graph types.** Keep both endpoint demands at 1 and set the other three to $(1,d,1)$, $d\ge2$. The first old promotion costs $d$ births in all four models. The global flag threshold is **$2d$ for ordinary, balanced and simultaneous cliques, but $d+1$ for transitive tournaments**. One directed cycle removes exactly the support that the circuit needs to test. [Proof and solver](docs/PART-LINK.md#gap) · [Model restrictions](docs/PART-LINK.md#transfer)

### Can one coordinate carry the computation while all others freeze?

**Yes.** Insert one edge in a tripartite graph. Exactly one maximal triangle is born, with no losses. All old core numbers and edge truss labels freeze. Yet detecting whether any **vertex** enters triangle support two is P-complete. [From three edge types to three vertex types](docs/RANK-ISOLATION.md#host)

**Our theorem.** Consider $p$-uniform hypergraphs with clique number at most $s$, including ordinary graphs at $p=2$. We also treat the $s$-partite restriction. Write $(i,j)$ for $i$-faces jointly supported by $j$-faces. Fix a target $(r,s)$ and support $k\ge2$. Among new witnesses, check support only on objects containing the inserted record. Let $\beta$ be the fewest maximal births allowing a witness to survive this local peeling. [Statement](docs/RANK-ISOLATION.md#theorem) · [English guide](THEOREMS.md#isolation) · [Finite search](docs/FACE-BRANCH.md#local)

- **Below $\beta$**, all old memberships at the target level freeze, even allowing losses.
- **At $\beta$**, except for the [ordinary 2-core](docs/BIPARTITE.md#low), static membership is P-complete, so a uniform NC decomposition would imply P = NC. Detecting any promotion is also P-complete even with zero losses and all old target labels supplied. Under OMv the online flag faces a square-root barrier even when time is charged only on histories with all old target labels frozen.
- **Simultaneous freezing** holds for every fixed $k\ge2$ and every rank gap. All other coordinates with $p\le j\le s,1\le i<j$ can retain every old label, even when the target changes. [Proof](docs/RANK-ISOLATION.md#freeze)

**Why can one target change independently?** Fix $p,s,k$ and the input class. Starting at $r=p$, the minimum number of births $\beta_r$ needed for a first promotion increases strictly with object rank. At a minimum site, at most $\max(p,k-1)$ shared replacement points suffice to protect the higher ranks while preserving the computation at the target. [Strict growth](docs/FACE-COPIES.md#drop) · [Counterexamples and repair](docs/FACE-COPIES.md#example) · [Scalar transfers to ordered, signed and single-time inputs](docs/FACE-COPIES.md#transfer)

**Exact values at support two.** One birth suffices if $p>r$. Otherwise set $b=p-1$ in general and $b=1$ under the partite restriction. Write $r+1-p=ub+a$ with $0\le a<b$. Then

$$\beta=(b+1)^u(a+1).$$

The same construction minimizes [new faces at every rank](docs/RANK-ISOLATION.md#profile) simultaneously. At support three with $s=r+2,r=p+1$, five restrictions give **4, 5, 6, 7 and 8** births. We adapt [earlier face-counting methods](docs/REFERENCES.md) to local support and turn a minimum instance into a computational reduction. [Proof plan](docs/INCIDENCE.md#plan)

The linear threshold below allows larger maximal cliques and asks about a change at any level.

### How many vertices meet all the triangles?

**Measure two quantities on one face incidence graph.** Let $h$ be the minimum number of vertices meeting every triangle and $d$ the maximum number of triangles containing one edge. Support-two Truss membership is in L if $h\le2$ or $d\le2$, and L-complete even with both bounds. At **$h=d=3$ it is P-complete**. Detecting any old promotion remains P-complete with all old labels supplied, every core number fixed at 4, exactly two maximal clique births and no losses. [Theorem and proof](docs/HUBS.md#boundary) · [English guide](THEOREMS.md#hubs)

The same row and column construction works for ordinary cores, signed and temporal support, and **directed Truss without reverse arcs**. Even the smallest positive pair $(1,1)$ is P-complete, with one maximal transitive tournament born. [Transfers and input costs](docs/HUB-TRANSFER.md#input)

### What can one insertion compute?

**Our reduction.** Take an explicit monotone support system and ask whether a designated object survives. Even with cyclic dependencies, several demands and duplicate witnesses per key, we reduce this question to a change in multipartite Truss labels on a four-part graph. One edge insertion creates **one maximal clique and loses none**. For bounded thresholds the construction is linear in the explicit support table. Each shared input bit can be enabled by one insertion. [Theorem and scope](THEOREMS.md#universal) · [Seven encodings](docs/KEYED.md#model) · [Proof plan](docs/INCIDENCE.md#plan)

**Same graph, same edit, different answers.** Total triangle support leaves every old edge label frozen. Count by the third vertex’s part instead, listing the edited parts first. Given the old membership table at $(2,1,1,1)$, detecting any promotion is in AC⁰ while testing a designated edge is P-complete. At $(3,1,1,1)$ even the global flag is P-complete. [Full classification](docs/ONE-BIRTH.md#classification)

**Any positive profile can carry the computation.** Fix at least four parts and a positive multipartite Truss vector $t$. Let $d$ be the largest demand outside the edited pair of parts. With $\max(2,d)$ maximal births and no losses, static membership and one-step promotion are P-complete. Even given complete old positive tables, the reduction can freeze every other positive Truss profile, all positive Core labels and every scalar clique-support rank. [Theorem and scope](docs/PART-BUDGET.md#result) · [English](THEOREMS.md#part-budget)

For $d\ge2$ this is the minimum budget permitting any old promotion at $t$. At all ones, one birth forces freezing and two suffice. Two missing colors let an edge test two inputs separately, with feedback controlling the whole circuit. [How four colors implement gates](docs/PART-BUDGET.md#circuit)

### From freezing to the general reduction

**Sharp boundary for uniform ranks.** Insert one missing $p$-edge in a uniform hypergraph, including ordinary graphs when $p=2$. Fix $2\le p\le s,\;1\le r<s$. If no maximal clique is lost, the first birth count that permits **any old $(r,s)$ label to change** is

$$B_{\min}=\max(1,r-p+2).$$

For an ordinary edge insertion this gives **1** for Core, **2** for edges supported by triangles and **3** for triangles supported by four-cliques. Write $b=\max(1,p-r)$. For $p>r$ every actual insertion reaches the boundary or exceeds it.

**Three thresholds for typed vertices.** Count colors in the inserted edge $e$, object $r$ and each witness $s^a$, with $e\le r\le s^a$. A color grows if any witness needs more of it than the object does. Let $d$ be the minimum of $r_i-e_i$ over growing colors and $D$ the minimum over growing colors used by the edit. If the edit touches none, old labels always freeze. Otherwise assume [same-color replacement](docs/COLOR.md#model). In each new maximal clique, removing any vertex of the inserted edge must allow an outside vertex of that color to take its place in the old graph.

For **every uniform rank** $p\ge2$, the first birth count permitting an old label to change is $T$.

$$U=d+2+\max(0,d+2-p),\qquad V=D+2,\qquad T=\min(U,V).$$

For ordinary graphs this gives $T=\min(D+2,2d+2)$. The two terms distinguish **where support comes from** and **what can be computed locally**. With $p=3$, $e=(3,0)$, $r=(9,3)$ and $s=(10,4)$ at level 4, seven births can change old labels. At seven the global change flag is still in AC⁰ given the old membership table. At eight it can be P-complete even with that table. [English theorem guide](THEOREMS.md#thresholds)

| What we prove | Evidence and scope |
|---|---|
| **Positive quotas.** Lean covers the boundary test, estimation with merged keys, cone restriction and full transversals. Graph realizations and complexity are paper proofs. | [KeyedDeficit](Lean/Incidence/KeyedDeficit.lean) · [QuotaCone](Lean/Multipartite/QuotaCone.lean) · [QuotaBlock](Lean/Multipartite/QuotaBlock.lean) · [QuotaTransfer](Lean/Incidence/QuotaTransfer.lean) · [Solver](scripts/check_quota_cone.py) · [Hosts](scripts/check_quota_hosts.py) · [Projection](scripts/check_quota_star.py) |
| **Unit demands at any gap.** Lean covers descent, the top readout, star projection and vertex rules. Physical hosts and complexity reductions have paper proofs. | [PartGap](Lean/Multipartite/PartGap.lean) · [GapQuota](Lean/Multipartite/GapQuota.lean) · [GapStar](Lean/Multipartite/GapStar.lean) · [GapCore](Lean/Multipartite/GapCore.lean) · [Wires](docs/GAP.md#wire) · [Tests](scripts/check_part_gap.py) · [Core](scripts/check_gap_core.py) · [Solver](scripts/check_gap_budget.py) |
| **Freezing across arbitrary rank gaps.** Lean proves the threshold drop at minimal sites, compression and expansion, port protection and freezing on the physical local hypergraph. Budget comparisons and external wiring are paper proofs. | [Growth](docs/FACE-COPIES.md#drop) · [Shared replacements](docs/FACE-COPIES.md#compression) · [Port](docs/FACE-COPIES.md#port) · [Lean incidence](Lean/Incidence/FaceCopies.lean) · [Lean hypergraph](Lean/Incidence/FaceReplica.lean) · [Tests](scripts/check_face_copies.py) · [English](THEOREMS.md#copies) |
| **Rank isolation.** Lean covers filtering, the interface from minimality, the unrestricted top coefficient lower bound, the triangle correspondence and freezing given an elimination order. The other coefficients, matching hosts and complexity arguments are paper proofs. | [Filtering](docs/RANK-ISOLATION.md#shadow) · [Lean](Lean/Incidence/FaceShadow.lean) · [Counting](docs/RANK-ISOLATION.md#profile) · [Lean](Lean/Incidence/FaceProduct.lean) · [Isolation](docs/RANK-ISOLATION.md#freeze) · [Lean](Lean/Incidence/FaceGuard.lean) · [Physical tests](scripts/check_face_shadow.py) |
| **Complexity at the first promotion.** A local optimum controls freezing and hardness for maximal witnesses. Lean covers extraction, branching and exchange. Circuit wiring and timing are paper proofs. | [Counting](docs/FACE-BRANCH.md#count) · [Construction](docs/FACE-BRANCH.md#host) · [Costs](docs/FACE-BRANCH.md#cost) · [Cover size](docs/FACE-BRANCH.md#width) · [Lean](Lean/Incidence/FaceBranch.lean) · [Products](scripts/check_face_branch.py) · [Interfaces](scripts/check_face_port.py) |
| **Two flags on fully frozen histories.** With two independent covering vertices, at most two triangles per edge and at most one loss, the level-two flag takes worst-case O(1). The full-label flag still has a conditional square-root barrier under OMv. | [Algorithm and lower bound](docs/HUB-ONLINE.md#history) · [Lean](Lean/Peeling/HubHistory.lean) · [Tests](scripts/check_hub_history.py) |
| **Two structural parameters.** Three covering vertices suffice for cyclic computation. At every fixed support $k\ge3$, the minimum feasible cover size $k$ already allows P-completeness. | [Two vertices](docs/HUBS.md#easy) · [Lean](Lean/Peeling/HubTruss.lean) · [Three vertices](docs/HUBS.md#host) · [Lean](Lean/Peeling/ThreeHub.lean) · [Higher levels](docs/HUBS.md#higher) · [Tests](scripts/check_hub_lifts.py) |
| **Online separation.** With two covering vertices and at most two triangles per edge, zero losses allow logarithmic time. With one loss and only level two frozen, the level-two flag has a conditional square-root barrier. | [Model and algorithms](docs/HUB-ONLINE.md#table) · [Sampling reduction](docs/HUB-ONLINE.md#lower) · [Exhaustive tests](scripts/check_hub_boundary.py) |
| **One arc insertion.** Directed Truss flags are P-complete at every fixed positive threshold pair. Negative instances freeze all old labels including zero coordinates. | [Orientation and padding](docs/HUB-TRANSFER.md#directed) · [Lean orientation lemmas](Lean/Peeling/HubOrientation.lean) · [Graph tests](scripts/check_hub_truss.py) · [Higher thresholds](scripts/check_hub_direction.py) |
| **Multiple demands and distinct keys.** A boundary theorem for mixed edits and a reduction that preserves cycles. | [Boundary proof](docs/KEYED.md#boundary) · [Reduction](docs/KEYED.md#compiler) · [Lean for the boundary and guard](Lean/Incidence/Keyed.lean) · [Tests](scripts/check_keyed.py) |
| **Tag replacement and edge roles** | [TagOrbit](Lean/Incidence/TagOrbit.lean) · [TagCone](Lean/Incidence/TagCone.lean) · [TagWalk](Lean/Incidence/TagWalk.lean) · [TagWire](Lean/Incidence/TagWire.lean) · [RoleCone](Lean/Incidence/RoleCone.lean) · [Tags](docs/TAG-CHANNELS.md#scope) · [Roles](docs/ROLE-CONE.md#scope) |
| **Rank projection and frozen records** | [FrozenSlots](Lean/Incidence/FrozenSlots.lean) · [AnchorSpectrum](Lean/Incidence/AnchorSpectrum.lean) · [Scope](docs/FROZEN-RANK.md#scope) |
| **Demand reduction and temporal stars** | [DemandCycle](Lean/Incidence/DemandCycle.lean) · [StarWindow](Lean/Incidence/StarWindow.lean) · [Scope](docs/CORE-CHANNELS.md#scope) |
| **Path peeling, strict gains and amortized snapshots** | [PathPeel](Lean/Incidence/PathPeel.lean) · [PathGain](Lean/Incidence/PathGain.lean) · [ProbeSnapshot](Lean/Incidence/ProbeSnapshot.lean) |
| **Clique counts and simultaneous freezing** | [FrozenOrder](Lean/Incidence/FrozenOrder.lean) · [FrozenPattern](Lean/Incidence/FrozenPattern.lean) · [FrozenSpectrum](Lean/Incidence/FrozenSpectrum.lean) |
| **Frozen levels and uniqueness of births** | [FrozenDense](Lean/Incidence/FrozenDense.lean) · [FrozenFlag](Lean/Incidence/FrozenFlag.lean) |
| **Links and neighbourhood codes** | [LinkCopy](Lean/Incidence/LinkCopy.lean) · [LinkRows](Lean/Incidence/LinkRows.lean) · [LinkKernel](Lean/Incidence/LinkKernel.lean) · [LinkQuery](Lean/Incidence/LinkQuery.lean) |
| **Lifting, peeling, scheduling and matrix tests** | [LinkLift](Lean/Incidence/LinkLift.lean) · [LinkPeel](Lean/Incidence/LinkPeel.lean) · [LinkFibre](Lean/Incidence/LinkFibre.lean) · [LinkMatrix](Lean/Incidence/LinkMatrix.lean) |
| **Successive copies, matrix cells and local projection.** | [TwinCache](Lean/Incidence/TwinCache.lean) · [WingHistory](Lean/Incidence/WingHistory.lean) · [TwinThreshold](Lean/Incidence/TwinThreshold.lean) · [StarHistory](Lean/Incidence/StarHistory.lean) · [TwinProduct](Lean/Incidence/TwinProduct.lean) · [TwinLocal](Lean/Incidence/TwinLocal.lean) · [TwinBirth](Lean/Incidence/TwinBirth.lean) |
| **Exceptions and the intersection switch.** | [PinRead](Lean/Incidence/PinRead.lean) · [LostIndex](Lean/Incidence/LostIndex.lean) · [Proof](docs/PINS.md#pin) |
| **Two global butterfly tests.** | [TwinWing](Lean/Incidence/TwinWing.lean) · [TwinWingRaw](Lean/Incidence/TwinWingRaw.lean) · [Proof](docs/PINS.md#wing) |
| **Two demands. The physical reduction is a written proof.** | [TwinSink](Lean/Incidence/TwinSink.lean) · [Proof](docs/PINS.md#directed) |
| **Compression and mixed edits.** | [CloneSupport](Lean/Incidence/CloneSupport.lean) · [Proof](docs/CLONES.md#read) |
| **Two Core queries and exact hub projections.** | [CloneCore](Lean/Incidence/CloneCore.lean) · [CloneCone](Lean/Incidence/CloneCone.lean) · [Proof](docs/CLONES.md#cone) |
| **Two rotations, maximality and level certificates.** | [CloneFlow](Lean/Incidence/CloneFlow.lean) · [CloneFacet](Lean/Incidence/CloneFacet.lean) · [Proof](docs/CLONES.md#facets) |
| **Exact product for multiple demands and distinct tags.** | [RowKeys](Lean/Incidence/RowKeys.lean) · [TagProduct](Lean/Incidence/TagProduct.lean) · [TagCut](Lean/Incidence/TagCut.lean) · [Proof](docs/TAGGED.md#product) |
| **Physical edits and sharp budgets.** | [TagHost](Lean/Incidence/TagHost.lean) · [TagBudget](Lean/Incidence/TagBudget.lean) · [TagSharp](Lean/Incidence/TagSharp.lean) · [Proof](docs/TAGGED.md#budget) |
| **Substitutions, freezing and recovery.** | [TagTwin](Lean/Incidence/TagTwin.lean) · [TagCopy](Lean/Incidence/TagCopy.lean) · [TagLookup](Lean/Incidence/TagLookup.lean) · [Proof](docs/TAGGED.md#read) |
| **Marked slices and three counters. Complexity reductions and time bounds have written proofs.** | [TagLift](Lean/Incidence/TagLift.lean) · [TagCount](Lean/Incidence/TagCount.lean) · [TagPartner](Lean/Incidence/TagPartner.lean) · [Proof](docs/TAGGED.md#online) |
| **From a local certificate to a real promotion. Greatest stable family and pre-edit bound.** | [FaceThin](Lean/Incidence/FaceThin.lean) · [FaceAdjoin](Lean/Incidence/FaceAdjoin.lean) · [FaceInsert](Lean/Incidence/FaceInsert.lean) · [Proof](docs/FACE-LIFT.md#star) |
| **Uniform records, arc insertion and transfer across models.** | [FaceGlobal](Lean/Incidence/FaceGlobal.lean) · [FaceOriented](Lean/Incidence/FaceOriented.lean) · [FaceBudget](Lean/Incidence/FaceBudget.lean) · [Proof](docs/FACE-LIFT.md#models) |
| **One arc attains three optima. Six separate uniform realizations.** | [FaceJoint](Lean/Incidence/FaceJoint.lean) · [Proof](docs/FACE-LIFT.md#host) |
| **Support profiles and the bounded search.** | [FaceShortage](Lean/Incidence/FaceShortage.lean) · [FaceProfileCore](Lean/Incidence/FaceProfileCore.lean) · [§3](docs/FACE-PROFILE.md#reduce) |
| **Isolated components and polynomial onset.** | [FaceIsolated](Lean/Incidence/FaceIsolated.lean) · [FaceOnset](Lean/Incidence/FaceOnset.lean) · [§4](docs/FACE-PROFILE.md#onset) |
| **Width two and three.** Exact powers for ordinary cliques and the 18-birth minimum. | [FaceEighteenWidth](Lean/Incidence/FaceEighteenWidth.lean) · [FaceBand](Lean/Incidence/FaceBand.lean) · [Proof](docs/FACE-LEVELS.md#uniform) |
| **Middle vertex lemma.** From an arc insertion to 21 births and a matching local tournament. | [FaceMiddle](Lean/Incidence/FaceMiddle.lean) · [FaceTwentyOne](Lean/Incidence/FaceTwentyOne.lean) · [FacePaley](Lean/Incidence/FacePaley.lean) · [Proof](docs/FACE-LEVELS.md#middle) |
| **Directed growth.** Integral parity bound, ordered products and the three local profiles. | [FaceInteger](Lean/Incidence/FaceInteger.lean) · [FaceSeries](Lean/Incidence/FaceSeries.lean) · [FaceThreeLevels](Lean/Incidence/FaceThreeLevels.lean) · [Proof](docs/FACE-LEVELS.md#audit) |
| **Exchange counting.** Lower bound from an old promotion. | [FaceMean](Lean/Incidence/FaceMean.lean) · [FaceWeight](Lean/Incidence/FaceWeight.lean) · [FaceReturns](Lean/Incidence/FaceReturns.lean) · [FaceVolume](Lean/Incidence/FaceVolume.lean) · [FaceSwaps](Lean/Incidence/FaceSwaps.lean) · [Proof](docs/FACE-SWAPS.md#lower) |
| **Local construction.** All gaps and exact multiples. | [FaceComplete](Lean/Incidence/FaceComplete.lean) · [FaceLayers](Lean/Incidence/FaceLayers.lean) · [Proof](docs/FACE-SWAPS.md#build) |
| **Directed exchanges.** Count sources after fixing points. | [FaceRoute](Lean/Incidence/FaceRoute.lean) · [FaceCharge](Lean/Incidence/FaceCharge.lean) · [FaceDouble](Lean/Incidence/FaceDouble.lean) · [FaceReveal](Lean/Incidence/FaceReveal.lean) · [Proof](docs/FACE-SWAPS.md#directed) |
| **Transitive tournaments.** Parity and the lower bound from an arc insertion. | [FaceSlot](Lean/Incidence/FaceSlot.lean) · [FaceOrder](Lean/Incidence/FaceOrder.lean) · [FaceRidge](Lean/Incidence/FaceRidge.lean) · [FaceDirectedRate](Lean/Incidence/FaceDirectedRate.lean) · [Proof](docs/FACE-SWAPS.md#directed) |
| **Width-three lower bounds.** From promotion to the odd-depth improvement. | [FaceTernary](Lean/Incidence/FaceTernary.lean) · [FaceTight](Lean/Incidence/FaceTight.lean) · [FaceFork](Lean/Incidence/FaceFork.lean) · [FacePeriod](Lean/Incidence/FacePeriod.lean) · [Proof](docs/FACE-PERIOD.md#induction) |
| **All widths.** Support of the product and local uniform realization. | [FaceCapacity](Lean/Incidence/FaceCapacity.lean) · [Proof](docs/FACE-PERIOD.md#blocks) |
| **Conflict groups.** Count active rows when no group of the required size exists. | [FaceConflict](Lean/Incidence/FaceConflict.lean) · [FacePrivate](Lean/Incidence/FacePrivate.lean) · [FaceScarce](Lean/Incidence/FaceScarce.lean) · [Proof](docs/FACE-GROWTH.md#scarce) |
| **Interactions.** Account for short facets, missed groups and choices blocked by other groups. | [FaceFacetGrowth](Lean/Incidence/FaceFacetGrowth.lean) · [FaceSelect](Lean/Incidence/FaceSelect.lean) · [FaceTouch](Lean/Incidence/FaceTouch.lean) · [Proof](docs/FACE-GROWTH.md#groups) |
| **Stabilization.** Bound the residual size and derive stabilization from the recurrence. The graph assembly and closed formulas are written proofs. | [FaceResidue](Lean/Incidence/FaceResidue.lean) · [FaceEventual](Lean/Incidence/FaceEventual.lean) · [Proof](docs/FACE-GROWTH.md#kernel) |
| **Point support.** Exchange without duplicate rows and realize the ceiling at all supports. | [FaceBalance](Lean/Incidence/FaceBalance.lean) · [FaceOne](Lean/Incidence/FaceOne.lean) · [Proof](docs/FACE-BALANCE.md#exchange) |
| **Width cost.** Charge one more point and certify the sharp width criterion with two extra points. | [FaceLocalDensity](Lean/Incidence/FaceLocalDensity.lean) · [FaceTwoExtra](Lean/Incidence/FaceTwoExtra.lean) · [Proof](docs/FACE-BALANCE.md#two) |
| **Incidence counting.** Point degrees and the lower bound at each new rank. | [FaceSlice](Lean/Incidence/FaceSlice.lean) · [FaceMass](Lean/Incidence/FaceMass.lean) · [FaceFront](Lean/Incidence/FaceFront.lean) · [FaceShadowSize](Lean/Incidence/FaceShadowSize.lean) · [Proof](docs/FACE-PACKING.md#count) |
| **Equality.** The full link and the width needed to realize it. | [FaceComplete](Lean/Incidence/FaceComplete.lean) · [FaceSpread](Lean/Incidence/FaceSpread.lean) · [FaceBinomial](Lean/Incidence/FaceBinomial.lean) · [Proof](docs/FACE-PACKING.md#rigid) |
| **Packing.** Compression to a fixed number of points and the converse for physical records. | [FacePack](Lean/Incidence/FacePack.lean) · [FaceCompress](Lean/Incidence/FaceCompress.lean) · [FacePacking](Lean/Incidence/FacePacking.lean) · [Proof](docs/FACE-PACKING.md#packing) |
| **Beyond the density condition.** Two complementary five-cycles attain 25 births at support seven. | [FaceRowCheck](Lean/Incidence/FaceRowCheck.lean) · [FaceOmissions](Lean/Incidence/FaceOmissions.lean) · [Nine consecutive support values](docs/FACE-PACKING.md#examples) |
| **Orientation.** Two independent sets give the lower bound. A cyclic orientation realizes the external optimum. | [FaceSides](Lean/Incidence/FaceSides.lean) · [FaceOrientation](Lean/Incidence/FaceOrientation.lean) · [FaceCycleHost](Lean/Incidence/FaceCycleHost.lean) · [FaceCyclic](Lean/Incidence/FaceCyclic.lean) · [Proof](docs/FACE-PACKING.md#models) |
| **Arity transfer.** Lean checks link preservation, minimum arity, the width test, and the old interface and higher-rank exclusion at the support-three budget. | [FaceLink](Lean/Incidence/FaceLink.lean) · [FaceRecode](Lean/Incidence/FaceRecode.lean) · [FaceWidth](Lean/Incidence/FaceWidth.lean) · [FaceWidthPort](Lean/Incidence/FaceWidthPort.lean) · [Scope](docs/FACE-WIDTH.md#audit) |
| **Pinning and the square condition.** Lean derives the lower bound from a promotion and proves the pairing constraint at equality. | [FaceSlope](Lean/Incidence/FaceSlope.lean) · [FaceJump](Lean/Incidence/FaceJump.lean) · [FacePairing](Lean/Incidence/FacePairing.lean) · [FaceParity](Lean/Incidence/FaceParity.lean) · [FaceSquare](Lean/Incidence/FaceSquare.lean) |
| **Matching constructions and exact values.** Lean checks products, cycles, the Fano block, uniform records and the total maximal birth count. | [FaceBlocks](Lean/Incidence/FaceBlocks.lean) · [FaceBuild](Lean/Incidence/FaceBuild.lean) · [FaceRing](Lean/Incidence/FaceRing.lean) · [FaceCycles](Lean/Incidence/FaceCycles.lean) · [FaceExact](Lean/Incidence/FaceExact.lean) · [Scope](docs/FACE-JUMP.md#audit) |
| **Support three at all ranks.** Lean derives the counting lower bound from an old promotion. The row above gives local constructions. Wiring and complexity reductions have written proofs. | [FaceRate](Lean/Incidence/FaceRate.lean) · [FaceRows](Lean/Incidence/FaceRows.lean) · [FaceCluster](Lean/Incidence/FaceCluster.lean) · [FaceComponents](Lean/Incidence/FaceComponents.lean) · [FaceThree](Lean/Incidence/FaceThree.lean) · [Declaration map](docs/FACE-COMPONENTS.md#lean) |
| **Critical depth and width three.** Critical counts and an independent odd-depth proof. | [FaceDeficit](Lean/Incidence/FaceDeficit.lean) · [FaceCritical](Lean/Incidence/FaceCritical.lean) · [FaceMix](Lean/Incidence/FaceMix.lean) · [FaceColumns](Lean/Incidence/FaceColumns.lean) · [FaceEighteen](Lean/Incidence/FaceEighteen.lean) · [FaceOdd](Lean/Incidence/FaceOdd.lean) · [Tests](scripts/check_face_odd.py) |
| **Scalar thresholds across models.** Lean checks directed filtering, the local recurrence, three-point obstruction bounds, temporal pinning and deduplication. Physical wiring and complexity are written proofs. | [Interface](docs/FACE-ANCHOR.md#host) · [FaceAnchor](Lean/Incidence/FaceAnchor.lean) · [FaceLocal](Lean/Incidence/FaceLocal.lean) · [FaceTriple](Lean/Incidence/FaceTriple.lean) · [FaceHistory](Lean/Incidence/FaceHistory.lean) · [Oriented and uniform hosts](scripts/check_face_anchor.py) · [Events](scripts/check_face_history.py) |
| **Recovering new witnesses.** Lean covers arbitrary signs and simultaneous cliques. The three ordered intervals for directed inputs are a paper proof. | [Transfer](docs/PART-LINK.md#transfer) · [Lean](Lean/Incidence/LocalFlag.lean) · [Tests](scripts/check_local_flag.py) |
| **Old tables and higher ranks.** Lean proves the general test, its face specialization, product rigidity and the full-cover lemma. Deficits, physical wiring and costs have paper proofs. | [Test](docs/PART-LINK.md#test) · [Lean](Lean/Multipartite/PartLink.lean) · [Equality](docs/PART-LINK.md#rigid) · [Lean](Lean/Multipartite/PartRigid.lean) · [Circuit](docs/PART-LINK.md#host) · [Profile isolation](docs/PART-LINK.md#isolate) · [Costs](docs/PART-LINK.md#cost) · [Solver and tests](scripts/check_part_link.py) |
| **Multipartite profile isolation.** Lean covers the product bound, exact counts, protection conditions and the logical circuit correspondence. Physical wiring, full tables and complexity are paper proofs. | [Counting](docs/PART-BUDGET.md#count) · [Lean](Lean/Multipartite/PartProduct.lean) · [Switch](docs/PART-BUDGET.md#switch) · [Lean](Lean/Multipartite/PartBudget.lean) · [Freezing](docs/PART-BUDGET.md#freeze) · [Lean](Lean/Multipartite/PartShield.lean) · [Logic](Lean/Multipartite/PartStrip.lean) · [Tests](scripts/check_part_budget.py) |
| **Multiple object types.** The result extends to fixed $r$-cliques in at least $r+2$ parts. At the low threshold, frozen streams take O(1) per supplied facet or O(√N) amortized per raw edge, with a matching conditional exponent under OMv. | [Local theorem](docs/ONE-BIRTH.md#local) · [Lean](Lean/Multipartite/PartFaces.lean) · [Physical construction](docs/ONE-BIRTH.md#host) · [Online proof](docs/ONE-BIRTH.md#online) · [Graph tests](scripts/check_one_birth.py) · [Stream tests](scripts/check_one_stream.py) |
| **Uniform ranks below the boundary.** With no losses, all old labels freeze. Even with losses, each new object's label is the largest support it gets from a single containing clique. | [Proof and AC⁰ consequence](docs/INCIDENCE.md#theorem) · [Lean theorem](Lean/Incidence/FaceBarrier.lean) · [Counting](Lean/Incidence/FaceCount.lean) · [Finite tests](scripts/check_faces.py) |
| Static membership is P-complete at every fixed level $k\ge b+3$. **At the uniform-rank boundary** with no losses, one-edit change is P-complete too. The online flag has a conditional square-root barrier under OMv. | [Physical construction](docs/PORTS.md) · [Single edit](docs/PORTS.md#static) · [Online reduction](docs/PORTS.md#online) · [Lean under port hypotheses](Lean/Incidence/PortTransfer.lean) · [Tests](scripts/check_incidence.py) · [Feedback](docs/COLOR-HARD.md#switch) |
| **Below U**, a new object survives exactly when one new maximal clique containing it meets every demand. **At T**, a change becomes possible under same-color replacement. | [Proof](docs/SHARP.md#count) · [Lean](Lean/Incidence/ColorSharp.lean) · [Matching examples](docs/ATTAIN.md#one) · [Old labels](docs/ATTAIN.md#two) |
| **Below V**, peeling on the union of the new cliques’ face families suffices to test the flag given old membership. **At V**, even that flag can be P-complete. | [Local proof](docs/SHARP.md#star) · [Lean](Lean/Incidence/ColorLocal.lean) · [AC⁰ circuits](docs/SHARP.md#parallel) · [Feedback and OMv](docs/ATTAIN.md#feedback) · [Tests](scripts/check_color_star.py) |
| **One change or two?** With one witness profile, $B=U<V$ and the old table, detecting any change is in AC⁰. Detecting a second change or querying a designated old object can be P-complete at the same level. The online bound allows exactly one promotion per negative step. | [Proof and conditional online bound](docs/ATTAIN.md#query) · [Checks](scripts/check_color_star.py) |
| **Single support demand.** Same-color replacement and zero losses can give different thresholds. | [Comparison](docs/COLOR.md#boundary) · [Graph case](Lean/Incidence/ColorGraph.lean) · [Constructions](docs/COLOR-HARD.md) · [Tests](scripts/check_colored.py) |
| **Multiple support requirements.** Under the stated budgets, a new object survives exactly when one maximal face containing it meets every requirement. Old membership can be recomputed on the old graph by forcing certain objects to stay. | [Proof and AC⁰ flag](docs/COLOR.md#pins) · [Counting](Lean/Incidence/ColorCount.lean) · [Descent](Lean/Incidence/ColorLayer.lean) · [Recomputation](Lean/Incidence/ColorEdit.lean) · [Exhaustive checks](scripts/check_color_layer.py) |
| **Reverse direction.** How much can maximal cliques change under frozen Core and Truss labels? | [Exact extremum in the manuscript](#papers) · [Lean](Lean/Extremal/SaturationExact.lean) · [Three frozen hypergraph labels](docs/UNIFORM-SEAL.md) |
| **Bipartite graphs.** With one birth per insertion and a fixed list of rectangle sizes, flag updates cost O(1) on all-negative histories after polynomial preprocessing. | [Endpoint test](docs/COLOR.md#rectangles) · [Full support-two Bitruss maintenance](docs/BISTREAM.md) · [Four-birth lower bound](docs/BIPARTITE.md#switch) |

These results link changes in maximal solutions to peeling complexity. [Nucleus decomposition](https://sariyuce.com/papers/tweb17.pdf) supplies the earlier support framework. We distinguish our proofs from [cited results](docs/REFERENCES.md) and make no priority claim. The [seven-model comparison](docs/INCIDENCE.md#scope) gives counterexamples to a direct transfer. The [proof plan](docs/INCIDENCE.md#plan) identifies which directed, signed, temporal and typed models still need a transfer theorem.

The matrices below track **seven graph types, three families and three complexity axes**. For details see the [notes](docs/README.md), [theorem map](THEOREMS.md) and [Lean guide](Lean/README.md). Most research notes are in Chinese.

### Reading the matrices

- **Static and parallel** refer to the same decision problem. For peeling, query one object at the indicated fixed threshold. Full decomposition gives these answers. [P barrier](ATLAS.md#models) means a uniform NC algorithm would imply P = NC. See [general work and depth bounds](ATLAS.md#peeling-cost).
- **Dynamic** defaults to exact online insertions after polynomial preprocessing. A sign batch is atomic. A window slide compares only surviving events. **Frozen LB** rules out simultaneously achieving update $O(N^{1/2-\varepsilon})$ and final query $O(N^{1-\varepsilon})$ for any fixed ε > 0, even when the time guarantee applies only to histories with no old label changes. **Existence LB** uses the same exponents for pattern detection without that promise. Both are conditional on [OMv, via OuMv Theorem 2.7](https://arxiv.org/pdf/1511.06773#page=14). N bounds vertices plus relation records. A **flag** asks whether any old membership or label changed.
- A result link gives a proof or reduction. The last column links selected Lean lemmas and relevant papers. External papers may supply a definition or a starting problem. The [full atlas](ATLAS.md) specifies reductions, parameter domains and [open questions](ATLAS.md#open).

<a name="core"></a>

## 1. Core

For hyperedges allowed to shrink, see [the coloured incidence model](#star-quotas). The uniform hypergraph row below uses whole hyperedges.

The [four-case rule](#port-states) covers fixed two-ended port quotas, including asymmetric type matrices. [Proof and examples](docs/PORT-STATES.md#example)

A vertex survives when enough neighbors survive. Directed and multipartite variants impose several requirements. In the temporal rows, the objects are events.

[Seven batch models](docs/CAUSES.md#models) · [Recognizing small certificates](docs/CAUSES.md#peeling) · [Online cost](docs/CAUSES.md#online)

| Graph | Static membership | Dynamic maintenance | Parallel | Lean and literature |
|---|---|---|---|---|
| Undirected | [2 is L-complete](docs/BIPARTITE.md#low) · [3 is P-complete](ATLAS.md#core-hardness) · [Fixed budget](docs/MENU-SHIFT.md#weight) · [Response forest](docs/CORE-FOREST.md#image) · [Adaptive recovery PSPACE-complete](docs/CHAIN-DEPTH.md#result) | [2 polylogarithmic](docs/BIPARTITE.md#low) · [3 frozen LB](docs/ONLINE.md#hosts) · [Two query thresholds](docs/CLONES.md#core) · [Online twins](docs/TWIN-STREAM.md#gates) · [Path lower bound](docs/PATH-MATRIX.md#core) · [Peer thresholds](docs/CORE-CHANNELS.md#scalar) · [One peer, fixed reads](docs/TREE-PROBES.md#lower) · [All ranks frozen](docs/RIDGE-STREAM.md#freeze) · [Frozen at three births](docs/FORK.md#freeze) · [Frozen parity](docs/WINDOWS.md#cone) · [One changing bit](docs/STAR-PAIR.md#online) · [Input budget](docs/HIGH-CORE.md#result) · [Path bound](docs/HIGH-CORE.md#time) · [Overlap budget](docs/TRACE-BUDGET.md#result) · [Layer selection](docs/PROBE-COVER.md#packets) · [Exact recovery](docs/EXACT-PROBES.md#scalar) · [Both directions](docs/CORE-FOREST.md#cuts) · [Simultaneous lift](docs/CORE-FOREST.md#lift) | [2 in NC²](docs/BIPARTITE.md#low) · [3 P barrier](ATLAS.md#core-hardness) · [All old levels](docs/PINS.md#tables) · [One edit](docs/CORE-CHANNELS.md#one) · [Support parity](docs/WINDOWS.md#parallel) · [Batch choice](docs/STAR-PAIR.md#patterns) · [Round budgets](docs/BATCH-GAME.md#scalar) · [Scalar rounds](docs/CORE-FOREST.md#result) | [Lean](Lean/Peeling/SilentCore.lean) · [Anderson–Mayr][am] · [Couto–Fernandes][cf] · [Tree query review](docs/PRIORITY.md#tree-probes) · [Preload review](docs/PRIORITY.md#ridge-stream) · [History bound](docs/PRIORITY.md#fork) · [Induced tests](docs/PRIORITY.md#windows) · [Shared star](docs/PRIORITY.md#star-pair) · [Edge sharing](docs/PRIORITY.md#high-core) · [Input patterns](docs/PRIORITY.md#trace-budget) · [Layer selection](docs/PRIORITY.md#probe-cover) · [Exact recovery](docs/PRIORITY.md#exact-probes) · [Round budgets](docs/PRIORITY.md#batch-game) · [Fixed budget](docs/PRIORITY.md#menu-shift) · [Forest](docs/PRIORITY.md#core-forest) · [Thresholds](docs/PRIORITY.md#chain-depth) · [Individual probes](docs/CUBE-DEPTH.md#hosts) |
| Directed | [Unit pair NL-complete, other positive pairs P-complete](docs/CORE-CHANNELS.md#static) · [One-way quotas](docs/QUOTA-FLOW.md#result) · [Fixed budget](docs/MENU-SHIFT.md#weight) | [Unit target LB](docs/GAP.md#cost) · [Frozen LB](ATLAS.md#directed) · [Path lower bound](docs/PATH-MATRIX.md#core) · [Peer thresholds](docs/CORE-CHANNELS.md#typed) · [One-way quotas](docs/QUOTA-FLOW.md#forest) · [Arc budget](docs/ARC-BUDGET.md#degree) · [Layer selection](docs/PROBE-COVER.md#pairs) · [Exact recovery](docs/EXACT-PROBES.md#degree) | [Unit pair in NC², P barrier otherwise](docs/CORE-CHANNELS.md#static) · [One edit](docs/CORE-CHANNELS.md#one) · [One-way quotas](docs/QUOTA-FLOW.md#upper) · [Batch tests](docs/ARC-BUDGET.md#cost) · [Round budgets](docs/BATCH-GAME.md#degree) · [One record](docs/MENU-SHIFT.md#degree) | [Lean](Lean/Directed/DirectedFreeze.lean) · [base problem][cf] · [Scope](docs/PRIORITY.md#quota-flow) · [Arc budget](docs/PRIORITY.md#arc-budget) · [Layer selection](docs/PRIORITY.md#probe-cover) · [Exact recovery](docs/PRIORITY.md#exact-probes) · [Round budgets](docs/PRIORITY.md#batch-game) · [One record](docs/PRIORITY.md#menu-shift) · [Individual probes](docs/CUBE-DEPTH.md#hosts) |
| Bipartite | [One threshold 1 in AC⁰, (2,2) L-complete](docs/BIPARTITE.md#low) · [other positive pairs P-complete](docs/BIPARTITE.md#core) · [Oriented pairs](docs/QUOTA-FLOW.md#circuit) · [Coloured incidence](docs/STAR-QUOTAS.md#result) | [(2,2) polylogarithmic](docs/BIPARTITE.md#low) · [higher pairs frozen LB](docs/BIPARTITE.md#core) · [Twin columns](docs/CLONES.md#raw) · [Online twins](docs/TWIN-STREAM.md#gates) · [Path lower bound](docs/PATH-MATRIX.md#core) · [Peer thresholds](docs/CORE-CHANNELS.md#ports) · [Oriented pairs](docs/QUOTA-FLOW.md#lower) · [Half threshold](docs/STAR-QUOTAS.md#half) · [Two-peer cut for fixed reads](docs/TREE-PROBES.md#lower) · [Frozen endpoint stars](docs/SPARSE-STREAM.md#stars) · [One record](docs/SINGLE-INPUT.md#quota) · [Layer selection](docs/PROBE-COVER.md#fringe) · [Exact recovery](docs/EXACT-PROBES.md#degree) | [Low pairs in NC²](docs/BIPARTITE.md#low) · [higher P barrier](docs/BIPARTITE.md#core) · [One edit](docs/CORE-CHANNELS.md#one) · [Oriented pairs](docs/QUOTA-FLOW.md#result) · [Peer cuts](docs/STAR-QUOTAS.md#parallel) · [Round budgets](docs/BATCH-GAME.md#degree) | [Lean](Lean/Bipartite/BiCoreBoundary.lean) · [Prop. 6][cf] · [Scope](docs/PRIORITY.md#quota-flow) · [Incidence review](docs/PRIORITY.md#star-quotas) · [Tree query review](docs/PRIORITY.md#tree-probes) · [History review](docs/PRIORITY.md#sparse-stream) · [Joint queries](docs/PRIORITY.md#single-input) · [Layer selection](docs/PRIORITY.md#probe-cover) · [Exact recovery](docs/PRIORITY.md#exact-probes) · [Round budgets](docs/PRIORITY.md#batch-game) · [Individual probes](docs/CUBE-DEPTH.md#hosts) |
| Multipartite | [All ones, 3 parts NL-complete, ≥4 P-complete](docs/GAP.md#core) · [Any nonunit positive profile in ≥3 parts P-complete](docs/QUOTA.md#vertex) · [Three parts (1,1,2) P-complete](docs/POSITIVE.md#core) · [Mutual support](docs/MUTUAL.md#result) · [Asymmetric matrix](docs/PORT-STATES.md#result) · [Positive type graphs](docs/TYPE-KERNEL.md#trim) · [Mixed quotas](docs/MIXED-PORTS.md#blocks) | [Unit target LB](docs/GAP.md#cost) · [Positive profiles frozen LB](docs/POSITIVE.md#time) · [Path lower bound](docs/PATH-MATRIX.md#core) · [Peer thresholds](docs/CORE-CHANNELS.md#typed) · [Shared cuts](docs/MUTUAL.md#online) · [Maximum quota switches](docs/PORT-STATES.md#online) · [Exact peer cuts](docs/TYPE-KERNEL.md#result) · [Membership cuts](docs/MIXED-PORTS.md#online) · [Joint counts](docs/THREE-PROFILES.md#core) · [Layer selection](docs/PROBE-COVER.md#index) · [Exact recovery](docs/EXACT-PROBES.md#parts) | [NL case in NC²](docs/GAP.md#three) · [P barrier](docs/POSITIVE.md#core) · [One edit](docs/CORE-CHANNELS.md#one) · [Cycle rank](docs/MUTUAL.md#gates) · [Four cases](docs/PORT-STATES.md#upper) · [Circuit controls](docs/TYPE-KERNEL.md#wires) · [Five tasks](docs/MIXED-PORTS.md#parallel) · [Batch tests](docs/THREE-PROFILES.md#cost) · [Round budgets](docs/BATCH-GAME.md#parts) | [Lean](Lean/Multipartite/PartCircuit.lean) · [circuit problem][cvp] · [Prior work](docs/PRIORITY.md#mutual) · [Ports](docs/PRIORITY.md#port-states) · [Type graph review](docs/PRIORITY.md#type-kernel) · [Mixed ports review](docs/PRIORITY.md#mixed-ports) · [Joint counts](docs/PRIORITY.md#three-profiles) · [Layer selection](docs/PRIORITY.md#probe-cover) · [Exact recovery](docs/PRIORITY.md#exact-probes) · [Round budgets](docs/PRIORITY.md#batch-game) · [Individual probes](docs/CUBE-DEPTH.md#hosts) |
| Temporal | [Radius ≥1, level 2 NL-complete](docs/TEMPORAL.md#reachability) · [≥3 P-complete](docs/TEMPORAL.md#core) · [unit-rate windows](docs/SLIDE-CORE.md#result) · [Fixed budget](docs/MENU-SHIFT.md#weight) · [All levels](docs/INTERVAL-PEEL.md#events) | [All radii frozen LB](docs/TEMPORAL.md#time) · [fixed radius O(1)](docs/SLIDE.md#queue) · [growing radius LB](docs/SLIDE-CORE.md#cost) · [Path lower bound](docs/PATH-MATRIX.md#core) · [Peer thresholds](docs/CORE-CHANNELS.md#time) · [All radii with one birth](docs/TIME-KEYS.md#online) · [Input budget](docs/HIGH-CORE.md#result) · [Path bound](docs/HIGH-CORE.md#time) · [One record](docs/SINGLE-INPUT.md#time) · [Layer selection](docs/PROBE-COVER.md#time) · [Exact recovery](docs/EXACT-PROBES.md#degree) · [Radius and rate](docs/WINDOW-FOLD.md#cost) | [2 in NC²](docs/TEMPORAL.md#reachability) · [≥3 P barrier](docs/TEMPORAL.md#core) · [unit rate, fixed radius NC¹](docs/SLIDE.md#band) · [One edit](docs/CORE-CHANNELS.md#parallel) · [Round budgets](docs/BATCH-GAME.md#degree) · [One record](docs/MENU-SHIFT.md#degree) · [Batch scales](docs/WINDOW-FOLD.md#upper) | [Lean](Lean/Temporal/TimeWire.lean) · [event model][events] · [Edge sharing](docs/PRIORITY.md#high-core) · [Joint queries](docs/PRIORITY.md#single-input) · [Layer selection](docs/PRIORITY.md#probe-cover) · [Exact recovery](docs/PRIORITY.md#exact-probes) · [Round budgets](docs/PRIORITY.md#batch-game) · [One record](docs/PRIORITY.md#menu-shift) · [Individual probes](docs/CUBE-DEPTH.md#hosts) · [Rates](docs/PRIORITY.md#window-fold) · [Interval costs](docs/PRIORITY.md#interval-peel) |
| Signed | [Unit pair NL-complete, other positive pairs P-complete](docs/CORE-CHANNELS.md#static) | [Frozen LB](ATLAS.md#signed) · [Path lower bound](docs/PATH-MATRIX.md#core) · [Peer thresholds](docs/CORE-CHANNELS.md#typed) · [One record](docs/SINGLE-INPUT.md#signed) · [Layer selection](docs/PROBE-COVER.md#pairs) · [Exact recovery](docs/EXACT-PROBES.md#degree) | [Unit pair in NC², P barrier otherwise](docs/CORE-CHANNELS.md#static) · [One edit](docs/CORE-CHANNELS.md#one) · [Round budgets](docs/BATCH-GAME.md#degree) | [Lean](Lean/Multipartite/ProfileAxis.lean) · [negative caps][caps] · [Joint queries](docs/PRIORITY.md#single-input) · [Layer selection](docs/PRIORITY.md#probe-cover) · [Exact recovery](docs/PRIORITY.md#exact-probes) · [Round budgets](docs/PRIORITY.md#batch-game) · [Individual probes](docs/CUBE-DEPTH.md#hosts) |
| Uniform hypergraph | [Induced degree ≥2 P-complete](docs/UNIFORM.md#core) · [rank isolation](docs/RANK-ISOLATION.md#host) · [One-way anchors](docs/QUOTA-FLOW.md#rank) · [Batch choice](docs/TRACE-BUDGET.md#cost) · [Fixed budget](docs/MENU-SHIFT.md#weight) · [Response forest](docs/CORE-FOREST.md#image) · [Adaptive recovery PSPACE-complete](docs/CHAIN-DEPTH.md#result) | [Frozen LB with one birth](docs/UNIFORM.md#time) · [growth by rank](docs/RANK-ISOLATION.md#profile) · [Path lower bound](docs/PATH-MATRIX.md#core) · [Peer thresholds](docs/CORE-CHANNELS.md#ports) · [One-way anchors](docs/QUOTA-FLOW.md#rank) · [Degree batching](docs/CONTACT-FILTERS.md#sparse) · [All ranks frozen](docs/RIDGE-STREAM.md#freeze) · [Frozen at three births](docs/FORK.md#lift) · [Frozen examples](docs/SECTIONS.md#ice) · [Frozen hosts](docs/COUPLES.md#ice) · [Frozen parity](docs/WINDOWS.md#cone) · [Frozen under joint hardness](docs/BLEND.md#freeze) · [All ranks frozen](docs/RANK-SWITCH.md#freeze) · [Frozen core with a linear gap](docs/QUIET.md#freeze) · [Rank five](docs/FIVE.md#freeze) · [Rank boundary](docs/SIX.md#result) · [Loss threshold](docs/FAN.md#result) · [Overlap budget](docs/TRACE-BUDGET.md#degree) · [Layer selection](docs/PROBE-COVER.md#packets) · [Exact recovery](docs/EXACT-PROBES.md#scalar) · [Both directions](docs/CORE-FOREST.md#cuts) | [P barrier](docs/UNIFORM.md#results) · [One edit](docs/CORE-CHANNELS.md#one) · [One-way anchors](docs/QUOTA-FLOW.md#rank) · [Support parity](docs/WINDOWS.md#parallel) · [Round budgets](docs/BATCH-GAME.md#scalar) · [Four outputs](docs/MENU-SHIFT.md#four) · [Scalar rounds](docs/CORE-FOREST.md#result) | [Lean](Lean/Peeling/GateFamily.lean) · [circuit problem][cvp] · [Shape review](docs/PRIORITY.md#contact-filters) · [Preload review](docs/PRIORITY.md#ridge-stream) · [History bound](docs/PRIORITY.md#fork) · [Sections](docs/PRIORITY.md#sections) · [Activation](docs/PRIORITY.md#couples) · [Induced tests](docs/PRIORITY.md#windows) · [Joint support](docs/PRIORITY.md#blend) · [Rank boundary](docs/PRIORITY.md#rank-switch) · [Global gap](docs/PRIORITY.md#quiet) · [Three promotions](docs/PRIORITY.md#five) · [Six-uniform](docs/PRIORITY.md#six) · [Subsumed faces](docs/PRIORITY.md#fan) · [Input patterns](docs/PRIORITY.md#trace-budget) · [Layer selection](docs/PRIORITY.md#probe-cover) · [Exact recovery](docs/PRIORITY.md#exact-probes) · [Round budgets](docs/PRIORITY.md#batch-game) · [Four outputs](docs/PRIORITY.md#menu-shift) · [Forest](docs/PRIORITY.md#core-forest) · [Thresholds](docs/PRIORITY.md#chain-depth) · [Individual probes](docs/CUBE-DEPTH.md#hosts) |

<a name="truss"></a>

## 2. Truss

For marked triangles and butterflies, [both ends can receive support from one record](docs/PORT-STATES.md#transfer).

A surviving edge needs enough complete motifs among the surviving edges. Thresholds count support directly. For a triangle truss, support 3 corresponds to 5 under the plus-two convention.

[Seven batch models](docs/CAUSES.md#models) · [Recognizing small certificates](docs/CAUSES.md#peeling) · [Online cost](docs/CAUSES.md#online)

| Graph | Static membership | Dynamic maintenance | Parallel | Lean and literature |
|---|---|---|---|---|
| Undirected | [Support ≥2 P-complete](docs/HUBS.md#hard) · [Keyed support ≥3](docs/TAGGED.md#hard) · [Two tags](docs/TAG-CHANNELS.md#result) · [Typed support two](docs/PAIR-CLASSES.md#result) · [Typed quotas](docs/ROLE-PRODUCT.md#circuit) · [Overlapping roles](docs/COVER-FAMILY.md#probe) · [Total quotas](docs/TOTAL-QUOTA.md#result) · [Two thresholds](docs/PEER-LAYERS.md#result) · [Port triangle](docs/QUOTA-FLOW.md#ports) · [Persistent-edge lift](docs/CHAIN-DEPTH.md#host) | [Frozen LB and small-cover algorithms](docs/HUB-ONLINE.md#table) · [earlier host](docs/ONLINE.md#two) · [Keyed updates with swaps](docs/TAGGED.md#online) · [Twin threshold](docs/CLONES.md#cone) · [Online twins](docs/TWIN-STREAM.md#matrix) · [Path lower bound](docs/PATH-MATRIX.md#peel) · [Sample criterion](docs/TAG-CHANNELS.md#copy) · [Typed updates and peers](docs/PAIR-CLASSES.md#matrix) · [Only second types inserted](docs/FROZEN-PRODUCT.md#result) · [Doubled pairs](docs/EVENT-PRODUCT.md#local) · [Weighted link rollback](docs/EVENT-INDEX.md#trace) · [Typed quotas](docs/ROLE-PRODUCT.md#online) · [Overlapping roles](docs/COVER-FAMILY.md#online) · [Total quotas](docs/TOTAL-QUOTA.md#upper) · [Two thresholds](docs/PEER-LAYERS.md#matrix) · [Port triangle](docs/QUOTA-FLOW.md#online) · [Support two on tree instances](docs/TREE-PROBES.md#graph) · [New simplex level](docs/RIDGE-STREAM.md#result) · [Frozen at three births](docs/FORK.md#freeze) · [Frozen parity](docs/WINDOWS.md#cone) · [One changing bit](docs/STAR-PAIR.md#online) · [Input budget](docs/HIGH-CORE.md#result) · [Path bound](docs/HIGH-CORE.md#time) · [Overlap budget](docs/TRACE-BUDGET.md#result) · [Layer selection](docs/PROBE-COVER.md#support) · [Exact recovery](docs/EXACT-PROBES.md#support) · [Simultaneous lift](docs/CORE-FOREST.md#lift) | [L vs P at support 2](docs/HUBS.md#boundary) · [AC⁰ with swaps and old table](docs/TAGGED.md#read) · [One peer at 2, global with old table L-complete](docs/TWIN-STREAM.md#low) · [Designated P-complete](docs/TAG-CHANNELS.md#remote) · [Repeated records](docs/TIME-KEYS.md#link) · [Typed receivers](docs/ROOTED.md#reduce) · [Typed quotas](docs/ROLE-PRODUCT.md#switch) · [Overlapping roles](docs/COVER-FAMILY.md#matching) · [Total quotas](docs/TOTAL-QUOTA.md#event) · [Two thresholds](docs/PEER-LAYERS.md#parallel) · [Port triangle](docs/QUOTA-FLOW.md#result) · [One birth](docs/RIDGE-STREAM.md#read) · [Support parity](docs/WINDOWS.md#parallel) · [Batch choice](docs/STAR-PAIR.md#patterns) · [Round budgets](docs/BATCH-GAME.md#support) · [Round projection](docs/CORE-FOREST.md#lift) | [Lean](Lean/Peeling/ThreeHub.lean) · [support 3](docs/MATRIX.md#triangle) · [Lean](Lean/Online/TwoBirthOnline.lean) · [Prop. 4][cf] · [Lean lookup](Lean/Incidence/TagLookup.lean) · [Scope](docs/PRIORITY.md#quota-flow) · [Tree query review](docs/PRIORITY.md#tree-probes) · [Preload review](docs/PRIORITY.md#ridge-stream) · [History bound](docs/PRIORITY.md#fork) · [Induced tests](docs/PRIORITY.md#windows) · [Shared star](docs/PRIORITY.md#star-pair) · [Edge sharing](docs/PRIORITY.md#high-core) · [Input patterns](docs/PRIORITY.md#trace-budget) · [Layer selection](docs/PRIORITY.md#probe-cover) · [Exact recovery](docs/PRIORITY.md#exact-probes) · [Round budgets](docs/PRIORITY.md#batch-game) · [Forest](docs/PRIORITY.md#core-forest) · [Thresholds](docs/PRIORITY.md#chain-depth) · [Individual probes](docs/CUBE-DEPTH.md#hosts) |
| Directed | [Fixed positive pairs P-complete](docs/HUB-TRANSFER.md#directed) · [Role gates](docs/ROLE-CONE.md#gates) · [Timed cycle and flow](docs/TIME-KEYS.md#roles) | [Single-arc frozen LB](docs/HUB-TRANSFER.md#directed) · [seven layers](ATLAS.md#oriented) · [One arc with old bits](docs/CLONES.md#flow) · [Online twins](docs/TWIN-STREAM.md#transfer) · [Path lower bound](docs/PATH-MATRIX.md#peel) · [All positive pairs](docs/ROLE-CONE.md#online) · [Timed guards](docs/TIME-KEYS.md#online) · [Arc budget](docs/ARC-BUDGET.md#support) · [Layer selection](docs/PROBE-COVER.md#support) · [Exact recovery](docs/EXACT-PROBES.md#support) | [P barrier from (1,1)](docs/HUB-TRANSFER.md#directed) · [All threshold pairs](docs/PINS.md#directed) · [All pairs with old table](docs/ROLE-CONE.md#table) · [Batch tests](docs/ARC-BUDGET.md#cost) · [Round budgets](docs/BATCH-GAME.md#support) | [Lean](Lean/Peeling/HubOrientation.lean) · [earlier lift](Lean/Directed/Layers.lean) · [D-truss model][directed] · [Arc budget](docs/PRIORITY.md#arc-budget) · [Layer selection](docs/PRIORITY.md#probe-cover) · [Exact recovery](docs/PRIORITY.md#exact-probes) · [Round budgets](docs/PRIORITY.md#batch-game) · [Individual probes](docs/CUBE-DEPTH.md#hosts) |
| Bipartite | [Butterfly 1 in AC⁰](docs/BIPARTITE.md#one) · [≥2 P-complete](docs/BIPARTITE.md#ladder) · [Marked corner](docs/QUOTA-FLOW.md#ports) | [Frozen LB](docs/BIPARTITE.md#switch) · [one birth](docs/COLOR.md#rectangles) · [full level-2 maintenance](docs/BISTREAM.md) · [worst-case threshold](docs/BITRUSS-PEAK.md#result) · [Butterfly copies](docs/CLONES.md#models) · [Online twins](docs/TWIN-STREAM.md#wing) · [Path lower bound](docs/PATH-MATRIX.md#peel) · [Marked corner](docs/QUOTA-FLOW.md#lower) · [Frozen levels](docs/SPARSE-STREAM.md#hosts) · [Raw butterfly parity](docs/WINDOWS.md#scope) · [One record](docs/SINGLE-INPUT.md#wing) · [Layer selection](docs/PROBE-COVER.md#support) · [Exact recovery](docs/EXACT-PROBES.md#support) | [1 in AC⁰](docs/BIPARTITE.md#one) · [≥2 P barrier](docs/BIPARTITE.md#ladder) · [Two queries](docs/PINS.md#wing) · [Marked corner](docs/QUOTA-FLOW.md#result) · [Round budgets](docs/BATCH-GAME.md#support) · [New edge at 3 and 4 births](docs/BIPARTITE.md#feedback-read) | [Lean](Lean/Bipartite/BiTerminal.lean) · [OMv][omv] · [Scope](docs/PRIORITY.md#quota-flow) · [History review](docs/PRIORITY.md#sparse-stream) · [Induced tests](docs/PRIORITY.md#windows) · [Joint queries](docs/PRIORITY.md#single-input) · [Layer selection](docs/PRIORITY.md#probe-cover) · [Exact recovery](docs/PRIORITY.md#exact-probes) · [Round budgets](docs/PRIORITY.md#batch-game) · [Individual probes](docs/CUBE-DEPTH.md#hosts) · [Bitruss prior work](docs/PRIORITY.md#bitruss-peak) |
| Multipartite | [Any gap and positive quotas](docs/QUOTA.md#result) · [Any gap at unit demands](docs/GAP.md#result) · [Higher ranks](docs/PART-LINK.md#result) · [Every positive profile P-complete for ≥4 parts](docs/PART-BUDGET.md#result) · [one birth](docs/ONE-BIRTH.md#static) · [Four parts](docs/ROLE-PRODUCT.md#lift) · [Four-part transfer](docs/COVER-FAMILY.md#scope) · [Four-part switch](docs/TOTAL-QUOTA.md#online) · [Three parts](docs/PEER-LAYERS.md#family) · [Typed spokes](docs/MUTUAL.md#result) | [Quota LB](docs/QUOTA.md#cost) · [Higher ranks](docs/PART-LINK.md#cost) · [Frozen LB](docs/PART-BUDGET.md#cost) · [one-birth algorithms](docs/ONE-BIRTH.md#online) · [three-part flag O(√N)](docs/POSITIVE.md#flag) · [Online twins](docs/TWIN-STREAM.md#transfer) · [Path lower bound](docs/PATH-MATRIX.md#peel) · [Four parts](docs/ROLE-PRODUCT.md#lift) · [Three parts](docs/PEER-LAYERS.md#matrix) · [Shared cuts](docs/MUTUAL.md#online) · [Joint counts](docs/THREE-PROFILES.md#support) · [Layer selection](docs/PROBE-COVER.md#cone) · [Exact recovery](docs/EXACT-PROBES.md#parts) | [Table test](docs/PART-LINK.md#test) · [One birth, AC⁰ or P-complete](docs/ONE-BIRTH.md#classification) · [full tables](docs/PART-BUDGET.md#table) · [three-part flag in AC⁰](docs/POSITIVE.md) · [Four parts](docs/ROLE-PRODUCT.md#lift) · [Three parts](docs/PEER-LAYERS.md#parallel) · [Cycle rank](docs/MUTUAL.md#gates) · [Batch tests](docs/THREE-PROFILES.md#cost) · [Round budgets](docs/BATCH-GAME.md#parts) | [Lean](Lean/Multipartite/PartFaces.lean) · [earlier construction](docs/POSITIVE.md#truss) · [Lean](Lean/Multipartite/PartCone.lean) · [circuit problem][cvp] · [Prior work](docs/PRIORITY.md#mutual) · [Joint counts](docs/PRIORITY.md#three-profiles) · [Layer selection](docs/PRIORITY.md#probe-cover) · [Exact recovery](docs/PRIORITY.md#exact-probes) · [Round budgets](docs/PRIORITY.md#batch-game) · [Individual probes](docs/CUBE-DEPTH.md#hosts) |
| Temporal | [Radius ≥2, support ≥2 P-complete](docs/TEMPORAL.md#truss) · [unit-rate windows](docs/SLIDE.md#result) · [Arbitrary type rules](docs/TIME-KEYS.md#matrix) · [One date per pair, selective support](docs/ROOTED.md#result) · [One-window event membership](docs/EVENT-PRODUCT.md#parallel) · [Two dates](docs/ROLE-PRODUCT.md#result) · [Three dates](docs/COVER-FAMILY.md#matching) · [Date types](docs/TOTAL-QUOTA.md#result) · [Fixed date table](docs/PEER-LAYERS.md#result) · [All levels](docs/INTERVAL-PEEL.md#events) | [All radii frozen LB](docs/TEMPORAL.md#time) · [retiming and FIFO](docs/EXCHANGE.md#cost) · [fixed radius O(1)](docs/SLIDE.md#queue) · [growing radius LB](docs/SLIDE.md#cost) · [Mixed edits](docs/CLONES.md#read) · [Online twins](docs/TWIN-STREAM.md#transfer) · [Path lower bound](docs/PATH-MATRIX.md#peel) · [Unconditional LB with one birth](docs/TIME-KEYS.md#online) · [Finite dates, distinct third vertices](docs/FROZEN-PRODUCT.md#grid) · [Full event triples](docs/EVENT-PRODUCT.md#result) · [Multiplicity thresholds](docs/EVENT-INDEX.md#result) · [Two dates](docs/ROLE-PRODUCT.md#online) · [Three dates](docs/COVER-FAMILY.md#online) · [Date types](docs/TOTAL-QUOTA.md#cap) · [Fixed date table](docs/PEER-LAYERS.md#cost) · [Input budget](docs/HIGH-CORE.md#result) · [Path bound](docs/HIGH-CORE.md#time) · [One record](docs/SINGLE-INPUT.md#time) · [Layer selection](docs/PROBE-COVER.md#support) · [Exact recovery](docs/EXACT-PROBES.md#support) · [Radius and rate](docs/WINDOW-FOLD.md#cost) | [P barrier](docs/TEMPORAL.md#truss) · [unit rate, fixed radius NC¹](docs/SLIDE.md#band) · [Span threshold with old bits](docs/TIME-KEYS.md#clock) · [Finite dates and selective support](docs/PAIR-CLASSES.md#walk) · [Global vs designated](docs/EVENT-PRODUCT.md#parallel) · [Repeated-event circuit](docs/EVENT-INDEX.md#lower) · [Two dates](docs/ROLE-PRODUCT.md#result) · [Three dates](docs/COVER-FAMILY.md#star) · [Date types](docs/TOTAL-QUOTA.md#point) · [Fixed date table](docs/PEER-LAYERS.md#graph) · [Round budgets](docs/BATCH-GAME.md#support) · [Batch scales](docs/WINDOW-FOLD.md#upper) | [Lean](Lean/Temporal/TimeTiles.lean) · [event model][events] · [Edge sharing](docs/PRIORITY.md#high-core) · [Joint queries](docs/PRIORITY.md#single-input) · [Layer selection](docs/PRIORITY.md#probe-cover) · [Exact recovery](docs/PRIORITY.md#exact-probes) · [Round budgets](docs/PRIORITY.md#batch-game) · [Individual probes](docs/CUBE-DEPTH.md#hosts) · [Rates](docs/PRIORITY.md#window-fold) · [Interval costs](docs/PRIORITY.md#interval-peel) |
| Signed | [Balanced support ≥2 P-complete](docs/HUB-TRANSFER.md#other) · [Both parities P-complete](docs/TIME-KEYS.md#roles) · [Two-colour receiver rules](docs/ROOTED.md#result) · [Both signs on a pair](docs/ROLE-PRODUCT.md#circuit) · [Two signs per pair](docs/TOTAL-QUOTA.md#result) | [Frozen LB](docs/HUB-TRANSFER.md#other) · [sign flips](docs/RESIGN.md#three) · [equal counts](docs/EXCHANGE.md#signed) · [batches](docs/BATCH-CAP.md#result) · [Online twins](docs/TWIN-STREAM.md#transfer) · [Path lower bound](docs/PATH-MATRIX.md#peel) · [Peer criterion](docs/TIME-KEYS.md#matrix) · [One birth, old bits](docs/ROOTED.md#pin) · [Two types per pair](docs/FROZEN-PRODUCT.md#switch) · [Both signs on a pair](docs/ROLE-PRODUCT.md#online) · [Two signs per pair](docs/TOTAL-QUOTA.md#online) · [One record](docs/SINGLE-INPUT.md#signed) · [Layer selection](docs/PROBE-COVER.md#support) · [Exact recovery](docs/EXACT-PROBES.md#support) | [P barrier](docs/HUB-TRANSFER.md#other) · [old table](docs/EXCHANGE.md#test) · [batch AC⁰](docs/BATCH-CAP.md#upper) · [Two signs per pair](docs/TIME-KEYS.md#clock) · [Binary rules at support two](docs/PAIR-CLASSES.md#result) · [Both signs on a pair](docs/ROLE-PRODUCT.md#xor) · [Two signs per pair](docs/TOTAL-QUOTA.md#event) · [Round budgets](docs/BATCH-GAME.md#support) | [Lean](Lean/Signed/SignCover.lean) · [base problem][cf] · [Joint queries](docs/PRIORITY.md#single-input) · [Layer selection](docs/PRIORITY.md#probe-cover) · [Exact recovery](docs/PRIORITY.md#exact-probes) · [Round budgets](docs/PRIORITY.md#batch-game) · [Individual probes](docs/CUBE-DEPTH.md#hosts) |
| Uniform hypergraph | [Simplex](docs/UNIFORM.md#simplex) and [intersection triangle](docs/UNIFORM.md#intersection) P-complete at ≥2 · [Keyed support ≥3](docs/TAGGED.md#hard) · [Fixed witness gaps](docs/FROZEN-RANK.md#peel) · [Support two](docs/TAG-CHANNELS.md#higher) · [All receiver rules at unit quota](docs/ROOTED.md#result) · [Typed simplex](docs/ROLE-PRODUCT.md#lift) · [Single probe](docs/COVER-FAMILY.md#scope) · [Quota lift](docs/TOTAL-QUOTA.md#online) · [Anchored encoding](docs/PEER-LAYERS.md#cost) · [Exact shape](docs/CONTACT-FILTERS.md#hard) · [Joint unit test P-complete](docs/BLEND.md#result) · [Unit thresholds](docs/RANK-SWITCH.md#result) · [Three simplices](docs/QUIET.md#contact) · [Five-uniform](docs/FIVE.md#cost) · [Six-uniform](docs/SIX.md#cost) · [Two completions](docs/FAN.md#gate) · [Batch choice](docs/TRACE-BUDGET.md#cost) | [Frozen LB with two or one births respectively](docs/UNIFORM.md#time) · [growth by rank](docs/RANK-ISOLATION.md#profile) · [Keyed updates with swaps](docs/TAGGED.md#online) · [Copy bounds](docs/CLONES.md#models) · [Online twins](docs/TWIN-STREAM.md#star) · [Path lower bound](docs/PATH-MATRIX.md#peel) · [Membership threshold](docs/FROZEN-RANK.md#peel) · [Distinct keys](docs/TAG-CHANNELS.md#stream) · [Typed record updates](docs/ROOTED.md#time) · [Repeated records across ranks](docs/PAIR-CLASSES.md#matrix) · [Typed simplex](docs/ROLE-PRODUCT.md#lift) · [Anchored encoding](docs/PEER-LAYERS.md#cost) · [Joint freezing](docs/CONTACT-FILTERS.md#result) · [Hidden promotion](docs/CONTACT-FILTERS.md#hard) · [New simplex level](docs/RIDGE-STREAM.md#result) · [Frozen at three births](docs/FORK.md#lift) · [Raw support vs births](docs/SECTIONS.md#switch) · [Raw degree](docs/COUPLES.md#degree) · [Frozen hosts](docs/COUPLES.md#ice) · [Frozen parity](docs/WINDOWS.md#cone) · [Raw counts before peeling](docs/TENSOR-BATCH.md#result) · [Frozen ranks 3 and 4](docs/BLEND.md#unit) · [Joint OMv](docs/BLEND.md#cost) · [First at five](docs/RANK-SWITCH.md#five) · [Fixed target](docs/RANK-SWITCH.md#cost) · [Global OMv](docs/QUIET.md#cost) · [Two vs three](docs/FIVE.md#cost) · [Rank boundary](docs/SIX.md#result) · [Loss threshold](docs/FAN.md#result) · [Overlap budget](docs/TRACE-BUDGET.md#simplex) · [Layer selection](docs/PROBE-COVER.md#support) · [Exact recovery](docs/EXACT-PROBES.md#support) | [Both P barriers](docs/UNIFORM.md#results) · [AC⁰ with swaps and old table](docs/TAGGED.md#read) · [Intersection thresholds](docs/PINS.md#intersection) · [Old-table threshold](docs/FROZEN-RANK.md#peel) · [Tagged gaps](docs/TAG-CHANNELS.md#anchor) · [Reachability and circuits](docs/ROOTED.md#hard) · [Typed simplex](docs/ROLE-PRODUCT.md#lift) · [Anchored encoding](docs/PEER-LAYERS.md#cost) · [Shape isolation](docs/CONTACT-FILTERS.md#hard) · [One birth](docs/RIDGE-STREAM.md#read) · [Support parity](docs/WINDOWS.md#parallel) · [Joint circuit](docs/BLEND.md#cost) · [Frozen input](docs/RANK-SWITCH.md#cost) · [Zero vs linear](docs/QUIET.md#cost) · [Global vs specified](docs/FIVE.md#rule) · [Global hardness](docs/SIX.md#cost) · [Four losses](docs/FAN.md#rule) · [Round budgets](docs/BATCH-GAME.md#support) · [Four outputs](docs/MENU-SHIFT.md#contact) | [Lean](Lean/Hypergraph/RankLift.lean) · [intersection model][hyper] · [Lean lookup](Lean/Incidence/TagLookup.lean) · [Shape review](docs/PRIORITY.md#contact-filters) · [Preload review](docs/PRIORITY.md#ridge-stream) · [History bound](docs/PRIORITY.md#fork) · [Sections](docs/PRIORITY.md#sections) · [Activation](docs/PRIORITY.md#couples) · [Induced tests](docs/PRIORITY.md#windows) · [Batching](docs/PRIORITY.md#tensor-batch) · [Joint support](docs/PRIORITY.md#blend) · [Rank boundary](docs/PRIORITY.md#rank-switch) · [Global gap](docs/PRIORITY.md#quiet) · [Three promotions](docs/PRIORITY.md#five) · [Six-uniform](docs/PRIORITY.md#six) · [Subsumed faces](docs/PRIORITY.md#fan) · [Input patterns](docs/PRIORITY.md#trace-budget) · [Layer selection](docs/PRIORITY.md#probe-cover) · [Exact recovery](docs/PRIORITY.md#exact-probes) · [Round budgets](docs/PRIORITY.md#batch-game) · [Four outputs](docs/PRIORITY.md#menu-shift) · [Individual probes](docs/CUBE-DEPTH.md#hosts) |

**Why the task matters.** With at most three closed biclique births and no losses per insertion, [maintaining all support-two memberships](docs/BISTREAM.md) with O(1) reads takes amortized $O(N^{35/72}\log N)$ on all promised streams. The [worst-case barrier](docs/BITRUSS-PEAK.md#lower) already applies at three. For amortized updates, [four births](docs/BIPARTITE.md#switch) suffice for the conditional square-root barrier. Asking about **any** level already meets that barrier at two births. See the [implementation](scripts/bitruss_stream.py).

<a name="clique"></a>

## 3. Clique

A [fixed multipartite clique representation](docs/PORT-STATES.md#clique) is possible for every root type exactly when the port state graph is acyclic.

Static existence asks for a clique of a given size. The size is part of the input in the NP-completeness column. The parallel column fixes it. The dynamic column separates small-pattern existence from the [maximal-solution birth budget](#links).

[Seven batch models](docs/CAUSES.md#models) · [Recognizing small certificates](docs/CAUSES.md#oracle) · [Online cost](docs/CAUSES.md#online)

| Graph | Static existence | Dynamic existence and counting | Parallel existence | Proof inputs and related work |
|---|---|---|---|---|
| Undirected | [Clique NP-complete](ATLAS.md#clique-transfer) · [Fixed budget](docs/MENU-SHIFT.md#weight) · [Adaptive recovery PSPACE-complete](docs/CHAIN-DEPTH.md#result) | [Triangle](ATLAS.md#clique-transfer) · [Counting under full freezing](docs/CLONES.md#facets) · [Birth threshold under full freezing](docs/TWIN-STREAM.md#birth) · [Birth budget](docs/LINK-INDEX.md#peel) · [Frozen thresholds](docs/FROZEN-FLAG.md#result) · [Higher supports](docs/FROZEN-ORDER.md#result) · [Unconditional thresholds](docs/PATH-PEEL.md#result) · [Path lower bound](docs/PATH-MATRIX.md#birth) · [Selective support and two births](docs/ROOTED.md#budget) · [All untyped cliques frozen](docs/PAIR-CLASSES.md#frozen) · [Frozen clique family online](docs/FROZEN-PRODUCT.md#cost) · [Local count with one birth](docs/TREE-PROBES.md#rows) · [Local growth exponent](docs/FACET-ROWS.md#cost) · [Bounded edits per point](docs/SPARSE-STREAM.md#index) · [Online length](docs/RIDGE-STREAM.md#models) · [Third birth](docs/FORK.md#scope) · [Activation scope](docs/COUPLES.md#scope) · [Count to IDs](docs/WINDOWS.md#scope) · [Frozen parity](docs/WINDOWS.md#cone) · [One changing bit](docs/STAR-PAIR.md#online) · [Input budget](docs/HIGH-CORE.md#result) · [Path bound](docs/HIGH-CORE.md#time) · [Overlap budget](docs/TRACE-BUDGET.md#result) · [Core alarms](docs/PROBE-COVER.md#alarm) · [Exact recovery](docs/EXACT-PROBES.md#support) · [Simultaneous lift](docs/CORE-FOREST.md#lift) | [Fixed size in AC⁰](ATLAS.md#fixed-size) · [Offline gains](docs/SPARSE-STREAM.md#trade) · [One birth](docs/RIDGE-STREAM.md#read) · [Link reconstruction](docs/SECTIONS.md#scope) · [Support parity](docs/WINDOWS.md#parallel) · [Batch choice](docs/STAR-PAIR.md#patterns) · [Round budgets](docs/BATCH-GAME.md#support) · [Scalar rounds](docs/CORE-FOREST.md#result) | [Karp][karp] · [maintenance][mc] · [Tree query review](docs/PRIORITY.md#tree-probes) · [Participation review](docs/PRIORITY.md#facet-rows) · [History review](docs/PRIORITY.md#sparse-stream) · [Preload review](docs/PRIORITY.md#ridge-stream) · [History bound](docs/PRIORITY.md#fork) · [Induced tests](docs/PRIORITY.md#windows) · [Shared star](docs/PRIORITY.md#star-pair) · [Edge sharing](docs/PRIORITY.md#high-core) · [Input patterns](docs/PRIORITY.md#trace-budget) · [Core alarms](docs/PRIORITY.md#probe-cover) · [Exact recovery](docs/PRIORITY.md#exact-probes) · [Round budgets](docs/PRIORITY.md#batch-game) · [Fixed budget](docs/PRIORITY.md#menu-shift) · [Forest](docs/PRIORITY.md#core-forest) · [Thresholds](docs/PRIORITY.md#chain-depth) · [Individual probes](docs/CUBE-DEPTH.md#hosts) |
| Directed | [Bidirected clique and induced transitive tournament NP-complete](ATLAS.md#clique-transfer) · [Fixed budget](docs/MENU-SHIFT.md#weight) | [Three vertices](ATLAS.md#clique-transfer) · [Birth budget](docs/LINK-INDEX.md#models) · [Mutual projection](docs/FROZEN-FLAG.md#models) · [Higher orders](docs/FROZEN-ORDER.md#models) · [All-rank lower bound](docs/PATH-PEEL.md#scope) · [Path lower bound](docs/PATH-MATRIX.md#birth) · [Reciprocal projection](docs/FACET-ROWS.md#models) · [Bounded edits per point](docs/SPARSE-STREAM.md#index) · [Online length](docs/RIDGE-STREAM.md#models) · [Third birth](docs/FORK.md#scope) · [Activation scope](docs/COUPLES.md#scope) · [Count to IDs](docs/WINDOWS.md#scope) · [Arc budget](docs/ARC-BUDGET.md#tests) · [Exact recovery](docs/EXACT-PROBES.md#degree) | [Fixed size in AC⁰](ATLAS.md#fixed-size) · [Offline gains](docs/SPARSE-STREAM.md#trade) · [One birth](docs/RIDGE-STREAM.md#read) · [Link reconstruction](docs/SECTIONS.md#scope) · [Batch tests](docs/ARC-BUDGET.md#cost) · [Round budgets](docs/BATCH-GAME.md#degree) · [One record](docs/MENU-SHIFT.md#degree) | [Karp][karp] · [enumeration](docs/ENUMERATION.md#delay) · [Participation review](docs/PRIORITY.md#facet-rows) · [History review](docs/PRIORITY.md#sparse-stream) · [Preload review](docs/PRIORITY.md#ridge-stream) · [History bound](docs/PRIORITY.md#fork) · [Induced tests](docs/PRIORITY.md#windows) · [Arc budget](docs/PRIORITY.md#arc-budget) · [Exact recovery](docs/PRIORITY.md#exact-probes) · [Round budgets](docs/PRIORITY.md#batch-game) · [One record](docs/PRIORITY.md#menu-shift) · [Individual probes](docs/CUBE-DEPTH.md#hosts) |
| Bipartite | [(p,q)-biclique NP-complete](ATLAS.md#biclique) | [Four-cycle](ATLAS.md#biclique) · [Birth budget](docs/LINK-INDEX.md#rectangle) · [Path lower bound](docs/PATH-MATRIX.md#birth) · [Two births and peer losses](docs/FACET-ROWS.md#rectangle) · [Local tradeoff](docs/SPARSE-STREAM.md#result) · [Positivity](docs/RIDGE-STREAM.md#models) · [Two identifiers](docs/FORK.md#scope) · [Activation scope](docs/COUPLES.md#scope) · [Count to IDs](docs/WINDOWS.md#scope) · [One record](docs/SINGLE-INPUT.md#selector) · [Exact recovery](docs/EXACT-PROBES.md#support) | [Fixed shores in AC⁰](ATLAS.md#fixed-size) · [Offline gains](docs/SPARSE-STREAM.md#trade) · [Link reconstruction](docs/SECTIONS.md#scope) · [Round budgets](docs/BATCH-GAME.md#support) | [Balanced biclique][bi] · [maintenance][mb] · [Participation review](docs/PRIORITY.md#facet-rows) · [History review](docs/PRIORITY.md#sparse-stream) · [Preload review](docs/PRIORITY.md#ridge-stream) · [History bound](docs/PRIORITY.md#fork) · [Induced tests](docs/PRIORITY.md#windows) · [Joint queries](docs/PRIORITY.md#single-input) · [Exact recovery](docs/PRIORITY.md#exact-probes) · [Round budgets](docs/PRIORITY.md#batch-game) · [Individual probes](docs/CUBE-DEPTH.md#hosts) |
| Multipartite | [Variable parts NP-complete](ATLAS.md#clique-transfer) · [Full choices](docs/MUTUAL.md#result) | [Three-part triangle](ATLAS.md#clique-transfer) · [Birth threshold under full freezing](docs/TWIN-STREAM.md#birth) · [Birth budget](docs/LINK-INDEX.md#height) · [Frozen lower bound](docs/FROZEN-FLAG.md#lower) · [Variable parts](docs/FROZEN-ORDER.md#models) · [All-rank lower bound](docs/PATH-PEEL.md#scope) · [Path lower bound](docs/PATH-MATRIX.md#birth) · [Shared cuts](docs/MUTUAL.md#online) · [Variable parts and local counts](docs/FACET-ROWS.md#models) · [Bounded edits per point](docs/SPARSE-STREAM.md#index) · [Online length](docs/RIDGE-STREAM.md#models) · [Third birth](docs/FORK.md#scope) · [Activation scope](docs/COUPLES.md#scope) · [Count to IDs](docs/WINDOWS.md#scope) · [Joint counts](docs/THREE-PROFILES.md#choices) · [Exact recovery](docs/EXACT-PROBES.md#parts) | [Fixed size in AC⁰](ATLAS.md#fixed-size) · [Frozen gap](docs/MUTUAL.md#gap) · [Offline gains](docs/SPARSE-STREAM.md#trade) · [One birth](docs/RIDGE-STREAM.md#read) · [Link reconstruction](docs/SECTIONS.md#scope) · [Batch tests](docs/THREE-PROFILES.md#cost) · [Round budgets](docs/BATCH-GAME.md#parts) | [Karp][karp] · [Prior work](docs/PRIORITY.md#mutual) · [Participation review](docs/PRIORITY.md#facet-rows) · [History review](docs/PRIORITY.md#sparse-stream) · [Preload review](docs/PRIORITY.md#ridge-stream) · [History bound](docs/PRIORITY.md#fork) · [Induced tests](docs/PRIORITY.md#windows) · [Joint counts](docs/PRIORITY.md#three-profiles) · [Exact recovery](docs/PRIORITY.md#exact-probes) · [Round budgets](docs/PRIORITY.md#batch-game) · [Individual probes](docs/CUBE-DEPTH.md#hosts) |
| Temporal | [Interval intersection](ATLAS.md#intersection) and [window frequency](docs/TEMPORAL.md#clique) NP-complete · [Fixed budget](docs/MENU-SHIFT.md#weight) | [Triangle](ATLAS.md#clique-transfer) · [Birth budget](docs/LINK-INDEX.md#models) · [Window projection](docs/FROZEN-FLAG.md#models) · [Higher orders](docs/FROZEN-ORDER.md#models) · [All-rank lower bound](docs/PATH-PEEL.md#scope) · [Path lower bound](docs/PATH-MATRIX.md#birth) · [One birth with hard peeling](docs/TIME-KEYS.md#online) · [Single timestamp](docs/FACET-ROWS.md#models) · [Bounded edits per point](docs/SPARSE-STREAM.md#index) · [Online length](docs/RIDGE-STREAM.md#models) · [Third birth](docs/FORK.md#scope) · [Activation scope](docs/COUPLES.md#scope) · [Count to IDs](docs/WINDOWS.md#scope) · [Input budget](docs/HIGH-CORE.md#result) · [Path bound](docs/HIGH-CORE.md#time) · [One record](docs/SINGLE-INPUT.md#time) · [Exact recovery](docs/EXACT-PROBES.md#degree) · [Frozen aggregate cliques](docs/WINDOW-FOLD.md#result) | [Fixed size and frequency in AC⁰](docs/TEMPORAL.md#clique) · [Offline gains](docs/SPARSE-STREAM.md#trade) · [One birth](docs/RIDGE-STREAM.md#read) · [Link reconstruction](docs/SECTIONS.md#scope) · [Round budgets](docs/BATCH-GAME.md#degree) · [One record](docs/MENU-SHIFT.md#degree) | [Lean](Lean/Temporal/SpanDelta.lean) · [window model][window] · [Participation review](docs/PRIORITY.md#facet-rows) · [History review](docs/PRIORITY.md#sparse-stream) · [Preload review](docs/PRIORITY.md#ridge-stream) · [History bound](docs/PRIORITY.md#fork) · [Induced tests](docs/PRIORITY.md#windows) · [Edge sharing](docs/PRIORITY.md#high-core) · [Joint queries](docs/PRIORITY.md#single-input) · [Exact recovery](docs/PRIORITY.md#exact-probes) · [Round budgets](docs/PRIORITY.md#batch-game) · [One record](docs/PRIORITY.md#menu-shift) · [Individual probes](docs/CUBE-DEPTH.md#hosts) · [Rates](docs/PRIORITY.md#window-fold) |
| Signed | [Balanced clique NP-complete](ATLAS.md#clique-transfer) | [Balanced triangle](ATLAS.md#clique-transfer) · [Birth budget](docs/LINK-INDEX.md#models) · [Balanced thresholds](docs/FROZEN-FLAG.md#models) · [Higher orders](docs/FROZEN-ORDER.md#models) · [All-rank lower bound](docs/PATH-PEEL.md#scope) · [Path lower bound](docs/PATH-MATRIX.md#birth) · [Two factions](docs/FACET-ROWS.md#models) · [Bounded edits per point](docs/SPARSE-STREAM.md#index) · [Online length](docs/RIDGE-STREAM.md#models) · [Third birth](docs/FORK.md#scope) · [Activation scope](docs/COUPLES.md#scope) · [Count to IDs](docs/WINDOWS.md#scope) · [One record](docs/SINGLE-INPUT.md#signed) · [Exact recovery](docs/EXACT-PROBES.md#degree) | [Fixed size in AC⁰](ATLAS.md#fixed-size) · [Offline gains](docs/SPARSE-STREAM.md#trade) · [One birth](docs/RIDGE-STREAM.md#read) · [Link reconstruction](docs/SECTIONS.md#scope) · [Round budgets](docs/BATCH-GAME.md#degree) | [Lean](Lean/Signed/SignedMax.lean) · [Karp][karp] · [Participation review](docs/PRIORITY.md#facet-rows) · [History review](docs/PRIORITY.md#sparse-stream) · [Preload review](docs/PRIORITY.md#ridge-stream) · [History bound](docs/PRIORITY.md#fork) · [Induced tests](docs/PRIORITY.md#windows) · [Joint queries](docs/PRIORITY.md#single-input) · [Exact recovery](docs/PRIORITY.md#exact-probes) · [Round budgets](docs/PRIORITY.md#batch-game) · [Individual probes](docs/CUBE-DEPTH.md#hosts) |
| Uniform hypergraph | [Fixed rank r ≥ 3 NP-complete](ATLAS.md#hyperclique) · [Fixed graph](docs/COUPLES.md#graph) · [Compatibility rows](docs/TENSOR-BATCH.md#boxes) · [Batch choice](docs/TRACE-BUDGET.md#cost) · [Fixed budget](docs/MENU-SHIFT.md#weight) · [Adaptive recovery PSPACE-complete](docs/CHAIN-DEPTH.md#result) · [Enumeration exponent](docs/FIBER-RANK.md#result) | [r+1 vertices](ATLAS.md#hyperclique) · [Birth budget](docs/LINK-INDEX.md#rows) · [Path lower bound](docs/PATH-MATRIX.md#birth) · [Frozen record rank](docs/FROZEN-RANK.md#result) · [Births needed for typed promotion](docs/ROOTED.md#budget) · [All ranks frozen](docs/FACET-ROWS.md#freeze) · [Also with intersection trusses](docs/CONTACT-FILTERS.md#rows) · [Bounded edits per point](docs/SPARSE-STREAM.md#index) · [Online length](docs/RIDGE-STREAM.md#models) · [Third birth](docs/FORK.md#scope) · [Raw support vs births](docs/SECTIONS.md#switch) · [Activation scope](docs/COUPLES.md#scope) · [Matching condition](docs/COUPLES.md#filter) · [Frozen hosts](docs/COUPLES.md#ice) · [Count to IDs](docs/WINDOWS.md#scope) · [Frozen parity](docs/WINDOWS.md#cone) · [Fourth birth](docs/WINDOWS.md#single) · [Triple births $O(N^{0.6635})$](docs/TENSOR-BATCH.md#result) · [One birth under joint hardness](docs/BLEND.md#backup) · [One birth at unit thresholds](docs/RANK-SWITCH.md#switch) · [One birth, linear gap](docs/QUIET.md#site) · [One birth at five](docs/FIVE.md#blocks) · [Rank boundary](docs/SIX.md#result) · [Loss threshold](docs/FAN.md#result) · [Overlap budget](docs/TRACE-BUDGET.md#layout) · [Core alarms](docs/PROBE-COVER.md#alarm) · [Exact recovery](docs/EXACT-PROBES.md#support) · [Conditional degree bound](docs/EDIT-GROWTH.md#transfer) · [One insertion](docs/FIBER-RANK.md#transfer) · [Mixed batches](docs/EDIT-OVERLAP.md#result) · [With graph layer](docs/MASKED-PAIRS.md#matching) | [Fixed size in AC⁰](ATLAS.md#fixed-size) · [One birth test](docs/KNOWN-GAP.md#static) · [Offline gains](docs/SPARSE-STREAM.md#trade) · [One birth](docs/RIDGE-STREAM.md#read) · [Link reconstruction](docs/SECTIONS.md#scope) · [Prefix bits](docs/COUPLES.md#graph) · [Support parity](docs/WINDOWS.md#parallel) · [Neighbor bits](docs/TENSOR-BATCH.md#scope) · [Round budgets](docs/BATCH-GAME.md#support) · [Four outputs](docs/MENU-SHIFT.md#four) · [Scalar rounds](docs/CORE-FOREST.md#result) · [Local capacity](docs/EDIT-GROWTH.md#upper) · [Budget work](docs/FIBER-RANK.md#dual) · [Mixed sizes](docs/MASKED-PAIRS.md#parallel) | [Karp][karp] · [three frozen labels](docs/UNIFORM-SEAL.md#exponential) · [Participation review](docs/PRIORITY.md#facet-rows) · [Shape review](docs/PRIORITY.md#contact-filters) · [History review](docs/PRIORITY.md#sparse-stream) · [Preload review](docs/PRIORITY.md#ridge-stream) · [History bound](docs/PRIORITY.md#fork) · [Sections](docs/PRIORITY.md#sections) · [Activation](docs/PRIORITY.md#couples) · [Induced tests](docs/PRIORITY.md#windows) · [Batching](docs/PRIORITY.md#tensor-batch) · [Joint support](docs/PRIORITY.md#blend) · [Rank boundary](docs/PRIORITY.md#rank-switch) · [Global gap](docs/PRIORITY.md#quiet) · [Three promotions](docs/PRIORITY.md#five) · [Six-uniform](docs/PRIORITY.md#six) · [Subsumed faces](docs/PRIORITY.md#fan) · [Input patterns](docs/PRIORITY.md#trace-budget) · [Core alarms](docs/PRIORITY.md#probe-cover) · [Exact recovery](docs/PRIORITY.md#exact-probes) · [Round budgets](docs/PRIORITY.md#batch-game) · [Four outputs](docs/PRIORITY.md#menu-shift) · [Forest](docs/PRIORITY.md#core-forest) · [Thresholds](docs/PRIORITY.md#chain-depth) · [Individual probes](docs/CUBE-DEPTH.md#hosts) · [Degree review](docs/PRIORITY.md#edit-growth) · [Rank review](docs/PRIORITY.md#fiber-rank) · [Overlap review](docs/PRIORITY.md#edit-overlap) · [Matching review](docs/PRIORITY.md#masked-pairs) |

<a name="enumeration"></a>

## 4. Maximal solutions, counting and variants

A **maximal** solution admits no extension. A **maximum** solution has largest size. One insertion can create exponentially many maximal solutions. Delay measures the time to the first output, between outputs and through termination.

| Question | Result and proof | Code or paper |
|---|---|---|
| One insertion, report births and losses | [Polynomial delay](docs/ENUMERATION.md#delay) for the graph families above. [Rank three](docs/ENUMERATION.md#rank-three) has a [conditionally optimal quadratic exponent](docs/FIBER-RANK.md#result). | [Code](scripts/enumerate_delta.py) · [Cohen–Sagiv][enum] |
| Report only losses | [Existence is NP-complete](docs/ENUMERATION.md#loss) even under both undirected freezes. [Closed bicliques](docs/ENUMERATION.md#biclique) allowing empty shores admit AC⁰ detection and polynomial delay. | [Lean](Lean/Enumeration/FrozenLoss.lean) · [bicliques][mb] |
| Arbitrary batches | [Joint enumeration](docs/NET-ROUTE.md#result) · [intervals](docs/NET-ROUTE.md#time) · [one-sided bicliques](docs/NET.md#biclique) · [Hypercliques with bounded edits per vertex](docs/EDIT-OVERLAP.md#prefix) | [Graphs](scripts/net_delta.py) · [intervals](scripts/time_clique.py) · [budget simulation](scripts/net_cap.py) · [Prefix algorithm](scripts/edit_overlap.py) |
| Complete a known list or compare k-plexes | [Constant budgets](docs/KNOWN-GAP.md#gap) · [local rules](docs/KNOWN-GAP.md#defect) | [List completion](scripts/constant_cap.py) · [k-plexes](scripts/defect_delta.py) · [hypergraphs](scripts/rank_cap.py) |
| Count changes | [#P-completeness under polynomial-time Turing reductions](docs/ENUMERATION.md#count) · [hypergraph delay implications](docs/RANK4.md) | [Lean](Lean/Enumeration/SelectorPadding.lean) |
| Vary the model | [Variable part count](docs/DIMENSION.md) · [negative support caps](docs/SIGNED.md) · [single sign flip](docs/RESIGN.md) | [Lean](Lean/Multipartite/ProfileSAT.lean) · [signed model][caps] |

<a name="papers"></a>

## Manuscript and proof scope

**[The output exponent of bounded-rank transversal enumeration](paper/fiber-rank.pdf)**<br>
Research draft · [LaTeX](paper/fiber-rank.tex) · [Proof and scope](docs/FIBER-RANK.md#scope) · [Literature comparison](docs/PRIORITY.md#fiber-rank)

**[Two Edges Suffice — Maximal-Clique Changes under Frozen Core and Truss Labels](paper/main.pdf)**<br>
Anxin Tian and Huiwen Yang · The Hong Kong University of Science and Technology<br>
[LaTeX](paper/main.tex) · [Theorem-by-theorem Lean links](THEOREMS.md) · [External papers by topic](docs/REFERENCES.md)

For n ≥ 9 and a budget of at least two insertions, the sharp maximum under both freezes is **5g(n−3)**, where g is the Moon–Moser function. [Two incident edges attain it](Lean/Extremal/Tight.lean). As a consequence of [Zhou et al., Thm. 2](https://arxiv.org/pdf/1402.2807#page=4), one changed maximal clique [forces old truss labels to stay fixed](Lean/Separation/JointThreshold.lean). Two changes can accompany quadratically many truss changes even with every core number fixed, with [two births](Lean/Separation/TwoNew.lean) or [one birth and one loss](Lean/Separation/CascadeCount.lean).

The PDF also covers bipartite edits and a seven-layer directed construction. The broader complexity classifications are research notes. Lean checks finite statements under their stated hypotheses. Complexity-class conclusions, asymptotic bounds and external conjectures require the linked arguments. This work used AI assistance and makes no claim of peer review or priority.

<a name="verify"></a>

## Verification

With [elan](https://github.com/leanprover/elan), Bash and Python 3, run from the repository root.

```sh
bash scripts/check.sh
python3 -B scripts/check_guide.py
python3 -B scripts/check_event_index.py
python3 -B scripts/check_event_product.py
python3 -B scripts/check_frozen_product.py
python3 -B scripts/check_pair_classes.py
python3 -B scripts/check_clones.py
python3 -B scripts/check_tag_channels.py
python3 -B scripts/check_role_cone.py
python3 -B scripts/check_frozen_rank.py
python3 -B scripts/check_demand_cycle.py
python3 -B scripts/check_scalar_ports.py
python3 -B scripts/check_star_window.py
python3 -B scripts/check_path_matrix.py
python3 -B scripts/check_path_index.py
python3 -B scripts/check_frozen_order.py
python3 -B scripts/check_frozen_flag.py
python3 -B scripts/check_link_index.py
python3 -B scripts/check_twin_stream.py
python3 -B scripts/check_pins.py
python3 -B scripts/check_face_series.py
python3 -B scripts/check_face_swaps.py
python3 -B scripts/check_face_period.py
python3 -B scripts/check_tagged.py
python3 -B scripts/check_face_lift.py
python3 -B scripts/check_face_profile.py
python3 -B scripts/check_face_growth.py
python3 -B scripts/check_face_packing.py
python3 -B scripts/check_face_jump.py
python3 -B scripts/check_face_width.py
python3 -B scripts/check_rank_cap.py
python3 -B scripts/check_star_batch.py
python3 -B scripts/check_constant_cap.py
python3 -B scripts/check_defect_delta.py
python3 -B scripts/check_net_route.py
python3 -B scripts/check_sun_batch.py
python3 -B scripts/check_batch_cap.py
python3 -B scripts/check_band_peel.py
python3 -B scripts/check_slide.py
python3 -B scripts/check_slide_core.py
python3 -B scripts/check_face_shadow.py
python3 -B scripts/check_face_copies.py
python3 -B scripts/check_face_branch.py
python3 -B scripts/check_face_port.py
python3 -B scripts/check_hub_history.py
python3 -B scripts/check_hub_boundary.py
python3 -B scripts/check_hub_truss.py
python3 -B scripts/check_hub_lifts.py
python3 -B scripts/check_hub_direction.py
python3 -B scripts/check_keyed.py
python3 -B scripts/check_one_birth.py
python3 -B scripts/check_part_budget.py
python3 -B scripts/check_part_link.py
python3 -B scripts/check_local_flag.py
python3 -B scripts/check_one_stream.py
python3 -B scripts/check_faces.py
python3 -B scripts/check_incidence.py
python3 -B scripts/check_color_layer.py
python3 -B scripts/check_color_star.py
python3 -B scripts/check_colored.py
python3 -B scripts/check_bitruss_stream.py
```

[Lean 4.19.0](lean-toolchain) · [613 modules](lakefile.toml) · [3234 audited declarations](Audit.lean) · [All checks and PDF build](scripts/README.md)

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
