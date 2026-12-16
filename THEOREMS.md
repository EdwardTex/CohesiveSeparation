# Results and declaration map

[English matrix](README.md) · [中文矩阵](README.zh.md) · [Manuscript PDF](paper/main.pdf) · [Proof folders](Lean/README.md) · [External literature](docs/REFERENCES.md)

<a name="time-keys"></a>

## A classification from a triangle compatibility table

[Chinese proof](docs/TIME-KEYS.md#result) · [Physical graphs](scripts/time_keys.py) · [Independent checks](scripts/check_time_keys.py)

**Theorem.** Fix any nonempty symmetric ternary relation $C$ on a finite alphabet. An undirected record is a pair of distinct vertices and one symbol. Each pair admits at most one record per symbol. A witness uses three records on three vertices whose symbols satisfy $C$. Each live record needs **two distinct opposite vertices** in entirely live witnesses. Take the greatest solution. Insert one record at $x$ and supply one structural peer after insertion, with no link to $x$ and an identical star including symbols. Extra peers are permitted. Given all correct old bits at this layer, does any old bit rise?

Define $V_a=\{(b,c):C(a,b,c)\}$. Join symbols that occur together in an allowed triple. If within every component the views $V_a$ are linearly ordered by inclusion, the problem is **L-complete**. Otherwise it is **NL-complete**, even with at most two records per pair. The same classification holds for global and designated promotion from the raw graph with at least two peers. L hardness uses AC⁰ reductions, NL and P hardness logspace reductions. No class separation is assumed.

**Projection.** In the link of $x$, vertices are incident records or spokes. Each witness joins its two spokes, labelled by its base record. A surviving spoke projects to the two-key core, where a neighbour's key is its physical endpoint. Conversely copy all surviving spokes to the peers and add all base records induced by the core. Each base gets two opposite vertices. The argument also works before insertion because the peers cover the smaller star. See [EventLink](Lean/Incidence/EventLink.lean) for arbitrary quotas with sufficient copies.

Write $z$ for the new spoke. Global promotion occurs precisely when $z$ and another spoke $t$ belong to the new core and some link edge between them has $t$ or its base previously dead. Sufficiency follows from expansion. If no promoted record uses $z$ in a live witness, dropping $z$ preserves the old live set and all promotions, contradicting maximality in the old graph. With two other peers all old bits outside the star are frozen by replacement, so raw queries compare the two link cores. General membership is in NL by [two extendible walks](Lean/Incidence/TagWalk.lean) and [closure under complement](https://www.cs.tau.ac.il/~safra/Complexity/pdf/NLcoNL.pdf#page=1).

**Chains.** It suffices to compare pairs of symbols sharing a neighbour. Adjacent symbols share the third symbol. If $a,b$ share $p$ and $b,c$ share $q$, the views of $p,q$ are comparable via $b$. The larger sees both $a,c$. Induction on a path gives the component condition. Within each component retain one spoke of maximum view per endpoint. Replacing a neighbour by its representative preserves the same base witness. Replacing all spokes preserves distinct endpoint keys. Thus the representatives read the ordinary simple two-core. Recover any other spoke by testing for two distinct live representative neighbours, using its own incident edges. [KeyChain](Lean/Incidence/KeyChain.lean) proves the comparison, compression and recovery steps.

[Undirected connectivity](docs/BIPARTITE.md#low) gives L. With one record per pair the link is already simple. Counting full triples instead of endpoints gives a multigraph two-core, also in L by subdividing each edge once. [Closing a path in a forest](docs/TWIN-STREAM.md#low) gives L hardness in each case. Subdivide forest edges to put the tested vertices on the same side, then assign any allowed triple to the three part pairs of the cone.

**Incomparable views.** Find a centre $p$ and two port symbols $a_i$ with
$$
C(p,a_i,f_i),\quad C(a_i,m_i,r_i),\quad \neg C(a_{1-i},m_i,r_i)\qquad(i=0,1).
$$
Layer a [directed reachability instance](https://staff.science.uva.nl/r.dehaan/complexity2025/files/lecture6.pdf#page=16) by step count, allowing waiting. Split high degrees by binary merging and branching trees, with vertices indexed by prefixes. Add a return arc from sink to source. Each original vertex has a root spoke of type $p$ and separate physical endpoints for incoming and outgoing arcs. Use distinct slots $i$ for the at most two arcs on each side. Each arc has a private middle spoke of type $p$. From the source root to that middle use this half-path with base types over the links.

```text
root(p) -- fᵢ -- port(aᵢ) -- rᵢ -- private(mᵢ) -- rᵢ -- private(aᵢ) -- middle(p)
```

Mirror it at the destination. Only slots on the same side of a vertex share an endpoint. Store each distinct base once. The fan may supply parallel edges to the same endpoint, which count once. Each private neighbour sees only its intended slot. The base is bipartite by parity, so adding two independent apices with identical spokes creates exactly the intended adjacencies after deduplication. Every internal spoke needs both neighbours. Each root needs both an incoming and an outgoing arc. A nonempty solution contains a directed cycle and any such cycle suffices. The only possible cycles pass through the return arc.

Insert the missing spoke from $x$ to the return middle. Before insertion the local core is empty. With one other apex every base needs both apices, so an all-zero old table is correct. Afterwards the old source spoke rises exactly on reachability. With more peers the old star at $x$ still has no live spoke, and a negative instance has empty cores throughout.

**Clocks and signs.** For span at most $d$ allowing ties, the test reduces to transitivity of distance at most $d$ on the allowed dates. A failure has two incompatible dates sharing a compatible centre. For $d\ge1$ take dates $0,1,d+1$. Use centre 1 on roots, middles and root-to-port bases. Date each port-to-middle base with its intended slot. This shortens each half-path to two edges. With three distinct dates required, use slots $0,d$ and centre 1 for $d\ge2$, dating both bases with the opposite slot. [SlotClock](Lean/Temporal/SlotClock.lean) verifies the filters. [PortWalk](Lean/Temporal/PortWalk.lean) proves the short link's source-core equivalence to reachability. For balanced signed triangles, the two signs have incomparable views sharing a neighbour. This NL example permits both signs on a pair. Simple signed graphs retain the L bound.

### Static, dynamic and parallel consequences

[Full table](docs/TIME-KEYS.md#matrix) · [Two-role gadgets](docs/TIME-KEYS.md#roles) · [Joint freezing](docs/TIME-KEYS.md#online)

Allow either one demand, or two positive quotas partitioning eligible triangles by directed cycle versus transitive flow, or sign balance versus imbalance. These attributes are separate from the compatibility alphabet. Each quota counts triples, opposite vertex IDs or arbitrary fixed opposite labels. In the first two modes give each vertex its own copy label. For each quota $b_i$, the peer sample must either contain $x$'s label or supply $b_i$ distinct labels. Call their conjunction $F$. Sample size and equality patterns are fixed, and other peers may exist.

* Static membership is P-complete except for a single unit quota, in AC⁰. With that exception, raw one-step queries are P-complete outside the single-quota-two cases below. Given old bits, both queries are in AC⁰ if $F$ holds and P-complete if it fails outside those cases.
* For a single quota two, use the [four sample rows](docs/TAG-CHANNELS.md#result) replacing the low class by the compatibility classification above. Full triples use L and arbitrary labels use NL. With no peers all four queries are P-complete. If all peers share the marked label, nonempty samples give AC⁰ with old bits and P-completeness without. With two labels including the marked one and failed $F$, only the global old-table query has the low class. When $F$ holds and at least two labels are available, both raw queries have the low class and both old-table queries are in AC⁰.
* In the [online model](docs/TWIN-STREAM.md#result), $F$ exactly characterizes constant time for global promotion on negative histories and arbitrary membership on all histories. Failure costs amortized $\Omega(\log N/\log\log N)$ unconditionally, charging updates and membership queries together.

For the upper bounds, exchange a peer and the marked vertex and take the union with the old solution of that snapshot. At a moved receiver the third point stays put and triples rename injectively. Delete the marked star, using $F$ at all remaining receivers. This proves the [lookup invariant](docs/TWIN-STREAM.md#copy). For single-role hardness, the [cone](docs/TAG-CHANNELS.md#cone), [remote probes](docs/TAG-CHANNELS.md#remote) and [path matrix](docs/TWIN-STREAM.md#matrix) are tripartite. Assign an allowed triple to their part pairs.

For two roles choose a failed red quota $k\ge2$ if possible, with blue quota $l$. Use the [gate and relay network](docs/ROLE-CONE.md#gates) with distinct bottom labels. Give red bottom edges $l$ blue guards, blue bottom edges $k$ red and $l$ blue guards. Thus only red edges need apex contributions. Fit the sample into $k-1$ other red keys, with $x$ supplying the last one. Its missing spoke disables the feedback relay at every apex since each needs red. Raw hardness instead provides $k$ keys among other apices, so only $x$ changes. This also works when $l>k$. In the online matrix give all skeleton triangles the red role, duplicate unmarked vertices with the same red key as needed and supply $l$ blue guards per potential group pair. For two units use the [alternating rows](docs/HUB-TRANSFER.md#directed). In the signed version put the row bit on row-column edges, positive signs on row-hub edges and opposite signs on the two column-hub edges in the cyclic order, reproducing the same roles.

Each guard is a private third point attached to both groups. Protect each side separately inside a complete tripartite block. With three colours per part orient edges forward in cyclic part order precisely on colour equality. A fixed pair sees one cyclic colour and two flow colours. With two colours per part use the first endpoint's colour in cyclic order as the sign bit, giving one colour of each parity. Use $m\ge\max(k,l)$ private points per colour including the guard, and add the entire public group in one colour. When skeleton edges have died, exceeding an internal bound removes edges touching the enlarged part first and leaves no triangles. [RoleTile](Lean/Temporal/RoleTile.lean) checks the colour rules.

The [path reduction](docs/PATH-MATRIX.md#proof) thus preserves single insertions. For temporal inputs stamp the part pairs $0,\min(1,d),d$. Every triangle spans exactly $d$, so negative histories freeze all old Truss levels at every radius. For each permanent independent group and date attach a fresh same-date complete bipartite graph with the group on one side and both sides padded to size $M$ above the public event count and group sizes. Every event now has Core level exactly $M$ at every radius, since higher levels first remove all private contacts. Ignoring signs and directions, any window of width $1\le W\le d$ misses at least one event of each triangle. Each pair occurs at most once. At frequency one every insertion therefore creates exactly one maximal pair interval and destroys none, even on a hit. Higher frequencies give no changes. Arbitrary timestamp insertion is essential to the stated model.

The five new Lean modules cover 26 audited statements. The physical tests include both reachability outcomes for each of the 937 non-chain tables on three symbols and 696 compression checks across the other 87 tables. The implementation of the graph reductions, complexity arguments and simultaneous freezing are written proofs. See [scope and open cases](docs/TIME-KEYS.md#scope).

<a name="tag-channels"></a>

## When do the labels of structural peers suffice?

[Chinese proof and classification](docs/TAG-CHANNELS.md#result) · [Physical graphs](scripts/tag_channels.py) · [Checks](scripts/check_tag_channels.py)

Fix $p\ge2,h\ge1$. A $p$-record demands distinct keys from complete $(p+h)$-faces with every $p$-subface live. For demand $i$ of quota $b_i\ge1$, the key delivered to $e$ by $W$ is the **multiset** of vertex labels $a_i$ on $W-e$. One insertion marks $x$. A fixed sample $Y$ of post-update peers has identical structural stars after dropping the centre. Fix the equality pattern of the tags on $Y+\{x\}$ separately for each demand. Other peers are allowed.

**Sample theorem.** Put $A_i=\{a_i(y):y\in Y\}$. Constant online time is possible exactly when
$$
F:\qquad \forall i,\quad a_i(x)\in A_i\quad\lor\quad |A_i|\ge b_i.
$$
This holds for arbitrary membership and for detecting an old promotion with time charged on all-negative histories. Failure costs amortized $\Omega(\log N/\log\log N)$ in the [online model](#stream). With all quotas one, static and single-update decisions are in uniform AC⁰. Otherwise static membership is P-complete. Outside the low case below, both global and designated one-step promotions are P-complete from the raw input. With the old target bits they are in uniform AC⁰ under $F$ and P-complete otherwise.

**Why one representative suffices.** Adjoin to a post-update solution its image under a peer swap. At newly included receivers the swapped point is inside the object, so the extension labels stay unchanged. Fixed receivers keep their original proofs. This union argument avoids assuming the swap preserves all key collisions. Remove live records containing $x$. At every remaining receiver, each lost extension can either keep its key or supply the quota through distinct replacements. Adding a fixed multiset is injective. Thus all remaining bits are frozen and every bit through $x$ reads the old bit at any representative. Apply [name composition](docs/TWIN-STREAM.md#copy). [Lean](Lean/Incidence/TagOrbit.lean)

**Transferring keys across ranks.** To raise the witness size on a host with no larger face, join singleton parts. Every principal extension acquires the same extra multiset. To raise both ranks equally, prepend singleton anchors to records and include every transversal missing an anchor part. Add a spare ordinary point for zero losses. Principal extensions retain their exact keys. In both constructions protect auxiliary records separately by public group type. For current rank $r$ and gap $g$, enlarge the $r$ public groups privately and add $g$ private parts. Put $c$ private choices per part with fresh, distinct tags, $c$ greater than the public domain size. All transversal records meet $c^g$ in each coordinate. Above this cap first delete records occupying all public parts with at least one private choice. All surviving witnesses must now use public choices there. Delete remaining private records and finally the public domain. This preserves every positive vector, single edits, peers, maximal births and the zero-loss promise. [Construction](docs/TAG-CHANNELS.md#anchor)

**Necessity.** Select a failed coordinate of quota $k\ge2$. In the [tripartite matrix](docs/TWIN-STREAM.md#matrix) use original vertex identities as its labels. Replace each vertex except the common hub and the marked switches by independent copies covering all other palettes. Allocate sample classes to the $k-1$ unmarked peers, adding copies as needed. Projection onto original identities gives the scalar upper bound. For the reverse, a live edge with two third points has one other than the hub. A marked third point can be replaced by its unmarked group mate with larger neighbourhood. Thus an expanded vertex supplies all other palettes. The first layer also has such a point by inspection. If every quota is one and the sample is empty, use the first triangle created by a hub and a selected row and column. The [path matrix reduction](docs/PATH-MATRIX.md#proof) applies.

**Two demands.** In a triangle cone with sufficiently many distinct apex tags, a spoke at $x$ reads a tagged Core on its neighbourhood. Project live spokes onto neighbours. Conversely, use the induced core edges and all spokes from vertices whose neighbourhoods contain that of $x$. [Lean](Lean/Incidence/TagCone.lean) For a bipartite base and a failed demand, make $x$ essential by assigning the other apex vertices exactly $b_i-1$ distinct tags in it. Every live base edge now needs $x$. Closing one spoke deletes its base vertex from every copy. For raw hardness one can instead add enough complete apices and read the change on the marked sheet alone.

A single quota at least three uses the [bipartite core switch](docs/CLONES.md#cone). With two nonunit quotas, keep permanent neighbours offering every required tag except a specified missing value. Gates of type 00 need a 1 in each coordinate. From a gate to a supplier run a length-four path with intermediate types 10, 11, 00 for its first input and 01, 11, 00 for its second. In channel $i$ the three internal points need respectively a 1 in $i$, a 0 in $i$ and a 0 in the other coordinate. Each must use its next point. The final 00 cannot help the supplier in return. Two lists of possible suppliers implement AND and OR. Deleting the feedback gate gives a known old solution. [Proof](docs/TAG-CHANNELS.md#gates) · [Lean](Lean/Incidence/TagWire.lean)

**One nonunit quota of two.** For $(p,h)=(3,1)$ use all triangles of a [tripartite feedback graph](docs/HUBS.md#host) plus base edges joined to an apex. For $(2,2)$ turn those edges into vertices and the triangles into triples, then join the apices. Each pair in a triple belongs to only that triple. In either case two apex labels force the marked copy of each live triangle. Omitting the record corresponding to the control edge disables feedback. [Lifting these two starting cases](docs/TAG-CHANNELS.md#higher) leaves only $(2,1)$.

**Exceptional triangle layer.** Write $d=|A_i\cup\{a_i(x)\}|$ for the quota-two coordinate. The following entries are completeness results except for the AC⁰ upper bounds.

| Sample | Old bits, global | Old bits, designated | Raw, global | Raw, designated |
|---|---|---|---|---|
| Empty | P | P | P | P |
| Nonempty, $d=1$ | AC⁰ | AC⁰ | P | P |
| $d\ge2$, $F$ fails | NL | P | P | P |
| $d\ge2$, $F$ holds | AC⁰ | AC⁰ | NL | NL |

With injective tags replace NL by L. For $d\ge2$ both marked stars read neighbourhood cores. An old promotion must touch a surviving triangle on the inserted edge. Given the old bits it suffices to check that triangle in the new core. Under $F$ only the marked star can change. For two tags, a core vertex starts two walks through differently tagged neighbours, each continuing from $(u,v)$ to $(v,w)$ with $a_i(u)\ne a_i(w)$. This is [finite-state reachability](Lean/Incidence/TagWalk.lean). For NL hardness close a layered directed graph with a return arc and replace every arc by an undirected path with labels $0,1,1,2,0$. Each original vertex requires an incoming and outgoing arc. Remove the central point on the return path for the old instance. For injective labels use the [forest reduction](docs/TWIN-STREAM.md#low).

To separate the queries, attach a four-cycle with two apices to a single control-row spoke, sharing only that edge. Opening the cycle always promotes old edges but the remote output is live exactly for a true circuit. Conversely attach a column spoke of an output ring to a two-apex neighbourhood whose other boundary edge is permanent. Before the edit it needs external support. The global answer reads the complement of the circuit. When all apex tags coincide, duplicate a complete control row and read an incomplete copy after repair. [Detailed constructions and evidence](docs/TAG-CHANNELS.md#remote)

<a name="role-cone"></a>

## The native directed cycle and flow thresholds

[Full proof](docs/ROLE-CONE.md#result) · [Lean role equations](Lean/Incidence/RoleCone.lean) · [Physical checks](scripts/check_role_cone.py)

For any fixed positive cycle and flow quotas $(c,f)$ put $H=\max(c,f)$ and $L=\min(c,f)$. Count third vertices separately by role, merging multiple flow orientations on one third vertex. With $H$ other peers, the old target table gives uniform AC⁰ for either single-step promotion test and constant time for both online tasks by [replacement](docs/CLONES.md#cover). Below $H$, both tests are P-complete even with the entire old table including both zero axes. The online amortized lower bound is $\Omega(\log N/\log\log N)$. Without old bits both one-step questions are P-complete for every fixed peer promise.

For $H\ge2$, use a bipartite graph with red and blue degrees $H,L$ as the two requirements. An apex points to the left and receives from the right. Orient each base edge to form the requested role, supplying $H$ permanent third points of the opposite role with [private tournament blocks](docs/HUB-TRANSFER.md#directed). Spokes count incident edges by role and a red or blue edge needs the corresponding number of common apices. With $H$ apices a single missing spoke removes its base vertex from every copy at the target. With additional complete apices the marked copy still sees the smaller domain.

A gate needing $k$ inputs has permanent supply $(H-k,L)$. A relay has $(H,L-1)$, connects to its supplier in blue and its consumer in red. Closing the feedback relay disables the circuit. At a lower red threshold all available vertices survive. At full red and lower blue every available relay is supported, leaving local gate tests. Above $L$ the blue graph peels to stars. Above $H$ the base disappears. [All old entries](docs/ROLE-CONE.md#table) therefore have logspace descriptions. The online construction orients the tripartite matrix in one role and supplies the other along whole independent groups. For $(1,1)$ use [oriented rows](docs/HUB-TRANSFER.md#directed), shared input gates for the path matrix, and duplicate a control row for raw hardness. [Scope and proof](docs/ROLE-CONE.md#online)


<a name="rank-transfer"></a>

## Why freezing the record rank changes the complexity of maximal births

[Thresholds](README.md#rank-transfer) · [中文完整证明](docs/FROZEN-RANK.md#result) · [Algorithm](scripts/frozen_rank.py) · [Tests](scripts/check_frozen_rank.py)

Fix $p\ge3$. Faces are sets with all their $p$-subsets present. Insert one missing record $E$ at a time on a fixed domain. Mark $x\in E$ and promise at least $t$ other points with identical post-update stars after removing the centre. Supply one such peer for $t>0$. Charge every step in the [online model](#stream). Let $D$ count new maximal faces. Each rank $r$ independently uses a common increasing predicate of counts of complete $(r+i)$-faces for $i>0,r+i\ge p$, requiring every $r$-subface of a witness to survive. Freeze membership of old objects only.

**Theorem.** For fixed $q\ge1$, deciding $D>q$ takes worst-case constant time with two peers. Even freezing every rank except $p$ and all non-Helly intersection-triple levels still requires two. Freeze any complete $(p,p+b)$ levels for fixed $b\ge1$ and the minimum drops to one exactly for $q=1$. Below each minimum the deterministic amortized lower bound is $\Omega(\log\log N)$ even with zero losses. The [graph case](#path) supplies the same table at $p=2$. A [single explicit instance](docs/KNOWN-GAP.md#static) admits uniform AC⁰. The two-peer upper bound follows from the [link index](#links).

**One peer, one birth.** A step pulls the old relation back along the map sending $x$ to its peer and fixing everything else. Repeated coordinates are false. Compose these maps to maintain initial names $\rho$ and bucket sizes. By symmetry and freezing, every current record has the level of its initial image. Moreover, any true initial tuple stays true when any subset of its coordinates are replaced by current preimages, leaving all other physical points untouched. For one step both tuples have the same image and the old tuple persists. For a composite, use intermediate names only on the replaced coordinates. [Lean](Lean/Incidence/FrozenSlots.lean)

Write $w$ for the previous name of $x$, $u$ for the peer's name, $A$ for the other endpoint names and $U=A+\{u\}$. Let $L$ consist of the initial one-point extensions of $U$, $m=|L|$, $C=U\cup L$. If $C$ fails to be a face, multiplicity persists along the [traced link](docs/LINK-INDEX.md#link). At a first repair of an incompatibility the marked point must participate. Inside the required set it can be exchanged back, contradicting a first repair. Outside, it and its peer are incompatible link vertices.

Otherwise every physical $j\in L$ keeps its name throughout. The names of $U$ are always present since empty buckets never revive. Mixed replacement therefore keeps $j$ in the link. If it acquired the name of another point in $L$, a true initial record containing both could be made to repeat $j$. Thus $D$ is the product of bucket sizes on $L$, and the frozen level at $E$ is $\binom mb$ by the initial clique lower bound and raw upper bound. Scan short links with $m<\max(3,2b)$. For longer links $w$ is outside $C$, since $w+A$ is absent and $x$ already occurred with each other endpoint before this edit.

Precompute the following two tests for each ordered choice of $u,A$.

1. For each $w$, store whether some physical $y\notin L$ initially has $y+A$ and all $y+w+(A-\{a\})$ for $a\in A$. Mixed replacement puts such a $y$ in the final link, duplicating a position.
2. Among all $J\subseteq L$ of size at most $p$ and assignments of distinct alternates $y_j$ outside $C$, maximize $|J|$. Require every transversal $p$-tuple of the positions of $C$ with these choices except possibly $y_j+A$. Store just $J$. Report multiplicity if the first test succeeds or a stored bucket has size at least two. Polynomial preprocessing suffices for fixed rank.

Suppose both tests fail but $d\in L-J$ is duplicated. If $|J|=p$, realize doubled positions at $u,d,J$ using the marked point and peer, two preimages at $d$, and the physical alternates. All required tuples persist by mixed replacement. An alternate co-occurs with each choice at another position by filling to size $p$ while avoiding the exceptions, and differs physically from its own original. Discard the exceptional tuples. A remaining record using no alternate and missing at least one of $u,d$ has at least $\binom{m-1}b+2\binom{m-1}{b-1}$ extensions. Any other record misses an anchor in $A$. Avoid that position entirely. Among the $m-1$ available positions at least two are doubled, giving at least the coefficient of $z^b$ in $(1+2z)^2(1+z)^{m-3}$. [Both counts](Lean/Incidence/FrozenSlots.lean) strictly exceed $\binom mb$. This self-supporting family contains $E$, a contradiction.

If $|J|<p$, take a previous change from some name $y\ne d$ to $d$. All names in $C$ and $w$ were present. The names $y,d$ could not co-occur on present names since the physical points become peers, so $y\notin C$. The star of $y$ on $C-\{d\}$ lacked at most one tuple, as a single insertion repaired it. Since $y\notin L$, the missing tuple uses some $A'\subset U$. If $A'\ne A$, then $y+A$ was present. All $d+w+(A-\{a\})$ existed by inspecting the last pre-update state. Hence $y\ne w$, and the corresponding tuples with $y$ had to be present before the earlier change since its single repair was spent on $A'$. The first test would succeed.

For $A'=A$, take the names of the physical alternates just before the earlier change. They still realize the pattern by mixed replacement and pullback. Co-occurrence separates them from one another, from $y$ via $d$, and from all base positions except their own. If one had its own position's name, it would stay in the traced link thereafter, and compatibility with every other position of $L$ would force a duplicated watched bucket at the end. Thus these names are valid outside alternates. Add $y$ at position $d$. Every required tuple using it was present just after the change by substituting for $d$, and apart from $y+A$ was already present before it. Pulling back gives a larger initial assignment, a contradiction.

**Transferring all ranks.** Partition the $n$ graph vertices into permanent independent groups of size at most $c$, keeping each promised pair together. Take $K=n+1$ ordinary parts and $a=p-2$ anchor parts, all padded to size $c$, one ordinary part per original group with spare parts left over. Designate one point per anchor part, forming $Z$. Use $Z+e$ for each graph edge and every transversal $p$-set omitting an anchor part. A face of size at least $p$ using all anchor parts is exactly $Z$ plus a graph clique. This preserves single edits, peers and maximal births. Zero losses persist because dropping an anchor allows another ordinary part, and dropping an edited graph endpoint allows an old graph extension.

For $r\ge p$ in range, put $d=r-a$. Background faces extend within $K+a-1$ complete parts. Their profile $R_i=c^i\binom{K+a-1-r}i$ dominates every principal raw count. When the predicate accepts $R$, lift a graph solution by adjoining all background faces. Restriction gives the reverse implication. Otherwise delete principal faces first and background faces in decreasing number of occupied anchor parts. Adding an anchor would require an already deleted face obtained by replacing an ordinary point. Remaining counts are bounded by $R$. Thus all principal bits agree with the graph and background bits are fixed. [Lean projection under these hypotheses](Lean/Incidence/AnchorSpectrum.lean)

For $r<p$ attach a complete transversal block along each choice of $p-1$ public parts, with more parts than public points plus $p$, all of width $c$. Blocks share no records. At lower ranks every supported object attains the block profile. Deleting objects using private points first certifies the matching upper bound. To protect intersection triples too, the [grouped two-arm construction](docs/FROZEN-RANK.md#guards) installs parallel arms for an entire independent group and finally restores vertex levels with blocks sharing only one part. Two contacts in the same group cannot occur in one record. This preserves peers and leaves every higher rank intact.

Apply this lift to the [tree histories](docs/PATH-PEEL.md#signal), the [fully frozen histories](docs/PATH-PEEL.md#all) and the [no-peer histories](docs/PATH-PEEL.md#zero), respectively. Groups and padding are public, sizes polynomial and costs per simulated step constant. The [snapshot reduction](docs/PATH-PEEL.md#snapshot) to [colored predecessor](https://arxiv.org/pdf/cs/0603043#page=4) proves necessity.

**Peeling at any fixed witness gap.** For $(p,p+h)$, fixed $p\ge2,h\ge1$, the constant-time peer threshold is $B$ for both online global promotion detection on negative histories and arbitrary membership at support $B\ge2$. One fewer costs amortized $\Omega(\log N/\log\log N)$, counting updates and queries. For $B\ge3$, one-step global and designated promotions are P-complete from raw inputs for every fixed peer promise. With the old table they are P-complete below $B$ peers and in uniform AC⁰ at or above $B$.

For sufficiency remove all live records through the marked point. Any remaining record losing a witness has $B$ distinct surviving replacements, one per peer. Hence membership away from the point is frozen. Use [copying and star counts](docs/TWIN-STREAM.md#copy). For necessity start from the tripartite [cone](docs/CLONES.md#cone) with its [old levels](docs/PINS.md#tables) or the [path matrix host](docs/TWIN-STREAM.md#matrix). Join a clique of $h-1$ vertices to the entire graph. Each size-$(h+2)$ clique now corresponds to a triangle. For each pair of groups involving a joined vertex, attach a complete $(h+2)$-partite block along the pair, taking each joined vertex as a singleton group. Pad parts privately to a common width $c$ at least the original vertex count and $B$. Auxiliary edges have level $c^h$ by deleting private edges first above that level. Original edges see exactly their old triangles with all auxiliary requirements met. Apply the public rank lift, or the identity at $p=2$. Both transformations use logarithmic workspace and preserve the complete old table and each single edit. The [path lower bound](docs/PATH-MATRIX.md#proof) survives polynomial growth. See the [proof and scope at support two](docs/FROZEN-RANK.md#peel).

The Lean modules cover the indicated lemmas. The pattern argument, host realizations and complexity reductions are written proofs. [Evidence and limits](docs/FROZEN-RANK.md#scope)


<a name="channels"></a>

## Why a second neighbourhood demand changes the Core threshold

[Seven-model table](README.md#channels) · [中文完整证明](docs/CORE-CHANNELS.md#result) · [Static and parallel bounds](docs/CORE-CHANNELS.md#one)

**Theorem.** Use the [online model](#stream) with fixed positive quotas of maximum $B$. Count other post-insertion peers of the marked point and supply one representative if peers are promised. For unweighted vertex degree $B\ge3$, bipartite minima $2\le a\le B$ with $B\ge3$, uniform induced degree $B\ge2$ in fixed rank at least three, and temporal event Core at $B\ge2$ with positive radius, the minimum peer counts for constant time are **$B-1$ for detecting any old promotion and $B$ for membership**. For directed in/out minima, signed positive/negative minima and multipartite per-other-part quotas on at least three parts, **both minima are $B$**. Only negative global histories need be fast. Membership permits arbitrary targets on all histories. One peer below either threshold the deterministic amortized lower bound is $\Omega(\log N/\log\log N)$ by the [path matrix](#oracle), adding update and query costs for membership.

**Static and parallel classification.** For ordinary, bipartite and uniform degree in the ranges above, deciding one global or designated promotion with the old table is P-complete below its respective online threshold and in uniform AC⁰ at or above it. Without that table both thresholds are $B$. For directed, signed and multipartite minima the corresponding old-table threshold is $B$ for both tasks. Below it, and at every fixed peer count without the table, both tasks have the complexity of static membership. This is NL-completeness at unit quotas in the directed, signed and three-part cases, and P-completeness otherwise. General static membership for the single-degree cases is P-complete. All completeness statements use logspace reductions. The temporal bounds are given separately below.

**A single degree demand.** When the marked point has sufficient degree and $B-1$ peers, their incident records together support every endpoint. If the marked degree is insufficient, the new record cannot participate. If all new endpoints already survived, removing the new record preserves the union of the old and new solutions. Thus the global flag requires sufficient degree and an old dead endpoint. At $B$ peers all external endpoints were already supported by the other stars alone whenever the marked degree suffices. Only the marked point can rise, precisely on reaching its own degree quota.

For necessity start from the [bipartite](docs/BIPARTITE.md#core) or [hypergraph](docs/UNIFORM.md#core) gate ring. Give a vertex $v$ one potential contribution from its gate which is also necessary for completing that gate. In the bipartite case use the switch column retaining only the ring row and remove its spare deficient column. In the hypergraph case replace the repeated private contact on the switch edge by $v$ without adding permanent padding to $v$. Set $a=B$ for hypergraphs. Let each member of an independent group touch $v$ and a fresh $s$, with $a-2$ permanent supports. Omit one contact to $s$. For global detection take $B-1$ members and one permanent support at $s$. For a designated probe take $B$ members and no permanent support at $s$. In both cases the incomplete group dies because $s$ is deficient. Completing the group in the first case still requires the gate, while in the second it supports $v$ independently and the designated output reads the gate. For a raw input use $B$ members with $a$ permanent supports each, omit $s$, and insert one missing contact to $v$. Before the insertion $v$ needs the gate, afterwards it always lives. Both change questions read the negation of the circuit. See the [complete old label calculation](docs/CORE-CHANNELS.md#ports), including unequal shores. Ordinary Core uses the equal-quota bipartite case.

**Several neighbourhood demands.** Subtract the permanent contributions in each channel. The largest residual solution lifts by adjoining the permanent vertices, and restriction proves the converse. Give each otherwise unused channel $B$ permanent supports. A gate needs $k$ surviving inputs in a channel of quota $B$, padded by $B-k$ permanent neighbours.

* Direct each input from its source gate through a private relay to its destination. The relay lacks one incoming neighbour. Use the larger quota for indegree, reversing arcs if necessary.
* For signs call the larger quota positive. The input goes through a negative edge to a relay needing one negative neighbour and then a positive edge to its destination.
* For parts put gates in $O$ and choose a part $A$ of quota $B$. Route an input through $C$ and then $A$, each needing one predecessor in the previous part. For all-unit quotas on at least four parts, a rule vertex in $A$ requires both a $C$ and a $D$ predecessor. Use one source for both arms of a unary rule, two sources for AND and separate rules for alternatives.

Every reverse contribution meets an already filled demand. Tracing surviving inputs proves soundness. Sending support forward from every self-supporting gate set proves completeness even with feedback. Replace the final relay of a unary switch by $B$ peers with one shared predecessor and identical padding. The receiving gate needs all $B$, and one missing final incidence disables it. This costs one physical edit.

A feedback control gate enables the true input constants and requires the circuit output. False inputs have no supplier. Closing the switch makes the control gate live exactly for true output. For the all-unit two-demand cases use a layered reachability instance with a return switch instead. Directed and three-part unit membership use forward and backward walks. Signed unit membership requires two alternating walks of length $2n$, one starting with each sign. A repeated vertex and next-sign state lets each walk continue forever, and their union supports both signs at each vertex. This gives the NL upper bound, hence NC². The [old profile argument](docs/CORE-CHANNELS.md#profiles) uses private blocks with exactly $B$ neighbours per channel and a single exposed vertex. It produces all nonnegative quota tables before the switch. For raw hardness attach any fixed number of identical observers to the control via one shared input wire. Withhold one permanent neighbour in a different channel from just the marked observer. Restoring it changes only that observer, and only for true output.

With $B$ peers, removing the marked vertex from the post-edit solution preserves all other bits since each affected demand has $B$ available replacements. Copy the old bit of the supplied peer. With one fewer peer the [path matrix](#oracle) uses row and column switches on a feedback loop. The first hit activates the source. In the multiple-demand models OR gates alone suffice. Single-degree models use their respective ring switches.

**Temporal events.** At point $v$ write $S_v$ for the greatest event set checking only this endpoint within radius $d$, counting the event itself, and $L_v$ for actual live incidences. Always $L_v\subseteq S_v$. For a group of at least $B$ twins, combine their local sets. Every other endpoint has $B$ simultaneous copies, proving equality. For an insertion $(x,z,\tau)$ with $B-1$ peers and representative $r$, set $m=|S_r|$ and $b=[(r,z,\tau)\in S_r]$ before insertion. A promotion occurs precisely when
$$
m>|L_r|\quad\text{or}\quad m>|L_x|+b.
$$
Indeed the group reaches the local count after insertion and all representatives were twins before it. If neither test fires, an old promoted event outside the group can only lose support at $z$ upon removal of the new event. Whenever that loss occurs it has $B-1$ surviving copies at time $\tau$ plus itself, so the old events still support themselves. This contradicts promotion.

On a negative update no old local bit at $x$ changes and the new bit is $b$. At $z$ make the time-$\tau$ group locally live. If its previous size was at least $B$ all old bits were set already. Otherwise there were just $B-1$ old events. Any surviving event at another time close enough to use that group could already support itself together with those $B-1$ events. The others never used it. This gives constant update time with stored counts, bits and lists by point and time. For membership with $B$ peers use [name composition](#stream).

**Temporal parallel bounds.** Sort a single star by time. Force every group of $B$ consecutive events spanning at most $d$ to be live. Other positions see at most $B-2$ positions on either side. A candidate bit string can now be checked by a fixed-width Boolean transition retaining the last $2(B-2)$ bits. Require the queried bit and multiply the transition relations in a balanced tree. Sorting by parallel rank and this test take NC¹, or AC⁰ for $B=2$. With an old table and $B-1$ peers this solves the global flag. With $B$ peers and no table both questions reduce to local sets before and after insertion because the other peers already support all external endpoints of the new local set. With a table and $B$ peers copying is in AC⁰.

In all remaining temporal cases the decision is P-complete at $B\ge3$ by the single-timestamp bipartite construction. Live events are the internal edges of the ordinary core. At $B=2$ the remaining cases are NL-complete for raw or target-table input. Use the [two-port temporal construction](docs/TEMPORAL.md#reachability). With no peers, close a return path. With one peer, terminate the sink by a permanent four-cycle and the source by a three-edge path. Close this path into a four-cycle with one insertion. The old sink bridge is live precisely if the source reaches it. For raw global detection give $x,r$ two shared permanent neighbours and only $r$ a link to the source. Before inserting the other link, the first is live exactly on reachability. After insertion it always lives. For online membership use independently closable source cycles and permanent sink cycles on the row–column network. **Here the queried event varies with the column.** See [level two](docs/CORE-CHANNELS.md#two) for the distinctions.

**Evidence.** [DemandCycle](Lean/Incidence/DemandCycle.lean) and [StarWindow](Lean/Incidence/StarWindow.lean) prove the counting, projection, peer, local support and repair lemmas. The model encodings, old quota tables, reductions and circuit analyses remain written proofs. [Test scope](docs/CORE-CHANNELS.md#scope).

<a name="oracle"></a>

## A single path incidence matrix for Core, Truss and Clique

[Overview](README.md#oracle) · [中文证明](docs/PATH-MATRIX.md#result) · [Checks](scripts/check_path_matrix.py)

**Path incidence theorem.** Take a public layered butterfly network with $m$ arcs. Rows are arcs, columns are source–sink pairs, and $M_{ij}$ records whether arc $i$ lies on the unique path for column $j$. Let $U$ denote the deleted arcs of an arbitrary subgraph. A column hits if it intersects $U$. Suppose a dynamic problem has the following realization on this public family.

1. The initial host and preprocessing are independent of $U$. Its size satisfies $m\le N\le m^{O(1)}$. Use deterministic exact word RAM with polynomial preprocessing and space and $\Theta(\log N)$-bit words.
2. At most $p=O(m)$ charged inserts encode $U$ or its complement. After any sequence of distinct misses, any unused column admits a constant number of publicly specified operations returning its hit bit.
3. Charge every encoding step and all probes in histories of misses, with an amortized bound starting immediately after preprocessing. Answers must always be correct. A probe can include a membership query.

Then the amortized cost is $\Omega(\log N/\log\log N)$ on the hard network family. With separate update and query bounds this applies to their sum.

**Proof.** A source and a sink determine the string at each level by replacing one coordinate per step. A hit means the sink is unreachable. By [Pătraşcu, Theorem 2](https://arxiv.org/pdf/1010.3783#page=4) and the [butterfly construction](https://arxiv.org/pdf/1010.3783#page=10), static reachability needs $\Omega(\log m/\log\log m)$ worst-case probes with near-linear $m\log^{O(1)}m$ space and logarithmic words. One can take polylogarithmic degree so that arcs and non-sink vertices differ only by a polylogarithmic factor.

Absorb the constant number of operations in a probe into the amortized budget $T$. After encoding, greedily execute only fresh **misses** costing more than $2T$. Fewer than $p$ such probes can run since at most $2p$ steps would exceed their total allowance. Save the [sparse memory snapshot](#path) and the consumed columns. Static preprocessing knows which paths miss. From this state simulate a new probe for at most $2T$ steps. A timeout certifies a hit. Otherwise return its answer. Used columns are misses. For $T\le\log m$ this costs $O(1+T)$ worst-case probes and $O(p(1+T))$ words using [static dictionaries](https://doi.org/10.1145/828.1884) and free recomputation of public initial memory. Larger $T$ already suffices. Padding the matrix to square costs polynomial public space and zero private writes for dummy rows.

**Peeling.** Use the [five-model threshold table](README.md#stream) one peer below each entry. Activate row switches for $U$ and a column switch per probe. For the [triangle cell](docs/TWIN-STREAM.md#matrix) and its [transfers](docs/TWIN-STREAM.md#transfer), a surviving cell exists precisely when an active row and column meet. For the [gate constructions](docs/TWIN-STREAM.md#gates) start with the return switch already on. The rest is acyclic, so every cycle needs an open row, a matrix one and an open column, independently of the order of activation. All other switches retain their private peers. Until the first hit the global construction has no old promotion, and in the separate membership construction the designated object stays dead. The first hit promotes an old object or activates the designated one respectively. No continuation after a hit is required. This proves unconditional necessity for constant time in both columns. The [OMv argument](#stream) additionally treats a single expensive final query.

**Core in seven models.** The core switches are bipartite with both quotas $B\ge3$. They directly give undirected and bipartite lower bounds. Orient rows toward columns and use a permanent bidirected clique of size $B+1$ sending arcs to rows and receiving arcs from columns for directed $(B,B)$. For multipartite quotas starting with $B,B$, supply all further fixed positive quotas by a permanent complete multipartite graph, joining only its third and later parts to original vertices. For signed minima $(B,c)$ make original edges positive, join originals negatively to one of two positive cliques of size $\max(B+1,c)$ with all cross edges negative. For induced degree in uniform rank $p$, pad each original edge by the same $p-2$ points from a permanent complete $p$-graph of size $B+p$. In each case permanent points support themselves, the original demand counts only original neighbours, and every switch remains a single edit with its peers. For temporal event Core take one timestamp. The surviving events are exactly the internal edges of the ordinary core. Negative global histories therefore have no old event promotion, and an old edge of the source ring reads the designated bit by ring forcing.

For simple uniform induced degree the matching thresholds are also $B-1,B$. If the marked vertex reaches degree $B$ and has $B-1$ peers, the union of the $B$ incident stars supports itself. Every outside endpoint has $B$ distinct copies of an incident record. A promotion occurs exactly when the marked degree suffices and some new-record endpoint was dead. Negative histories need only update degrees. With $B$ peers and sufficient degree, the peers already supported all outside endpoints before the edit. Only the marked vertex can rise, so its bit is updated from its degree. If the marked degree is insufficient the new record cannot participate. The [demand and window theorem](#channels) supplies sharp peer counts, including the other typed and temporal extensions.


**Maximal births.** For fixed $q\ge1$ let $a_j$ count missing arcs on path $j$. In the [tripartite host](docs/FROZEN-FLAG.md#lower) with no peers there are $q+a_j$ births. With one peer in the [multipartite row host](docs/LINK-INDEX.md#matrix) the count is $q-1+2^{a_j}$. Every column is nonempty. The [single-record transfers](docs/LINK-INDEX.md#models) preserve the bit for variable parts, mutual cliques, ordered transitive tournaments, positive signed graphs, a single fixed time window, and fixed-rank hypercliques. Use the specified insertion and projection assumptions. For [closed rectangles](docs/LINK-INDEX.md#rectangle) with any fixed number of peers, fill the first common column on the rows for **present** arcs only, at most $m$ writes. Every probe yields the $q$ nonempty prefixes, and a hit contributes the set missing the first common column. Earlier query rows avoid the new column. This proves the [five birth thresholds](README.md#links) unconditionally. The [growing tripartite budget](docs/TWIN-STREAM.md#birth) also has excess $a_j$.

**Extra freezes.** The zero-peer tripartite host freezes all ranks. In the ordinary one-peer host the outer blocks of the [path proof](#path) freeze all vertex tests. For $q\ge2$ replace one isolated link point by a clique of size $2K$, where $K$ exceeds the initial row and column population plus $q$. Give each row group and each of the $q-2$ remaining isolated points its own inner block of width two with $K$ ordinary parts. Keep the new clique adjacent to every column and no row. Each separate component still contributes one birth in a column link. Add the spare clique and outer blocks. The inner deletion argument uses only the degree bound $K$ after private vertices are removed. It therefore freezes every edge test as well. The stronger promise on **all higher ranks** in the [tree theorem](#path) needs its separate proof since a butterfly path may meet several missing arcs.

**Verification.** [ProbeSnapshot](Lean/Incidence/ProbeSnapshot.lean) covers path disjointness, elimination of negative prefixes, the amortized snapshot and timeout implication. The physical realizations and machine simulation above are written proofs using the cited static results. No matching general dynamic upper bound is asserted.


<a name="path"></a>

## Why the edge rank matters even when all higher ranks are frozen

[Threshold table](README.md#path) · [完整中文证明](docs/PATH-PEEL.md#result) · [Construction and index](scripts/path_index.py) · [Checks](scripts/check_path_index.py)

**Theorem.** Fix an integer $q\ge1$. Insert missing edges in a simple graph on a fixed vertex domain. At each step mark one endpoint with at least $t$ other vertices having its open neighbourhood after insertion. Supply one such peer if $t>0$. Decide whether more than $q$ maximal cliques are born. In the deterministic exact word RAM with polynomial preprocessing and space, words of $\Theta(\log N)$ bits and $N$ bounding vertices plus edges, the minimum $t$ for worst-case constant updates is as follows.

* Without any freezes, or freezing any collection of tests outside rank two, the minimum is **two**. This includes freezing every non-edge rank simultaneously.
* Freezing the full levels of a single fixed $(2,s)$, $s\ge3$, reduces the minimum to **one** for $q=1$. It remains **two** for $q\ge2$, even if we freeze every rank and every test.

For each rank $r$ independently, objects are $r$-cliques. Coordinate $i\ge1$ counts incident $(r+i)$-cliques all of whose $r$-faces survive. For each common coordinatewise increasing Boolean test $P$, take its own greatest self-supporting set. A freeze preserves every old membership bit of the specified tests at each step. This allows all thresholds on all coordinates and all joint tests. There is no feedback between ranks. The [two-peer algorithm](docs/LINK-INDEX.md#peel) and [edge index](docs/FROZEN-ORDER.md#index) allow arbitrary losses. We prove the converse with zero losses and an unconditional amortized $\Omega(\log\log N)$ bound one peer below each minimum.

**Path criterion.** Use a perfect binary tree with $H$ positions on each root-to-leaf path. Each node has a nonempty independent group of copies. Join two groups completely exactly for strict ancestry. Write $a$ for the maximum number of internal nodes with multiple copies on a path, ignoring leaf multiplicity. Write $T_m(i)=\binom mi$, zero outside range. At rank $1\le d\le H$, every face extends to an $H$-clique, giving the lower profile $T_{H-d}$.

If $a<d$, every face reads exactly $P(T_{H-d})$. For the upper bound process faces by decreasing depth of their deepest point, breaking ties by decreasing number of occupied multiple-copy nodes. Consider any surviving extension $W$ of the current face $X$. Take the deepest point of $W$ and all its repeated strict ancestors used in $W$, one point per such position. These at most $1+a\le d$ points fit in a $d$-subface of $W$. If $W$ reached deeper than $X$, or reached the same depth and used any additional repeated position, that subface would already be gone. Thus extensions can use only unoccupied singleton ancestors, at most $H-d$ choices. All coordinates obey the same upper bound. If $P$ rejects the profile, the indicated order removes everything.

If $a\ge d$, select two copies at each of $d$ repeated internal positions on one path, one point from each of two sibling leaves at the end, and one point at every remaining position. In this complete $H$-partite graph every $d$-face misses a doubled part. It has at least
$$
\binom{H-d}{i}+\binom{H-d-1}{i-1}
$$
extensions for every $1\le i\le H-d$. The difference is strict throughout that range. Keeping the original representative at each position gives an old face that rises in every individual level from the one-copy state.

**Projection at a hub.** Only insert spokes from $h$ into a fixed graph on $U$. Let $J$ be the induced graph on neighbours of $h$. Join a spare clique of size $|U|+1$ to all of $U$, avoiding $h$. For $2\le r\le |U|+1$, objects containing $h$ project exactly to rank $d=r-1$ in $J$. Indeed $T_{|U|+1-r}$ bounds all their raw profiles from above and those of projected faces from above. Every exterior object attains at least this profile within the exterior. If $P$ accepts it, exterior objects survive, so a supporting set in $J$ lifts together with the exterior and a supporting set upstairs restricts to one in $J$. If $P$ rejects it, both central sets are empty and the remaining system is fixed. Larger ranks have no central objects.

**Protecting an independent group.** To an independent public group $B$ of at most $b$ vertices attach a complete multipartite graph with $K$ ordinary parts of size $b$ and one special part consisting of $B$ and $b$ private vertices. All new points are private. Put $R_{K,b}(i)=b^i\binom Ki$. Partition the whole original graph, including the hub and spare clique, into such groups, keeping twins together and allowing singletons. Attach a separate block to each, taking $K$ equal to the original vertex count. Every vertex now reads $P(R_{K,b})$. For the lower profile retain $b$ points in each part including the desired vertex. For the upper bound remove private special vertices first, then ordinary parts, then the original vertices. Each batch has at most the stated profile when removed. At ranks at least two the blocks share no objects with the original system and no witness mixes systems.

We will also use these blocks inside $J$ with only a subset of $B$ present. At ranks $2\le d\le K+1$ each face in such a block reads $P(R_{K+1-d,b})$. The same equal-size subgraph suffices below. For the upper bound process faces meeting the special part first. The remaining witnesses can no longer use that part.

**Encoding coloured predecessor.** Take $n$ distinct coloured keys in a power-of-two universe $u=\Theta(n^2)$. A point asks for the colour of its predecessor, including equality, default blue. Split each red answer interval into disjoint dyadic intervals, at most two per scale. Use $2u$ leaves, one sibling pair per point. Dyadic intervals correspond to internal nodes. Put $b=\max(2,q)$ copies at each internal node and two at each leaf. Initially connect one per node to $h$. Mark each selected interval by connecting its remaining copies one at a time. Then probe distinct points in any order by connecting the second copy of their left leaf. Mark the non-hub endpoint of every edit and supply its original copy. Deleting that endpoint from a birth leaves a set extendible by its peer. Deleting the hub leaves a set extendible by a spare vertex. These exhaust the [possible losses](Lean/Enumeration/DeltaFamily.lean).

For $q=1$ the probe link consists of the active ancestor groups. A maximal clique chooses one from each, giving one birth for blue and two for red. Every marking edit has at least two births via distinct descendant leaves. Disjointness gives $a\le1$ throughout. By projection every rank $r\ge3$ stays frozen and the outer blocks protect rank one.

**Freezing rank two as well.** For $q\ge2$, before adding the spare clique and outer blocks, attach an inner block to each internal node group, with $K$ at least the maximum tree-graph degree of any internal copy. Add a clique $F$ of $M=bK$ vertices joined to all leaf copies only. All private inner vertices and $F$ are permanent neighbours of $h$. Each probe link gains a separate clique component. The two birth counts are now $2$ and $q+1$. Marking creates at least $b^K>q$ births through its block.

In $J$ at ranks $d\ge2$ the tree, each block and the graph on $F$ plus leaves meet only on independent groups. Every clique lies in one piece. For the last piece the fixed profile is $T_{M+1-d}$ for existing faces, by extending to size $M+1$ and processing faces meeting a leaf first. At rank one let $R=R_{K,b}$ and $T=T_M$. We have $R\le T$ by counting choices from $K$ groups of size $b$. If $P$ accepts $R$, everyone survives. Otherwise remove private special vertices, ordinary parts, and then internal tree vertices, whose remaining degrees are at most $K$. The leaves and $F$ survive exactly if $P$ accepts $T$, as seen by removing leaves first for the upper bound. Thus all old bits are frozen simultaneously.

**From amortized time to a static table.** The initial graph is independent of the keys and polynomial in $n$. Let $p=\Theta(n\log n)<u$ bound all marking edits. Suppose every legal history of length $L$ costs at most $Lt(N)$ after preprocessing. After marking, repeatedly execute any unused probe costing more than $2t(N)$ and record its answer. There must be fewer than $p$ such probes, since otherwise at most $2p$ edits would cost more than $2pt(N)$. At the resulting state every unused point is cheap to probe and still gives the correct answer.

A static cell-probe algorithm stores the used answers, machine state and last contents of addresses written online in [FKS dictionaries](https://doi.org/10.1145/828.1884). Initial contents can be recomputed for free from public parameters. Simulate any unused probe independently from that snapshot, handling its temporary writes locally. If $t(N)>\log n$ we are done. Otherwise the storage is $O(p(1+t(N)))$ words of $\Theta(\log n)$ bits and the worst query costs $O(1+t(N))$ probes. [Pătraşcu and Thorup, Sections 1.2–1.3](https://arxiv.org/pdf/cs/0603043#page=4) give $\Omega(\log\log n)$ for static coloured predecessor in this regime. Since $\log\log N=\Theta(\log\log n)$ this proves the claimed lower bound. On the specified two-phase tree histories alone it is tight. Store completed intervals by left endpoint with their right boundaries in a [van Emde Boas tree](https://ocw.mit.edu/courses/6-046j-design-and-analysis-of-algorithms-spring-2015/49c8fa24dffce58052c90d46ac800387_MIT6_046JS15_lec04.pdf). Marking always answers yes and a predecessor lookup tests coverage in worst-case $O(\log\log N)$ time.

**Zero peers.** Use the [tripartite construction](docs/FROZEN-FLAG.md#lower) with all dyadic intervals as rows, points as columns, incidence by containment, padding to a square and retaining $q$ permanent points. Each queried column meets zero or one selected rows, giving $q$ or $q+1$ births. [Every rank stays frozen with zero losses](docs/FROZEN-ORDER.md#zero). The same static table argument handles the remaining necessity at $q=1$.

**Scope.** [PathPeel](Lean/Incidence/PathPeel.lean) and [PathGain](Lean/Incidence/PathGain.lean) prove the finite extension and replacement lemmas under their stated interfaces. [ProbeSnapshot](Lean/Incidence/ProbeSnapshot.lean) proves the abstract snapshot, memory and decision lemmas. The tree instantiation, projections, blocks and machine reduction are written proofs. See [model transfers and open cases](docs/PATH-PEEL.md#scope). The [single-snapshot AC⁰ algorithm](docs/KNOWN-GAP.md#static) still applies.



<a name="order"></a>

## Which clique supports make online uniqueness easy?

[Thresholds](README.md#order) · [中文证明](docs/FROZEN-ORDER.md#result) · [Index](scripts/frozen_flag.py) · [Tests](scripts/check_frozen_order.py)

**Theorem.** At object rank $r=1,2$ count in coordinate $i$ the $(r+i)$ cliques containing the object whose every rank-$r$ subface survives. Apply a common increasing Boolean test $P$ to these coordinates and take the greatest self-supporting subset. Different tests have their own subsets. Freezing means preserving each old membership at every step. In the [insertion model below](#flag), fix $b\ge1$, a budget $q\ge1$ and ask if the number of maximal clique births exceeds $q$.

* Even freezing all increasing tests of the first $b$ **vertex** coordinates still requires two other twins for constant time.
* Freezing the complete levels of any one **edge** coordinate suffices with one other twin for $q=1$. This also holds for all thresholds of a common integer score monotone in each coordinate and strictly increasing whenever every coordinate increases strictly.
* Even freezing every increasing test of the first $b$ coordinates at both ranks separately, one other twin is necessary for $q=1$ and two for $q\ge2$. The [two-peer algorithm](#links) needs no freezes.

Upper bounds allow arbitrary losses. The [constant-time thresholds](#path) are unconditional. For the fixed finite coordinate sets in this section, OMv further excludes amortized $O(N^{1/2-\epsilon})$ updates one peer below the threshold even without losses. Here $N$ bounds vertices plus edges, all insertions are timed, preprocessing and space are polynomial, and one representative is supplied when a peer is promised. A single explicit snapshot still admits a [uniform AC⁰ test](docs/KNOWN-GAP.md#static).

**Counting the two forbidden subgraphs.** Use the [traced link proof](#flag) with a complete initial common neighbourhood of size $m$. The anchor edge attains the raw profile $T_m(i)=\binom mi$ inside a clique. Its level for the chosen score transfers by freezing and the twin swap. A subgraph containing the current edge and beating $T_m$ strictly in every coordinate on every edge is impossible.

For $m\ge3$ and $b\le m$, three doubled parts give at least $\binom{m-1}i+2\binom{m-1}{i-1}>T_m(i)$ on every edge. In the second obstruction the nine distinguished points are the two pairs, $v,j,k$ and the two extra points. The other $m-3$ points are universal. Every edge link contains a four-cycle joined to a clique of size $m-3$. For an edge consuming zero, one or two universal points, [finite verification](Lean/Incidence/FrozenPattern.lean) finds the cycle and the requisite zero, one or two replacement points inside the nine. The edge between the extra points realizes exactly this link. Thus the minimum is
$$
P_m(i)=[z^i]\,(1+2z)^2(1+z)^{m-3},\qquad
P_m(i)-T_m(i)=\binom{m-2}{i-1}-\binom{m-3}{i-3}.
$$
Use zero for out-of-range indices. The difference is positive at one and two. For $3\le i\le m$, comparing the binomial coefficients gives $(m-2)(m-i)>(i-1)(i-2)$. It suffices to test $i=b$, including the two small orders. This is the [exact cutoff](Lean/Incidence/FrozenOrder.lean) for strict improvement of this whole obstruction, with no claim of necessity for other methods.

When the test passes, the two geometric implications of [the original decision rule](Lean/Incidence/FrozenFlag.lean) hold verbatim. Otherwise store the link itself and inspect every multiplicity. For $m\ge\max(3,2b)$ the test always passes, and a complete link satisfies $\binom m2\le N$. Thus queries take worst-case $O(1+\min\{b,\sqrt N\})$ even when $b$ varies. The index takes $O(n^4)$ preprocessing time and $O(n^3)$ space on $n$ points. A single frozen order $i$ uses $b=i$.

**A strict separation from every smaller order.** For $k\ge2,w\ge3$, take a complete tripartite graph with parts $U,B,J$ of sizes $3,w,3$. Add $v$ seeing just the first point of each part. Join a clique $A$ of size $a=2k-3$ to everything. Insert all missing edges from $v$ to $B$, then to $U$, using the first point of the relevant part as peer. The final insertion gives $w$ births.

Put $m=a+2$. Away from $v$, each edge link contains an independent triple joined to an $a$-clique. Replace used universal endpoints by points of unused parts, reserving one whole part for the triple. The support lower bound $\binom ai+3\binom a{i-1}$ equals $\binom mi$ at $i=k$ and strictly exceeds it at every $1\le i<k$ by [binomial comparison](Lean/Incidence/FrozenOrder.lean). Each edge at $v$ belongs to an $(m+2)$-clique. Above $\binom mk$ at order $k$, remove edges from the two unconnected members of $J$ to $B$, then their edges to $U$ and $A$. Edges between $U,B$ now have only $A,v$ and the first point of $J$ available, so peel next. Remaining edges touching $U$ or $B$ have too few common neighbours, then only $m$ points remain. Thus every edge has precisely the same order-$k$ level throughout. Initially the edge from $v$ to the first point of $U$ has only $\binom mi$ witnesses at each order. At the end every edge at $v$ can use an extra choice from $U$ or $B$ outside the chosen clique for every smaller positive order. The whole graph then exceeds the old level for every one of these orders. [Full argument](docs/FROZEN-ORDER.md#separate)

**A common deletion order.** A set with internal profiles at least $T$ survives if $P(T)$ holds. If $P(T)$ fails, any sequence of batches with residual profiles at most $T$ disappears. Otherwise take the first batch containing a survivor. Identical residual systems after the batches have identical answers in this case. [Abstract proof](Lean/Incidence/FrozenSpectrum.lean)

For a public set $U$, take $d\ge |U|+1$ and $H=2bd$. Make two disjoint $(H+1)$ cliques. In each, join the first $H-d$ points to all of $U$. The tails are private. For $1\le i\le b$ the two fronts give each public point at least $2\binom{H-d}i\ge\binom Hi$ incident $(i+1)$ cliques. Indeed deleting $d$ points loses at most $d\binom{H-1}{i-1}$ subsets, a fraction at most $di/H\le1/2$.

For an arbitrary graph on $U$ and a hub $h$ with updates only between them, add these two cliques and a separate $(H+1)$ clique sharing only $h$. Every vertex reaches $T_H$. Delete tails and the private neighbours of $h$, then fronts, then the original domain. The residual degree is at most $H$ at each deletion. Every vertex therefore reads $P(T_H)$ for every increasing test. Applying this to the [one-peer matrix with a spare point](#links) preserves peers, edited links and absence of losses. This proves the vertex-only lower bound.

**Joint lower bound at $q\ge2$.** Keep the paired rows, paired columns and activation sequence of that matrix. Use $d=4n+q$ and $H=2bd$ for an $n$ by $n$ matrix. Put the following pieces inside the permanent hub neighbourhood.

1. A clique $F$ of size $H$ and $q-2$ independent points $J$, with no edges between the pieces. Both see all columns.
2. Two auxiliary cliques as above, with fronts seeing all row points and $J$.

Add the spare point avoiding $h$ and adjacent to all its possible neighbours. With all points except $h$ now forming $U$, apply the preceding vertex construction externally with $d'=|U|+1,H'=2bd'$. This freezes all vertex tests.

The spokes from $h$ to $U$ attain at least $T_H$ in the whole graph. Their edge profiles count cliques through the corresponding vertices inside the hub neighbourhood. Rows and $J$ use the fronts. Auxiliary vertices use their cliques, columns use $F$, and $F$ uses at least one permanent column point. Every other edge belongs to a clique of size at least $H+2$ since the outer front has size at least $H+1$. Thus $P(T_H)$ suffices everywhere. When it fails, delete spokes to inner tails, inner fronts, rows and $J$, columns, then $F$. Each endpoint then has at most $H$ remaining neighbours inside the original hub neighbourhood. The other edges form a fixed system once the spokes are gone. All old edge memberships are therefore frozen simultaneously for all these tests.

For a nonempty column $j$ the link consists of its active multipartite rows, $F$ and $q-2$ isolated points. The count is $q-1+2^{a_j}$ for $a_j$ activated incident rows. Skip empty columns. The peer and spare prevent losses. Fixed $b,q$ give linear vertices and quadratic edges. [Rollback](docs/TWIN-STREAM.md#cost) gives the conditional square-root barrier by [Henzinger et al., Theorem 2.7](https://arxiv.org/pdf/1511.06773#page=14).

**No peers.** In the [tripartite reduction](docs/FROZEN-FLAG.md#lower), only the triangle coordinate of an edge can be nonzero and all its levels are frozen. Higher object ranks have no positive extension coordinates. For vertices, complete tripartite blocks of part size $K$ give at least $(2K,K^2,0,\ldots)$. Remove private vertices, then the common set $P$ of the construction, then the original domain. At each deletion the two opposite shores supply at most $K$ neighbours each, proving the matching simultaneous upper bound. This even freezes every increasing test at every rank separately.

**Growing order.** For $q=t=1$, fixed rational $0<\alpha\le1/2$ and only $(2,b+2)$ frozen, OMv excludes amortized $O(b^{1-\epsilon})$ time at $b=\Theta(N^\alpha)$. Split the matrix into square blocks of side $l=\lceil n^{2\alpha}\rceil$, padding boundary blocks. Use the one-peer budget-one construction separately in each block with $b=l+3$. A clique takes at most one point per row group, one column point, and at most one of the hub and spare. Thus all target levels are zero. Pad each instance to size $\Theta(n^2)$ using isolated points. Over $n$ pairs, rolling back and combining block answers would cost $O(n^3/l+n^3/l^\epsilon)$. This argument leaves open a requirement of positive support on each query edge.

**Transfer and formal scope.** Use variable parts or the mutual or fixed-window projection with its own maintenance cost. For sign-preserving peers and balanced cliques allowing one faction, each balanced clique through an edge lifts uniquely through a fixed lift of that edge. This preserves every coordinate in every round, so the [atomic two-sheet update](docs/FROZEN-FLAG.md#models) applies. All-positive signs give the lower bounds. The three Lean modules above cover the finite pattern, arithmetic and abstract peeling implications. Graph embeddings, interpreting the counts, combining the interfaces, reductions and time analysis are written proofs. [Scope and tests](docs/FROZEN-ORDER.md#audit)

<a name="flag"></a>

## A frozen Truss separates birth budgets one and two

[Matrix](README.md#flag) · [中文证明](docs/FROZEN-FLAG.md#result) · [Index](scripts/frozen_flag.py) · [Checks](scripts/check_frozen_flag.py)

**Theorem.** In a simple graph insert a missing edge $xz$ at each step. Mark $x$ and supply a peer $r$ with the same open neighbourhood after insertion. Marks and peers can change. Suppose every old edge retains its triangle peeling level, measured in units of support. Then detecting whether more than one maximal clique is born takes worst-case $O(1)$ time per insertion, even with unrestricted losses and unbounded clique size. No core promise is needed. For every fixed budget $q\ge2$, one peer still admits the [OMv lower bound](docs/LINK-INDEX.md#freeze) under both freezes with no losses. The [two-peer index](#links) works for all fixed budgets. We use the [online word RAM](docs/TWIN-STREAM.md#result) with polynomial preprocessing and space and charge every step.

**Tracing one edge.** Send $x$ to $r$ and fix the other points. The post graph pulls back the old graph along this idempotent map $f$. Compose the maps to keep a name $\rho(a)$ in the initial graph and bucket counts $c_i$. Only one name changes. Levels also pull back because the old edges are frozen and the new edge is interchangeable with $rz$. If $w$ was adjacent to $f(b)$ it is now adjacent to $b$. Indeed the old edge persists, so apply pullback and $f^2=f$. This one-sided implication composes over any interval. Hence adjacency of the changing name of a fixed point to a surviving name can only grow. Take a later preimage of that name and trace it back.

Let $u,v,p$ be the pre-step names of $r,z,x$. In the initial graph $uv$ is present and $p$ avoids both endpoints. Write $S=N(u)\cap N(v)$, $m=|S|$ and $C=S\cup\{u,v\}$. The new cliques correspond to maximal cliques of the post link $\rho^{-1}(S)$, including the empty clique for an empty link. If $S$ is incomplete, two incompatible points persist along the traced edge. Each old common neighbour stays common by one-sided transfer. Whenever the incompatible pair is joined, the marked point and its peer form a fresh incompatible pair in the link. Thus there are at least two births.

Otherwise every original point $i\in S$ keeps its name. At any prefix, $u,v$ still have preimages. Transfer keeps $i$ adjacent to them, so its name lies in $S$. A different name would make the initial adjacency $i\sim\rho(i)$ transfer to a loop. The post link is complete multipartite with $D=\prod_{i\in S} c_i$ births and no empty part. The initial level of $uv$ is exactly $m$ by the clique $C$ and the common-neighbour bound. Thus $xz$ has level $m$.

**Two forbidden subgraphs.** Suppose some $d\in S$ has a second copy. Form a base with $x,r$ for $u$, two copies of $d$ including the original, $z$ for $v$, and each original point of $S-\{d\}$. This uses $m+4$ vertices.

1. An outside point seeing all but possibly one singleton would give three doubled parts. Ignore any extra edge within a part. Among $m+5$ vertices only three disjoint pairs are missing, leaving at least $m+1$ internal triangles per retained edge, contradicting the level of $xz$. Only $d$ can repeat in $S$. Also $z$ is the original $v$, since otherwise the latter sees the whole base except possibly $z$ by transfer.
2. Define $Y_j$ by $a\notin C$ and $N(a)\cap C=C-\{v,j\}$ in the initial graph, for $j\in S$. If $j\ne d$, a point of $Y_j$ is outside the base and sees everything except possibly $v,j$ by transfer. Gaining either would trigger the first obstruction. Its name therefore stays in $Y_j$ throughout, since entering $C$ at $v$ or $j$ would gain the other. If $a\in Y_j,b\in Y_k$ were initially adjacent with $j,k,d$ distinct, add both to the base. On $m+6$ vertices, omit the two copy pairs and $av,aj,bv,bk$. The endpoints of each retained edge exclude at most three other points together. Only $a,b,v$ miss two neighbours each, and the only adjacent pair among them shares a missing neighbour. Again every retained edge has support at least $m+1$. Thus every edge joining different types touches type $d$.

There is also an exact loss statement in this complete-link case with $D>1$. Each birth minus $z$ is already maximal before the edit. An extender would see both pairs of copies and give the first obstruction at $v$. These deletions are distinct. Deleting $x$ always permits extension by $r$. The [loss formula](Lean/Enumeration/DeltaFamily.lean) gives exactly $D$ losses. Hence with at most one loss only the completeness bit is needed.

**Sharpness with both freezes.** For any $b\ge2$ take a complete tripartite graph with parts $U=\{r,x\}$, $B=\{d_1,\ldots,d_b\}$ and $J=\{j,a\}$. Add $v$ seeing only $r,d_1,j$. Insert $vd_i$ for $i=2,\ldots,b$ with peer $d_1$, then $vx$ with peer $r$. The last traced link starts as the edge $d_1 j$ and ends with $b$ copies of $d_1$, giving $D=L=b$. Every edge has level two throughout. Minimum support is two, and at three first remove edges from $a$ to $B$, then from $U$ to $B$, then all remaining edges meeting $B$ or $a$, leaving at most four points missing $rx$. To freeze all core numbers too, put each of $U,B,J,\{v\}$ on one shore of its own complete bipartite block with both shores padded to $b+6$. All private points have degree $b+6$ and the original domain has size $b+5$. Block edges stay triangle-free, preserving peers and links. [Construction](docs/FROZEN-FLAG.md#many)

**Index for arbitrary losses.** For each ordered initial edge store the completeness bit. In the complete case also store for every $p$ whether some $w\notin S$ sees $p,v$. If so, $w$ saw $x,z$ before the step, so its post name duplicates a fixed point of $S$. Finally select any one initial edge between different types and store its two type indices. If there is no such edge, store the sole nonempty type index if unique, or an empty list otherwise. Answer yes on incompleteness, the outside witness, or multiplicity above one in a listed bucket.

To prove completeness suppose $d$ repeats without an outside witness. Trace an earlier move from a different name $y$ into $d$. The changing point and its peer were nonadjacent, so $y$ avoids $d$ and lies outside $C$. All names in $C$ were occupied. The move must achieve adjacency to every name in $C-\{d\}$ with one new edge, and $y$ misses at least one of $u,v$. If it missed $u$, it saw $v$. Also $p$ was still occupied and adjacent to $d$ since the original $d$ saw $x$ before the query. The move spent its edit on $u$, so $y$ already saw $p$, an outside witness. Consequently $y\in Y_d$ and the edit went to a preimage of $v$. If any other type $Y_j$ exists, take an original member. Its name at that move still belonged to $Y_j$, hence saw $d$. The edit was already spent, so this name saw $y$ initially. Thus there is a cross-type edge, and every choice finds $d$ by the second obstruction. With none, $Y_d$ is the only nonempty type. Direct addressing takes $O(n^4)$ preprocessing time and $O(n^3)$ space on $n$ vertices.

**Necessity of Truss freezing.** In the [one-peer matrix construction](#links) with its spare vertex, put all original points except the hub into one part of a complete tripartite block of part size one larger than that set, keeping internal edges. Give the hub a separate such block sharing just the hub. All core numbers equal twice the part size, by deleting private vertices above that level. This preserves the peers, links and absence of losses. Core freezing alone therefore still admits the lower bound at budget one.

**Necessity of a peer.** Even tripartite graphs suffice with both freezes. For an $n$ by $n$ Boolean matrix put a hub in the first part. Use $k=n+q+1$. The second part $B$ has the rows, $q$ permanent points and $k$ points $Z$. The third part $J$ has the columns and $k$ points $W$. Add matrix edges, join permanent points to all columns and join all of $B$ to $W$. The hub sees the permanent points and $Z,W$. Insert selected row spokes before selected column spokes.

Set $K=1+\max(|B|,|J|)$. Add $K$ points $P$ in the first part. Make two complete tripartite blocks of part size $K$ on $(P,B,\text{private})$ and $(P,\text{private},J)$ with private padding. Give the hub its own block as above. All core numbers are $2K$ by removing private vertices then $P$ above that level. Block edges and original base edges have level $K$ using the blocks and $P$. Above $K$, edges incident to private points peel first, then those meeting $P$, then the original graph. Non-column spokes have level $k$ using $W,Z$ and the edges to $W$. A new column spoke has exactly $q+a_j<k$ common neighbours for $a_j$ selected rows incident to that column. All supports are available and this number never changes. Above $k$, remove column spokes, then spokes to $B$, then those to $W$. All old labels are thus frozen. Every edge belongs to a triangle and every maximal clique is a triangle. There are no losses and the column birth count is $q+a_j$. With $O(n^2)$ records and $O(n)$ steps per pair, [rollback](docs/TWIN-STREAM.md#cost) and [Henzinger et al., Theorem 2.7](https://arxiv.org/pdf/1511.06773#page=14) exclude amortized $O(N^{1/2-\epsilon})$ updates under OMv for fixed $\epsilon>0$.

**Transfer.** Variable-part cliques use a part per twin group and singleton parts elsewhere. For mutual and fixed-window cliques use ordinary triangle levels of the [projection](docs/LINK-INDEX.md#models), charging projection maintenance separately. For balanced cliques, require sign-preserving peers, one sign per pair, insertions on empty pairs and frozen balanced-triangle levels. Allow a single faction. The [two-sheet cover](Lean/Signed/SignCover.lean) preserves peeling rounds, and fixing one lift of the edit gives a [bijection on maximal solutions](Lean/Signed/SignedMax.lean). The two disjoint lifted edits happen together. The joint copy is idempotent. Each marked lift gains just one neighbour. The other moving lift was nonadjacent to its destination peer's physical pair of lifts, so it cannot be a required old neighbour of the destination in the move argument. The new edge's other lift cannot remove the replacement incompatibility. Update both names atomically and read one lifted link. Lower bounds use all positive signs. [Details and limits](docs/FROZEN-FLAG.md#models)

**Formal scope.** [FrozenDense](Lean/Incidence/FrozenDense.lean) certifies both missing-edge patterns and forces higher support given an embedding. [FrozenFlag](Lean/Incidence/FrozenFlag.lean) proves transfer, pinning, move constraints, existence and size of the table, and the two-way decision rule under `History`. The embedding of actual histories, the two geometric implications in `History`, loss count, time bounds, reductions and atomic update transfers are written proofs. [Evidence and open cases](docs/FROZEN-FLAG.md#audit)

<a name="links"></a>

## How many twins make the birth threshold easy?

[Thresholds](README.md#links) · [中文证明](docs/LINK-INDEX.md#result) · [Three indices](scripts/link_index.py) · [Tests](scripts/check_link_index.py)

**Theorem.** Count the maximal faces born on a single insertion, truncating the result at $q+1$ for fixed $q\ge1$. Use the [certified insertion model](#stream) with time charged on **all histories**. With polynomial preprocessing, one other twin suffices for constant time in three-part graphs. Two suffice for ordinary cliques of unbounded size and hypercliques of fixed rank. These twin counts are [unconditionally necessary](#oracle). For maximal bicliques no fixed number suffices. The lower bounds already hold for the bit asking whether the count exceeds $q$.

**The link.** For a feasible seed $A$ take all sets disjoint from it that extend it to a face. The resulting hereditary family is its link. When a single missing record is restored, the [births](Lean/Enumeration/DeltaFamily.lean) are exactly the maximal faces containing its point set. Use this set as seed. In the models where a sufficiently large face cannot contain two twins, let $f$ send the marked point $x$ to its peer $r$ and fix everything else. Trace the final seed backwards along these maps. The link of $f(A)$ before a step is contained in the link of $A$ afterwards. If the seed changes, swap the two twins in each old anchored face. A set in the new link maps injectively to a set in the old link and the converse holds for every such injective lift.

Maintain the composed map $\rho$ to the initial names and its inverse buckets by a single move per step. At query time the initial seed is $\rho(A)$. Delete empty names from its initial link. Every maximal face of this restriction contributes the product of its bucket sizes, by choosing one point per name. Each strict extension of its image would lift to a strict extension using a fresh name. [LinkLift](Lean/Incidence/LinkLift.lean)

**Why a bounded table suffices.** Use the graph of one- and two-point faces of the link. Higher faces are retained separately. Along the traced history, both vertex and edge facts persist and pull back along each step. Write $F$ for the initial graph and $G$ for the current one.

1. A vertex $a$ with $\rho(a)\ne a$ has a distinct substitute $b$ whose open neighbourhood contains its own, so $a,b$ are nonadjacent. The newly copied point has its peer. An old inclusion pulls back unchanged unless the substitute itself is edited. In that case a new edge from $a$ to its substitute would require an old edge from $a$ to the peer, hence one between substitute and peer, impossible. [LinkCopy](Lean/Incidence/LinkCopy.lean)
2. Two distinct points with equal **closed** neighbourhoods in $F$ stay alone in their respective buckets when each step has two other twins. At the first violation involving $a$, its equal-row partner $b$ is still fixed. If $a$ leaves, its peer has an initial name adjacent to $b$ but nonadjacent to $a$. The only possible name is $a$. If a new point enters the bucket of $a$, a second peer provides the same contradiction. [LinkRows](Lean/Incidence/LinkRows.lean)
3. Suppose at most $q$ maximal faces remain. Label each current point by its $q$ membership bits. Two closed neighbours are precisely a pair sharing a bit. Every moved point has a unique closed row, since a substitute precludes an equal-row partner. Thus there are at most $2^q$ moved points. Encode each initial point that moved by its current signature. For an unmoved point give its current signature and its initial closed adjacency to each possible moved signature. These two kinds of codes use distinct tags. Equal codes force equal initial closed rows, since adjacency between unmoved points never changed. [LinkKernel](Lean/Incidence/LinkKernel.lean) · [LinkQuery](Lean/Incidence/LinkQuery.lean)

Consequently more than $2^q(1+2^{2^q})$ singleton closed-row classes at the initial seed certify overflow. Otherwise precompute a [static capped table](docs/KNOWN-GAP.md#static) for each deletion mask on those singleton names, storing only the singleton factors of each product. Other factors stay one. Select the mask by the current zero buckets. The cost is constant for fixed $q$ with a large parameter dependence.

**Peeling an ordinary clique table.** In ordinary graphs the initial list can be truncated directly. If a maximal clique disappears it extends to a birth. Only a deletion of the endpoint opposite $x$ can give a lost clique, since a loss must contain $x$. Thus distinct old maximal cliques have distinct completions. When the seed changes, swap its representative instead. Conversely a new maximal clique maps to an old maximal clique, since a further extension of the image would also extend the new clique. Thus the initial count cannot decrease and a full initial list gives the weighted count with zero factors allowed.

For each initial maximal link clique $C$ start with $R=C$. While another maximal link clique $D$ misses exactly one point of $R$, remove that point from $R$. Each $D$ pays at most once. At termination the only initial link vertex nonadjacent to $a\in R$ and adjacent to all of $R-\{a\}$ is $a$ itself. Otherwise extend the alternative to obtain another deletion. The first violation argument of step 2 now fixes every bucket in $R$. Hence at most $q-1$ factors per term remain. This gives $O(q^2)$ time for polynomial budgets after [polynomial-delay preprocessing](docs/ENUMERATION.md#delay). [LinkPeel](Lean/Incidence/LinkPeel.lean) For triples the initial list can actually shrink. In a complete triple system excluding simultaneous twins, filling a missing triple on one twin can coalesce two of its maximal extensions. [Example](docs/LINK-INDEX.md#peel)

**Bounded size.** For each face up to the fixed size bound precompute its extension list. Begin with seeds at least one below the record rank. For an injectively mapped face, its current extensions are the inverse image of its mapped list and include that original list. If the seed collapses, any extension reaching record rank is impossible. Output the initial list first, then walk its inverse buckets suppressing already emitted points. Bucket openings and repeated points each cost at most the original length. A queue releasing one result per fixed number of operations gives constant delay. Starting at the insertion, recursively try every extension in depth-first order. Leaves are maximal, and the number of visits per answer is bounded by the factorial of the height. Any prefix visits only paths to discovered leaves and the current stack. Direct-address deduplication and the same queue schedule give constant delay including termination. Test each deletion of an inserted endpoint for old maximality using the old names to obtain joint reporting. [LinkFibre](Lean/Incidence/LinkFibre.lean) · [Details](docs/LINK-INDEX.md#height)

**Matrix lower bounds.** For an $n$ by $n$ Boolean matrix give each row and column a pair of vertices with one marked. Join distinct row pairs completely and join row to column pairs on ones. Columns are independent. A hub $h$ initially sees all unmarked vertices. Insert selected row spokes first and then selected column spokes. Each update supplies one peer. For a nonempty column $j$ the common neighbourhood induces the complete multipartite graph of its incident rows with one or two vertices available per row. Add $q-1$ mutually independent common neighbours of $h$ and the columns, avoiding rows. The step creates $q-1+2^{a_j}$ maximal cliques where $a_j=\sum_i u_iM_{ij}$. Skip empty columns. Compare only at column steps, charging all row steps. A spare neighbour of every possible neighbour of $h$, avoiding $h$, prevents losses. [Proof](docs/LINK-INDEX.md#matrix) · [LinkMatrix](Lean/Incidence/LinkMatrix.lean)

For any fixed $q\ge2$ this remains hard with **all Core and Truss labels frozen**. Retain the unmarked points of empty columns and skip their queries. Take $n\ge q$, $k=4n+q+1$. In the hub neighbourhood add a complete bipartite graph $W,Z$ of part size $k$. Join $W$ to the rows. Replace the $q-1$ extra points by one clique of size $k-q+2$ and $q-2$ independent points, all adjacent to the columns. Only the independent points also see $W$. The link count is unchanged. The whole hub neighbourhood has minimum degree $k$. Above that level remove $Z,W$, then the rows and the extra independent points, then the columns and the clique. Add the spare vertex, let $U$ be all vertices except $h$ and set $L=|U|+1$. Put $U$ inside one part of a complete tripartite block of part size $L$, preserving internal edges. Attach a second such block at $h$ alone. Private degree $2L$ certifies uniform coreness. All edges internal to $U$ have at least $L$ supports, so original spokes read exactly the hub-neighbourhood core levels. Above $L$ the edges between the two private parts peel first, then the remaining private edges and the original graph. Hence original spokes have level $k$ and other edges level $L$. [Full verification](docs/LINK-INDEX.md#freeze)

For rectangles use $q$ common columns $T$ with first column $b$, and matrix columns $y_j$. Each matrix row has $t$ other copies covering $T$ and its incident matrix columns. Only the marked row lacks $b$. Fill it exactly on zero input bits. Give column $j$ a query row and $t$ peers covering $T$ and $y_j$, initially missing only the query cell at $y_j$. Include a row for every nonempty proper prefix of $T$ together with $y_j$. The distinct row intersections at this query are $q$ prefixes including $T$ if there is no hit. A hit also gives $T-\{b\}$. This works for every fixed $t$ because two peers can coexist in a rectangle. [Proof](docs/LINK-INDEX.md#rectangle)

All graph hosts have $O(n^2)$ records and $O(n)$ updates per vector pair. By [rollback](docs/TWIN-STREAM.md#cost) and [Henzinger et al., Theorem 2.7](https://arxiv.org/pdf/1511.06773#page=14), OMv excludes amortized $O(N^{1/2-\epsilon})$ updates for fixed $\epsilon>0$. Use separate parts for row groups, all positive signs, a common timestamp or a total order of groups to transfer the ordinary construction. For mutual arcs preload reverse spokes. For rank $p$ add $p-2$ tags. All records respect group exclusion, and records containing all tags require their remaining pair to be a graph edge. Each edit inserts exactly one record. Size $O(n^p)$ gives the exponent $1/p$. [Model restrictions](docs/LINK-INDEX.md#models)

**Growing budgets on tripartite graphs.** The birth count is the larger of one and the number of common neighbours. Without peers, the [heavy-pair counts](scripts/triangle_flag.py) take amortized $O(\sqrt N)$. For the matching lower bound use single row and column points with the matrix edges, no spokes initially and $q$ extra row-side common neighbours for every column and the hub. With a peer use the better of the counter and bounded-height enumeration. For $q=\Theta(N^\alpha)$ and fixed rational $0<\alpha\le1/2$, even full freezing and arbitrarily many fixed peers do not permit $O(q^{1-\epsilon})$ amortized time under OMv. Partition the matrix into blocks of side $b=\lceil n^{2\alpha}\rceil$. Preprocess each independently with the [uniform freezing construction](docs/TWIN-STREAM.md#birth) and pad with disjoint equal blocks to size $\Theta(n^2)$ per instance. Their threshold is $\Theta(b)$. The OR over blocks takes $O(n^3/b+n^3/b^\epsilon)$ total online time for $n$ pairs, a contradiction. [Rates](docs/LINK-INDEX.md#rates)

[Formal scope](docs/LINK-INDEX.md#audit) includes 31 declarations on shadow graphs, maximal lifts, rigidity, encoding, scheduling inequalities and the Boolean tests. The realizations and running-time reductions are written arguments.

<a name="stream"></a>

## When can the same lookup be reused after the next insertion?

[Online matrix](README.md#stream) · [中文完整证明](docs/TWIN-STREAM.md#result) · [Implementations](scripts/twin_stream.py) · [Recompute the layers](scripts/check_twin_stream.py)

**Theorem.** Take fixed $B\ge2$, with $B\ge3$ for Core. The ordered pair of thresholds for a global flag on negative histories and membership on all histories is $(B-1,B)$ for Core and Bitruss, $(B,B)$ for triangle Truss and cycle/flow D-Truss at $(B,B)$, and $(B,B+1)$ for intersection Hypertruss of fixed rank at least three. These are the [one-step old-table thresholds](#pins) wherever the two statements overlap.

Each step inserts one simple record and marks a point $x$ with at least $t$ other [post-insertion twins](docs/CLONES.md#models). The marked point may vary. Supply one such name $r$ when $t>0$. We allow polynomial preprocessing and space on a deterministic word RAM, $N$ bounding vertices plus records and attributes drawn from polynomial domains. At or above each threshold the time is constant. Global answers must always be correct, with time charged only on histories in which no old object ever enters the target layer. Membership queries may name any object at any time. The [path incidence theorem](#oracle) gives unconditional necessity for constant time. Below each threshold, OMv further excludes amortized $O(N^{1/2-\epsilon})$ updates for any fixed $\epsilon>0$. For membership this already holds with a single final $O(N^{1-\epsilon})$ query on a fixed initially dead object, charging only histories where it stays dead.

**Composition.** Let $f$ send $x$ to $r$ and fix the other points. Whenever the new relation is the old relation evaluated at $f$ of its arguments, store only the initial table and a map $\rho$ from current to initial names. Assign $\rho(x)\gets\rho(r)$ by value. This realizes $\rho\circ f$. If every old fact also persists, the same rule handles positive existential tests with free parameters, allowing variable identifications. Map a new witness through $f$. Conversely take an old assignment at the mapped parameters, retain it in the new relation, then change just the parameters back. Idempotence makes the images of every atom equal. [TwinCache](Lean/Incidence/TwinCache.lean)

For record objects at the [clean freezing thresholds](docs/CLONES.md#models), post-insertion symmetry gives exactly this membership rule, including on positive steps. For a global test let $L(v)$ count old live records incident to $v$ and $b$ be the old bit of the representative of the new record. When the clean bits freeze, $L(r)-b-L(x)$ counts promotions among old records through $x$. On a negative step update the single new bit and incident counts. On a positive step rebuilding is allowed. Core uses the [endpoint test](docs/CLONES.md#core) with $B-1$ other twins. With $B$ only the marked point can promote, when its degree crosses $B$. Without a named peer, keep equal residual incidence vectors in lists keyed by shared binary tree roots. Intern identical child pairs at each height by direct addressing. Each insertion changes a constant number of logarithmic paths, giving [logarithmic time](docs/TWIN-STREAM.md#copy).

**Butterflies.** Orient the edited point as row $x$, with new column $y$. Use the [single-step lemma](docs/PINS.md#wing). At post-degree one there is no change and the new cell is dead. At degree two, with old neighbour $c$, the old cell promotes exactly when at least $B$ rows already cover both $c,y$. At larger degree there are at least $2(B-1)$ butterflies. A promotion occurs exactly when some $xj,iy,ij$ are all present and one is dead. Precompute this last test even for occupied anchors, with no inequalities. Absence of $xy$ ensures distinctness at query time. Both colours of present cells persist on negative steps, so composition applies. [WingHistory](Lean/Incidence/WingHistory.lean)

Track a column pair only while a degree-two row covers it. Keep a list of such rows and count all covering rows up to cap $K=B$. Do this for both orientations. When a row leaves degree two, unlink it and retire empty lists. Entering degree two increments only one pair. If previously untracked, the insertion must have copied a column, since a row copy already has a degree-two peer. The two columns now coincide so use the new column degree. For a wider row insertion, copying the row makes every affected tracked pair already saturated by $K-1$ wide peers and a distinct tracker. Copying a column can affect just its pair with the peer, since every old degree-two tracker containing the column also contains the peer. With $t\ge B$ use $K=B+1$. Only an entry into degree two gives promotions. Besides the old singleton, promote the $2B$ cells of the old pair exactly when the old count was $B$, in which case the list contains all those rows. The new cell lives at post-degree at least two. [TwinThreshold](Lean/Incidence/TwinThreshold.lean)

**Intersection support at $t=B$.** Take $B+1$ copies including $x$. By the [exceptional set theorem](docs/PINS.md#intersection), first check whether a previously dead clean record occurs in a triangle using multiple copies. If none does, the clean bits freeze. Exactly one rooted test suffices. In the peer's star remove its root and ask for three remainders $A,D,E$ with $D,E$ disjoint and $A$ meeting both. One must be the inserted remainder and one record must be dead. Assign different indices to $A$ and the pair $D,E$ to realize the triangle after insertion.

For necessity, a triangle using two copies and a record outside the class can already use arbitrary clean indices for both partners. If three remainders meet pairwise, each clean record has $B^2-1$ choices excluding three equal indices. These families already support themselves. Otherwise a disjoint pair must have the same index, giving exactly the test above. Without the inserted remainder all $B+1$ copies would already suffice.

Cache participation by root and record. On a negative step a new occurrence at a clean anchor needs the insertion. Swap $x$ with a peer unused by the other two records, obtaining an old occurrence with the same colours. At $B=2$ both peers might be occupied. Then the root lies outside the class. Change just the inserted record's index to that of $A$, or to that of $D$ if the insertion plays $A$. No required intersection disappears, the disjoint pair stays disjoint, and the records stay distinct. For a dirty anchor apply post-insertion symmetry to the entire anchor first. Thus the cache composes. [StarHistory](Lean/Incidence/StarHistory.lean) covers the spare-index argument and the abstract transfer.

**Matrix host.** Discard zero rows and columns of the Boolean matrix. For each row and column take a group of $B$ points with one marked point. For every 1 join the two groups completely and add $B-1$ private common neighbours of the groups. A shared third-part vertex $h$ initially sees every unmarked point. Each vector bit set to one adds its marked point to this star, producing $B-1$ peers. Any surviving cross edge needs every private point and $h$. Each required private arm needs every opposite point. This forces the cell and both marked spokes. A hit conversely gives a complete tripartite block with $B$ points per part. On negative prefixes every present edge has level exactly $B-1$, by the private points and unmarked neighbours. No old maximal triangle is lost. [TwinProduct](Lean/Incidence/TwinProduct.lean)

For a fixed probe add a column-side point $p$ adjacent to $h$ and all row groups. Protect its edges to each row group in one complete tripartite block using that group and otherwise fresh vertices besides $p$. Add $B-1$ new row-side common neighbours of $h,p$, protecting each of their two incident edges separately in fresh blocks. Without a hit each original row spoke gets at most one extra triangle, so $hp$ has just $B-1$ supports. With a hit it gets another. Above $B$ private blocks and cross edges peel first, then the spokes and remaining triangles.

The same host works for three parts with one missing-part demand per edge, all positive signs, or a common timestamp. Orient cyclically and use the [sink construction](docs/PINS.md#directed) with one group per original row or column and singletons elsewhere. This preserves all old directed threshold pairs on negatives. For intersection support pad edges by $r-2$ points shared precisely within each shore-pair type. Two equal types touching a third force a triple intersection, and three different types give exactly the original triangles. [Transfers](docs/TWIN-STREAM.md#transfer)

**Independent gates.** Subdivide arcs of the [online chain construction](docs/ONLINE.md#matrix-input) into gates requiring the destination. Each chain vertex needs some live successor. A live set exists exactly on a hit after the return arc is enabled, and then contains the source in the greatest solution. Use the [two Core column switches](docs/CLONES.md#core) or [two butterfly boards](docs/PINS.md#ports) independently on each optional arc. With $B-2$ peers, an enabled switch still needs its gate and no promotions occur off a cycle. With $B-1$ peers, the port can survive independently but the source still requires a cycle. Each butterfly step has four maximal biclique births.

For the intersection probe give each optional [flag gate](docs/TEMPORAL.md#truss) an extra unglued hole. Protect seven of its eight rim incidences in private cliques of order $B+2$. Give the logical vertices $B-2$ universal neighbours with each new spoke similarly protected. The remaining rim edge has at most $B-1$ supports. Pad every graph edge privately to rank three. For that last edge $T=\{\ell,w,a\}$ with private tag $a$, add fresh $U=\{\ell,v,g\}$ and $B+1$ copies of $D_i=\{i,a,v\}, A_i=\{i,a,c\}, E_i=\{i,c,d\}$. Only $A_0$ is initially missing. The added triangle types are exactly $T,U,D_i$ and $A_i,D_j,E_j$ for $i\ne j$. With $A_0$ absent, peel $E_j$ for $j\ne0$, then all $A$, then $E_0,D,U,T$. With it present the switch and $T$ support themselves. Separate padding per role preserves the witness list at higher ranks. The [physical proof](docs/TWIN-STREAM.md#gates) uses the [internal switch argument](Lean/Incidence/LostIndex.lean).

All hosts use $O(n^2)$ space in records and vertices and at most $2n+1$ insertions per vector pair. Apply [rollback and timeout](docs/ONLINE.md#time) at the negative-history budget. A timeout certifies a hit. Over $n$ pairs the claimed fast bounds would give $O(n^2+n^{3-2\epsilon})$ online time for $0<\epsilon\le1/2$, contrary to [Henzinger et al., Theorem 2.7](https://arxiv.org/pdf/1511.06773#page=14) under OMv.

**A low-support separation.** With at least $B$ copies counting $x$, live spokes from $x$ project exactly to the $B$-core of its induced neighbourhood. Projection gives minimum degree, and all copies support the core's internal edges. [TwinLocal](Lean/Incidence/TwinLocal.lean) At two, insertion of $xz$ promotes an old edge exactly when $z$ lies in this core with a core neighbour $w$ such that $xw$ or $zw$ was dead. Otherwise removing the insertion and adjoining the old live set retains any putative gains. This is in L. For hardness use the [ORD forest construction](docs/BIPARTITE.md#low), using a fresh first vertex on the ordered line to keep the tested points distinct. After subdivision add $z$ adjacent to both. Add two independent universal vertices with only $xz$ missing. The old $x$ neighbourhood is a forest, so no base edge can use both hubs at level two. The full old table is locally computable. The insertion causes a gain exactly when the tested points are connected. Thus this one-step global problem is L-complete under AC⁰ reductions.

**Frozen labels and an online birth threshold.** For any fixed $t\ge1$, even if every vertex has core number $2K$ and every edge has Truss level $K$ throughout, OMv excludes amortized $O(N^{1/2-\epsilon})$ updates reporting whether more than $q$ maximal cliques were born. We can require zero losses and charge only histories with every answer false. Both $K,q$ are supplied at preprocessing and grow with the input. On this tripartite host the single comparison is in uniform TC⁰ by counting common neighbours.

Take row and column shores and a singleton $h$ in the third shore. Index $i$ has $t+1$ real rows $R_i$ with one marked and $t$ dummy rows $D_i$. Use $C_j,F_j$ for columns. Join $h$ to every unmarked vertex. Each 1 of the Boolean matrix gives the full rectangle $R_i\times C_j$. Each 0 gives $R_i\times F_j$ and $D_i\times C_j$. Insert the selected row spokes, then the selected column spokes. Each marked endpoint gains $t$ twins.

Set $K=(2t+1)n+1$. For each pair of original shores $S,T$ add $K$ common neighbours $P_{ST}$ in the remaining part. Protect each of the two rectangles between $P_{ST}$ and a shore by its own complete tripartite block of part size $K$ with all vacant positions private. This adds exactly $K$ common neighbours per original edge. The entire graph meets both floors. Above either floor first peel private vertices or their incident edges, which meet it exactly. Each new common neighbour now sees fewer than $2K$ original points and each of its links sees fewer than $K$ points of the opposite shore. After peeling these, the original shores are also too small. This works for any skeleton with all three shores smaller than $K$.

All maximal cliques are triangles and none is lost. Each selected row creates $q=K+tn$ triangles. Each selected column $j$ creates $q+\sum_i u_i M_{ij}$. The OR of the strict comparisons gives the Boolean answer. After $m$ insertions, subtract the initial count and $mq$ from the final total to obtain the integer product. Thus one final total-count query of time $O(N^{1-\epsilon})$ is also excluded with these update times. The host has $O(n^2)$ records. [Proof](docs/TWIN-STREAM.md#birth) · [Tier certificate and excess test](Lean/Incidence/TwinBirth.lean)

For a single update with an input threshold, strict majority reduces by AC⁰ projections. Use the all-ones matrix, set the row spokes according to the input bits, then insert the first column spoke and compare with $K+tn+\lfloor n/2\rfloor$. Each input adjacency bit is a constant or a copy of one input bit. The online reduction uses the smaller fixed-in-advance threshold $K+tn$.

[Audit scope](docs/TWIN-STREAM.md#audit) covers 22 new Lean declarations. The physical realizations, the two-peer collision argument and the complexity reductions are written proofs.

<a name="pins"></a>

## Can the rest of the old decomposition disclose the answer?

[Decision matrix](README.md#pins) · [中文证明](docs/PINS.md#result) · [Regression tests](scripts/check_pins.py)

Fix $B\ge3$ and the promised lower bound $t$ on post-insertion twins, excluding the edited point. Bitruss also allows $B=2$. A global query asks whether any old object enters the specified level. A designated query asks about one given old object. The target in D-Truss is $(B,B)$, counting distinct third vertices independently for cycles and transitive triangles. A full old decomposition gives every old level in the same model, including all pairs of nonnegative thresholds in the directed case. Correctness of the input table is a promise. We give uniform AC⁰ algorithms using only one level and log-space reductions producing all levels. The hardness statements concern a single step with no prior processing.

### How a global decision can precede full recovery

Use the [replacement theorem](#clones) with clean objects $C$ avoiding the edited point. Let $P\subseteq C$ be an exceptional set contained in some post-edit self-supporting family. Allow that family to contain changed objects. Require the replacement test only on $C\setminus P$. Suppose each object $a$ has a clean representative $r(a)$ with the same post-edit bit. The global answer is positive exactly when either a member of $P$ was absent from the old level or an old zero has a representative with an old one. Both conditions suffice by monotonicity. If all exceptions already survive, union the old solution with the clean part of the new solution. This union supports itself in the old graph by the replacement test, so every clean bit agrees. The representative test now detects every remaining gain. [Lean](Lean/Incidence/PinRead.lean)

### Bitruss needs fewer copies for computation than for freezing

Insert cell $xy$. With $B-1$ other copies of row $x$, first count butterflies through $xy$. Fewer than $B$ precludes any gain. Otherwise all cells of those butterflies survive after insertion. For another row outside the class, the pair of columns gives a $(B+1)\times2$ rectangle. For another row in the class, three columns give $2(B-1)$ witnesses per cell. With just two columns the initial count supplies the required rows. A gain now occurs exactly if a touched old cell was previously below quota. If all were already live, union with the old solution after dropping the new cell. No other cell loses a witness. [Lean on actual matrices](Lean/Incidence/TwinWing.lean)

With $B$ other copies, **even without old bits**, the global answer is positive exactly at post-degree two. With at least three columns, old cells in row $x$ can use another old column and $B$ complete copies. The copies support one another in three columns. Any other touched row already has $B$ partners on the two columns it uses. With two columns the single old cell at $x$ always gains. If exactly $B$ other rows cover the column pair, they are all twins and their cells all gain too. Their degree is two, so no butterfly can carry the change further. With more such rows only the old cell at $x$ gains. [Lean global formula](Lean/Incidence/TwinWingRaw.lean) · [Designated formula](docs/PINS.md#wing)

**Lower bounds.** Use the [feedback ladder](docs/BIPARTITE.md#ladder) for monotone circuit value. Gate true inputs and the output by a control gate requiring the output. Reserve one control diagonal $P$. Row $x$ and $t$ twins cover columns $y,c,w,d$, initially omitting $xy$. Add $B$ rows on $c,w,d$ and $B+1$ on $y,w$. Give a new row $v$ two cells $P=vy,Q=vc$. To protect $Q$, attach a private $2\times(B+1)$ rectangle. No new butterfly crosses an attachment since two alternative paths between its endpoints would have total length at least six.

* At $t=B-2$ protect $Q$. The port receives at most $t$ board witnesses before insertion and $t+1$ afterwards. Its last unit must come from the gate. The only possible activation is joint with a true output. This gives both lower bounds with old levels.
* At $t=B-1$ leave $Q$ unprotected. It cannot survive before insertion. Afterwards $P,Q$ support each other independently of the output. Global gain is certain but the designated output rung reads the circuit.
* At $t=B-1$ protect $Q$. Previously $P$ needed the gate square, so it survived exactly on true circuits. Now it always survives. All other new butterfly cells were already protected. Both the global query and the port read the complement, handled by dualizing the circuit. This is the raw-input reduction.

For the first two constructions every old cell meets $B-1$. The port, logic cells and any unprotected $Q$ fail at $B$. At larger thresholds private supports and rungs disappear, taking all gate squares with them. Only the constant board needs a higher-level calculation. Thus even the complete old decomposition is available in log space. The closures of the old column sets of rows through $y$ give exactly four maximal biclique births. [Detailed board](docs/PINS.md#ports)

### Intersection support has two distinct decision thresholds

Let $X$ be the class of at least $B+1$ points. An intersection triangle consists of three hyperedges with pairwise intersections but no triple intersection. All edges participating in such triangles that use at least two points of $X$ form a self-supporting family. Fix a recipient. For two class points, varying the other point by swaps gives at least $B$ distinct partner pairs. If the recipient uses neither point, hold one point fixed. With three points, first merge the partners' points, keeping the recipient's distinct. All original intersections occurred outside the class. The partners cannot become identical since equal remainders would share a triple intersection with the recipient. Again there are $B$ choices. Use the clean part of this family as $P$. Elsewhere, a clean recipient affected by a witness through $x$ avoids the whole class. Replacing $x$ by any other copy supplies $B$ clean alternatives. The global test therefore works already at $t=B$, while direct lookup works at $B+1$. [Proof](docs/PINS.md#intersection)

For hardness represent a bipartite base edge $uv$ by $\{u,v,p_{uv}\}$ and each spoke by $\{i,v,q_v\}$ with private tags. Only the two endpoint spokes at the same index and their base edge form a triangle. The [hub projection](#clones) gives hardness with a full old table at $t=B-1$, and without a table at every fixed $t$. For higher uniformities add private padding per role, shared across copies of that role.

To keep designated hardness at $t=B$, replace one permanent neighbor of the switch column by a leaf $v$ with spokes $D_i=\{i,a,v\}$. Add $A_i=\{i,a,b\}$ and $E_i=\{i,b,d\}$ using fresh $b,d$. Omit $A_x$. Extra triangles are exactly $A_i,D_j,E_j$ with $i\ne j$. Before insertion $E_j$ fails for $j\ne x$, killing all $A_i$ and then $E_x$. The leaf alone cannot support any $D_j$. After insertion all three roles support themselves. This restores the permanent input to the switch. The output spoke reads the circuit. All old objects have level $B-1$ except the permanent rectangles and their spokes at $B$. [Gate logic in Lean](Lean/Incidence/LostIndex.lean) · [Physical construction](docs/PINS.md#switch)

### Old tables for Core, Truss and directed support

In the [two Core gadgets](docs/CLONES.md#core) minimum old degree is at least $B-1$. Only permanent rectangles survive at $B$. At most one column has larger degree, precluding any higher core. In the $B$-hub cone every old edge has at least $B-1$ triangles, and no base edge has more than $B$. The [common-neighborhood projection](Lean/Incidence/CloneCone.lean) gives level $B$ exactly on the permanent part with its spokes. This produces every old level. [Proof](docs/PINS.md#tables)

In the earlier bidirected reduction, the $(0,B)$ entry can already read the answer. Omitting just one arc leaves a transitive orientation for every surviving arc of that triangle. Instead orient the cone cyclically by parts and add $B$ common sinks. Every skeleton vertex points to each sink. Treat all hubs as one group and each base vertex as a singleton group. Each group has $B+2$ private vertices, bidirected internally and to its group and the sinks. For quotas at most $B$ auxiliary arcs support themselves. Every skeleton arc receives exactly $B$ flow witnesses from the sinks and its cycles are exactly the skeleton triangles. For a larger flow quota all skeleton arcs die. For a larger cycle quota base arcs die first, then spokes. The remaining groups share only independent sinks and can be solved separately in constant size. Every old threshold pair can therefore be supplied. This single-arc construction has $B$ new maximal induced transitive tournaments and no losses. It allows private bidirected arcs and makes no tripartiteness promise. [Abstract Lean implications](Lean/Incidence/TwinSink.lean) · [Directed realization](docs/PINS.md#directed)

[Audit scope](docs/PINS.md#audit) distinguishes Lean statements from the written geometry, algorithms and reductions. Single-step hardness does not give an online lower bound after preprocessing.

<a name="clones"></a>

## A sharp change in what an old table can tell us

[中文证明](docs/CLONES.md#result) · [Table](README.md#clones) · [Physical checks](scripts/check_clones.py)

**Question.** Insert $xz$. Parameter $t$ promises at least $t$ other vertices with the same post-insertion open neighborhood as $x$. Such vertices are called false twins. For a directed insertion use both in- and out-neighborhoods. Fix $B\ge3$. The given table, when provided, contains the correct membership bits at this one threshold, with absent objects set to zero. A global question asks whether any old object enters the level. A designated question asks about one specified old object.

### How to remove copies without changing any round

Use the [keyed incidence graph](docs/KEYED.md#model). Let $G$ be the larger system, $H$ the smaller, with $F_H(S)\subseteq F_G(S)$ for every set $S$. On objects avoiding $x$, denoted by $C$, require presence to agree, and each smaller-system demand to be enforced with at least its quota in $G$. A map $f$ is admissible if $f(F_G(S))\subseteq F_G(f(S))$. An automorphism suffices. For each rule at a clean object, look for replacement rules in $H$ at the same object and demand. Each replacement dependency must avoid $x$ and be an admissible image of an original dependency. Different dependencies may use different maps.

**Sufficient condition.** For each rule either preserve its key or provide replacements with enough different keys to meet the entire quota. Every synchronous iterate from the full domain is closed under admissible maps, by induction. So is the greatest surviving set, since the image of any self-supporting set is self-supporting. On any such closed $S$ we have

$$
C\cap F_G(S)\subseteq F_H(C\cap S).
$$

Indeed, choose one witness for each counted key. If any one witness provides the whole quota, use those replacements. Otherwise retain each key separately. Combine the inclusion with monotonicity for equality on $C$ at each round. At the greatest fixed point the clean restriction is itself self-supporting in $H$. [Lean proof](Lean/Incidence/CloneSupport.lean)

With at most $b$ blocked replacements, $B+b$ other copies suffice if the unblocked choices give distinct keys. For the [seven encodings](docs/CLONES.md#models), require the same part, orientations, signs, time records or incident hyperedge remainders, as applicable. No record can contain two copies. $B$ suffices for vertex Core, triangle Truss, event Core and Truss, and uniform simplex support. For butterflies, $B+1$ is sharp for clean freezing. Deleting one corner of $K_{B+1,2}$ destroys every level-$B$ edge. For intersection triangles $B+1$ suffices. Avoid the possible copy on the receiving hyperedge and replace $x$ in both partners where present. The only new intersection can be outside the recipient, so no triple intersection arises. Distinct choices change the multiplicities in the partner pair.

**Sharpness for clean objects.** For $B\ge2$ all the bounds above are sharp in the worst case. With just $B-1$ other copies, remove one edge of a complete bipartite or tripartite graph with $B$ vertices per part. The other endpoint or an edge to the third part loses a required contribution. Use both directions and omit just the forward arc for the directed versions. For induced hyperedge degree expand one side into disjoint blocks. For simplex support use all transversal $p$-sets on $p+1$ parts. For intersection support give $B+1$ independent points $i$ the hyperedges $A_i=\{i,a,b\}$, $D_i=\{i,a,c\}$ and $E_i=\{i,b,d\}$. Only $A_i,D_j,E_j$ with $i\ne j$ work. Thus all edges have support $B$ but omitting $A_0$ leaves $D_j,E_j$ for $j\ne0$ below quota. Pad each letter with its own fixed extra points for larger uniformity. [All seven constructions](docs/CLONES.md#sharp)

**Consequences.** Truncate each class to the stated bound and read omitted objects via swaps. With a supplied partition into polylogarithmically many classes and polylogarithmically many timestamps, fixed ranks and quotas, the compressed system has polylogarithmic size. Synchronous peeling and expansion give NC. For an insertion affecting only records containing $x$, one post-edit class suffices. Read a clean old bit directly or swap $x$ with a twin before lookup. With a directly addressed ordered input, fixed ranks and fixed bounds, testing copies, selecting the first and reading the bits take uniform AC⁰. For mixed edits both snapshots need sufficient copies, possibly different ones. Compare each with their common restriction deleting $x$. For certified insertions, encode each live object through a point by its remaining tuple with role and time retained. The old tuple set at $x$ is contained in the representative's old tuple set. The [trie difference algorithm](docs/TAGGED.md#online) thus takes $O(1+\Delta\log n)$ per insertion, including all newly live objects in $\Delta$, with fixed word counts per record. [Proof and limits](docs/CLONES.md#read)

### Core has two boundaries with the old table

At $t\ge B-1$, if $x$ has post-degree at least $B$, the $B$ copies including $x$ and all their neighbors support one another. Otherwise $x$ cannot survive. If both endpoints were already live, union with the old core rules out any gain elsewhere. Thus the global answer tests post-degree and whether either endpoint was previously absent from the core. At $t\ge B$ the other copies alone support every neighbor before insertion whenever the post-degree test succeeds. Only $x$ can gain, exactly at old degree $B-1$. This test works even without an old table. [Lean](Lean/Incidence/CloneCore.lean)

For hardness use [monotone circuit value](https://doi.org/10.1145/1008354.1008356) and the [bipartite gate construction](docs/BIPARTITE.md#core) at $(B,B)$. Gate all true inputs and the output by a control gate requiring the output. In the full base $H$ the control switch column $z_0$ sees one ring row $u$ and $B-1$ permanent rows. Without it the control path breaks and all gates die. Contact and ring rows cannot survive on padding alone. Only the permanent rectangles $D$ survive, so their bits are computable in log space. Restoring the switch activates the output ring and $z_0$ exactly for true circuits. For false circuits the core remains $D$.

* With $B-2$ other copies, replace the switch and the $B-2$ padding columns at $u$ by $B-1$ columns each touching $u$, a fresh row $s$ and $B-2$ permanent rows. Give $s$ one permanent column. Withhold one incidence to $s$. Initially $s$ fails, killing all copies. After insertion $u$ needs all copies and its remaining ordinary column. The copies require $u,s$. This reproduces the original switch with old core $D$, so global and designated promotion are P-complete.
* With $B-1$ other copies replace one permanent neighbor of $z_0$ by a fresh row $v$. Use $B$ columns touching $v,s$ and $B-2$ permanent rows. Withhold one incidence to $s$, which has no other neighbors. The copies fail before and are self-supporting afterwards. The old core is $D$. Designated output promotion is P-complete even though a global gain is certain.
* For the raw input at $B-1$ other copies, use $B$ columns touching $v$ and $B$ permanent rows. Withhold one incidence to $v$. The columns always survive. Before insertion $v$ needs $z_0$ and may support it in return, exactly when the circuit is true. Afterwards $v$ always survives. Both questions read the negated circuit value. Dualizing gates and complementing inputs handles that polarity. This old table would disclose the answer. [Construction](docs/CLONES.md#raw)

### Truss retains the full computation

Join an independent set of hubs to all vertices of the bipartite $H$. Omit just $xz_0$ at one hub $x$. For hub $i$ let $J_i$ be its input neighborhood and $P_i$ the vertices with surviving spokes to $i$. A base edge survives exactly when its ends share $B$ surviving hubs. Each spoke needs $B$ base neighbors in its own slice linked by surviving base edges.

With exactly $B$ hubs all surviving edges must use all hubs and all surviving spokes need such edges. The common slice is the core on the intersection of the $J_i$, by projection and replication. Hence the old table consists of spokes to $D$ and base edges induced by $D$. With $B$ **full** hubs and additional partial hubs, all base core edges survive. Projection and replication now give $P_i=\mathrm{Core}_B(H[J_i])$ independently. The marked hub still detects the circuit but the full hubs already disclose it in the old table. Thus both questions are P-complete on raw input for any fixed promised lower bound $t$, as is static designated membership. With the correct old table the change from P-completeness to AC⁰ occurs at $t=B$. The undirected instances have exactly $B$ new maximal triangles and no losses. [Lean projections](Lean/Incidence/CloneCone.lean) · [Signed, simultaneous event, partite and uniform simplex transfers](docs/CLONES.md#cone)

**Directed version.** Use both arcs per edge and omit only $x\to z_0$. Require $B$ distinct third vertices separately for cycles and transitive triangles. Cycles follow one of the two rotations of the tripartition. The forward rotation from hubs to columns to rows obeys the undirected upper bound. For $B$ hubs before insertion, every flow witness of a reverse spoke at $v$ needs a forward leg, hence its third point is in $D$. Having $B$ such neighbors puts $v$ in $D$ unless it is $z_0$, which has only $B-1$ neighbors there. Reverse base arcs also require these spokes. Bidirecting the surviving undirected graph realizes both quotas. For more hubs use the forward output spoke in the marked slice. In false instances the full post-edit upper bound already holds before insertion. This gives the same decision boundaries for a single arc. [Lean on the two rotations](Lean/Incidence/CloneFlow.lean) · [Physical proof](docs/CLONES.md#flow)

### Full labels can freeze while births encode any maximal clique family

A fresh interchangeable point preserves maximality on sets avoiding the deleted point, because every extension using that point has a fresh alternative. Backups at both endpoints preclude losses. Given an arbitrary $n$-vertex graph $F$, $n\ge1$, join two independent parts $X,Z$ of size $s=n+1$ to one another and to $F$. Omit only $xz$ between them. For each edge of $F$ and each pair $(X,v),(Z,v)$ with $v$ in $F$, attach a complete five-partite graph with equal parts of size $s$. Put the indicated endpoints or part and vertex into the first two parts, filling all spare positions with private vertices. No private vertex touches both $X,Z$.

Each block gives degree $4s$ and support $3s$. Private vertices and edges touching them attain these exact local counts. Higher levels would have to fit on the $n+2s<3s$ original vertices. Edges between $X,Z$ have exactly $n$ common neighbors and receive that much support through the blocks. All old levels therefore freeze. The common neighborhood of $x,z$ induces exactly $F$. Adding the endpoints bijects its maximal cliques to all births. Counting births stays #P-complete under [polynomial-time Turing reductions](docs/ENUMERATION.md#count) even with all old labels supplied. [Lean certificates](Lean/Incidence/CloneFacet.lean) · [Bijection](Lean/Enumeration/DeltaFamily.lean) · [Construction and audit scope](docs/CLONES.md#audit)

Lean covers the abstract implications. The physical graph realizations, reductions and algorithmic costs are written proofs. The [full-table theorem](#pins) uses a different directed construction to supply every threshold.

<a name="tags"></a>

## One substitutable endpoint determines the entire new table

[中文证明](docs/TAGGED.md#result) · [Matrix](README.md#tags) · [Index](scripts/tag_index.py) · [Checks](scripts/check_tagged.py)

**Model.** A feasible $s$-set is a row. It supports all its $r$-subsets if they all survive. Demand $i$ counts distinct row keys $f_i(W)$ and has quota $k_i$. Use a fixed finite demand set with $B=\max_i k_i\ge1$. Inserting one $p$-record $E$ makes precisely those post-edit faces containing $E$ newly feasible. The key maps stay fixed. Let $L^-,L^+$ denote greatest surviving object families, with absent objects assigned zero. [Encoding and extraction](Lean/Incidence/RowKeys.lean)

**Substitution test.** For each demand $i$ there must be an inclusion-preserving involution $\pi_i$ of the subsets that maps post-edit rows to rows. In every channel $j$, equality of image keys must imply equality of original keys. Each row through $x\in E$ must map to a row avoiding $x$ and retaining every other point and its original $i$-key. Call such an endpoint substitutable. A swap with a point outside $E$ having identical labels and row incidences suffices when the two never occur together.

**Proof of recovery.** An involution preserving inclusion also preserves ranks. Applying it to all surviving rows preserves their stability, by key reflection and the bijection on subobjects. Thus it preserves the greatest stable family. For an object avoiding $x$, every support through $x$ in channel $i$ can use its image under $\pi_i$ instead. All resulting dependencies avoid $x$. These objects therefore already survived before insertion, even with cycles. Any promotion must contain **every** substitutable endpoint, so if all are substitutable there is no old promotion. This argument applies simultaneously to every positive quota vector. [Lean](Lean/Incidence/TagTwin.lean)

Now fix just one qualifying $\pi$ at a substitutable endpoint $x$. A surviving object through $x$ lies in a surviving row, so its image avoids $x$ and survived before. Conversely any old survivor remains live and can be mapped back. This also recovers newly feasible objects.

$$
L^+(X)=
\begin{cases}
 L^-(X)& x\notin X,\\
 L^-(\pi X)& x\in X.
\end{cases}
$$

Consequently the full new table and either promotion flag are in uniform AC⁰ with a correct old table and a certified partner. Under a promise of point transpositions, try all partners in parallel and check the three conditions on rows and pairs of rows at fixed ranks. This bound excludes validation of the old table. [Pointwise equivalence](Lean/Incidence/TagLookup.lean)

**A single partner is enough.** Even when different demands require different involutions, take $y$ with $\pi\{x\}=\{y\}$ for just one of them. A row through $x$ cannot contain $y$, since its image would contain $x$. By rank and containment its image replaces only $x$ by $y$. This holds on whole rows even if other sets are permuted. Witnessing each direction with one surviving row shows that for $x\in X$ the answer is precisely $y\notin X$ and $L^-((X\setminus\{x\})\cup\{y\})$. A part with four points carrying the bit patterns 00, 01, 10 and 11 illustrates this. Each channel reads one bit and the base row. Flipping the other bit preserves the current key and bijectively renames the other channel's keys. There is no common partner preserving both bits. [Proof](Lean/Incidence/TagPartner.lean) · [Example](docs/TAGGED.md#partner)

**Three counters.** Write $D(A)$ for the number of old survivors containing $A$. By the same bijection the new number through $x$ is $D(\pi\{x\})$. Of these, $D(\pi E)$ are newly feasible. The exact old promotion count is

$$
D(\pi\{x\})-D(\{x\})-D(\pi E).
$$

[Formal count](Lean/Incidence/TagCount.lean). Given a certified pair $x,y$ with $y\notin E$ at each step, store singleton and $p$-set counts. Use $D((E\setminus\{x\})\cup\{y\})$ for the last term by the single-partner bijection. The old $(r-1)$-tuples completing $x$ are a subset of those completing $y$. Traverse aligned binary tries for these two sets. Equal subtree counts certify equality. Every visited unequal node has a new surviving object below it. List all differences before writing, then update the constantly many tries and counters per new survivor. With fixed ranks, direct addressing and polynomial preprocessing and space, this takes $O(1+\Delta\log n)$ worst-case time and $O(1)$ per membership query. Here $\Delta$ includes newly feasible survivors. At $r=p$, a separate counters-only version writes at most the edit on steps with no old promotions and scans on positive steps. It costs $O(1)$ on every frozen step. These bounds assume valid certificates and exclude discovering them or listing maximal faces. The [implementation](scripts/tag_index.py) uses sparse dictionaries. [Cost model](docs/TAGGED.md#online)

**Exact product rule.** Add one independent part to base rows of size $m$. Each extended row uses one point $j$ from this part and has key $(f_i(W),\tau_i(j))$. Suppose the part has $t_i>0$ distinct tags in channel $i$. At object size $d+1$ the greatest stable family is the full product of the part with the greatest base row family satisfying two simultaneous tests. Each occurring $d$-set needs $k_i$ distinct base keys and each occurring $(d+1)$-set needs $\lceil k_i/t_i\rceil$. Fixing a point in the part proves the first constraint. Forgetting the part loses at most $t_i$ copies per key, proving the second. Replicating the family gives the reverse inclusion. [Lean product equivalence](Lean/Incidence/TagProduct.lean)

**Sharp budget.** Take $2\le p\le r<s$, $d=r-p,m=s-p,B\ge2$. From any passing keyed link, minimize the number of maximal faces over passing stars as in the [scalar proof](#lift). Let $C$ be its greatest stable family and $c_i(X)$ the number of distinct $i$-keys above an occurring $(d+1)$-set $X$. Put $b=\max_{X,i}\lceil k_i/c_i(X)\rceil$. If one tag sufficed, pinning a point varying between two active rows would retain all demands and drop a maximal face. Thus $2\le b\le B$. Give the first part $b$ distinct tags. If losing one marked choice caused no old promotion upon restoration, every surviving copy of $C$ at the other choices would already have survived. Projection then gives exactly $C$ with $b-1$ tags, impossible by the product rule. [Lean trigger](Lean/Incidence/TagCut.lean)

Each remaining part gets $B$ tags. Both membership tests on the marked copy agree with their respective base tests. The [realization](Lean/Incidence/TagHost.lean) uses at most $n+pB$ vertices, keeps the selected star's inclusion order and preserves and reflects every key equality there. Add one duplicate of the marked choice in each of the last $p-1$ parts. This preserves all distinct tag counts and supplies certified transpositions at those points. No extra maximal births or losses occur. As promotion occurs, the first mark cannot be substitutable. [Copies](Lean/Incidence/TagCopy.lean) · [Marked slice](Lean/Incidence/TagLift.lean) · [Sharpness](Lean/Incidence/TagSharp.lean)

Optimizing over legal key maps, a largest demand gives a scalar lower bound. Starting with distinct base keys attains it. Hence requiring exactly $p-1$ substitutable points costs no more births than the scalar optimum at $B$, for ordinary cliques, transitive tournaments and width-bounded uniform cliques. All $p$ force freezing. A particular prescribed key map can impose further restrictions. [Budget comparison](Lean/Incidence/TagBudget.lean)

**Hardness without an old table.** Fix $r=p,s=p+1,B\ge3$. Use [monotone circuit value](https://doi.org/10.1145/1008354.1008356) and the [bipartite core switch](docs/BIPARTITE.md#core) with both quotas $B$. Before the last edge arrives the switch column $z$ has degree $B-1$, so removing it entirely gives the same old answers on the other vertices. After insertion $z$ has degree $B$. The designated old ring vertex enters exactly on a true circuit and on false inputs no old vertex enters.

Take the final bipartite graph with vertices as objects and edges as rows. Join $p-1$ independent parts of $B+1$ points with $B$ tags each, duplicating the mark. Use distinct base labels and disjoint part alphabets. Record all $p$-cliques and delete just the record of $z$ and the marks. Each full row is one base edge and one choice from every part. Take the set of vertex labels as the key. By the marked-slice theorem the two tables on objects containing all marks agree exactly with the two base cores. Every other old object freezes. The $B$ neighbors of $z$ yield precisely $B$ maximal births. A potential loss can use an alternative part choice or, if missing only $z$, another neighbor of the remaining base vertex. The budget is minimal since $E$ itself must receive $B$ distinct keys for an old promotion. At $p=2$ this reduces bipartite Core to keyed Truss on a tripartite graph, also orientable by part order.

Fixed parameters give a linear-size logspace construction and polynomial peeling. Static designated membership and both one-step promotion flags are P-complete on these instances even with the swaps supplied, when no old table is provided. Uniform NC decomposition would imply P = NC. The circuit construction and complexity analysis are written proofs. Lean checks the structural implications. Recipient-specific roles, time eligibility and rules lacking full subface dependencies require separate arguments. [Proof and scope](docs/TAGGED.md#hard) · [Audit](docs/TAGGED.md#audit)

<a name="lift"></a>

## When does a static support certificate suffice for one real update?

[中文证明](docs/FACE-LIFT.md#result) · [Matrix](README.md#lift) · [Lean comparison](Lean/Incidence/FaceBudget.lean) · [Rebuild the two snapshots](scripts/check_face_lift.py)

**Theorem.** Fix $0\le d<m$, $k\ge2$, object rank $r=p+d$ and witness rank $s=p+m$. A link candidate $F$ is a finite hereditary family of rank at most $m$. Call its $m$-sets rows. It passes the static test if some nonempty row family gives every occurring $d$-set at least $k$ extensions in that family. At $d=0$ the empty set is the only demand. Charge for **all** maximal faces of $F$, even short faces and unused rows.

For every budget $a$, the following statements are equivalent within each model below.

1. Some admissible $F$ passes the test with at most $a$ maximal faces.
2. One insertion with at most $a$ maximal births promotes a previously feasible $r$-set at level $k$. The edited link has rank at most $m$. Losses are allowed.
3. Such an insertion exists with no maximal losses and the entire post-edit host has rank at most $s$.

For [uniform cliques](Lean/Incidence/FaceGlobal.lean), insert one $p$-record and require link width at most $w$, where $2\le w\le p$. The local families have the same width bound, meaning each forbidden set contains a forbidden set of size at most $w$. Ordinary cliques use $w=p=2$. For [transitive tournaments](Lean/Incidence/FaceOriented.lean), insert one arc in an oriented graph, take $p=2$ and use transitive subsets of an oriented graph on an allowed vertex domain as local families. Forbidden singletons are permitted in both tests. From an $n$-point test instance one can build the third witness on at most $n+pk$ points. The host may change.

**Extraction.** The third statement implies the second. For the reverse passage to the first, promotion implies that at least one surviving witness contains the edit $E$. Otherwise the post-edit surviving rows already support one another before insertion. Take all surviving rows through $E$. Any object in these rows containing $E$ gets all its support from this same family. Removing $E$ gives the test. Removing $E$ also bijects maximal births with maximal link faces. [Extraction](Lean/Incidence/FaceBranch.lean) · [Link](Lean/Incidence/FaceLink.lean)

**Choose a star.** Among $F_A=\{Y:A\cup Y\in F\}$ still passing the test, minimize the total number of maximal faces. They are precisely the maximal faces of $F$ containing $A$. In this star take the **greatest** stable row family $C$, the union of all stable families. Let $\delta$ be the minimum positive extension count of a $(d+1)$-set in $C$ and take a minimizer $X$. Then $1\le\delta<k$. Otherwise choose a point distinguishing two rows, which exist since $k\ge2$. Pin that point as well. Every occurring $d$-set containing it keeps all its support. Each other occurring $d$-set gets at least $k$ extensions with the point by the supposed bound. The discarded row was maximal, contradicting minimality. [Strict descent](Lean/Incidence/FaceThin.lean)

**Make an old object cross the threshold.** Add an independent part of size $b=\lceil k/\delta\rceil$ freely to the star, allowing at most one choice per face. Temporarily use one marked point in that part as the edit. Replicate each row of $C$ at every choice. Objects using the part inherit $k$ extensions, while objects avoiding it have at least $b\delta$. Before the edit, fix any one alternative choice. Surviving rows using it project to a stable family in the star since all support of a projected object with this choice restored must use that very choice. This holds even with cyclic dependencies. The projection therefore lies in $C$. The old object $X$ has at most $(b-1)\delta<k$ surviving extensions before insertion. Using an arbitrary test certificate in place of $C$ would leave this upper bound unjustified. [Projection and replication](Lean/Incidence/FaceInsert.lean)

Add $p-1$ independent parts of size $k$, appending a marked point from each to the edit and target. A post-edit object omitting the latest part gets all $k$ choices from one row. One using the part inherits the previous support. Any pre-edit survival of the enlarged target projects back at the marked choice, a contradiction. Only the final record of all $p$ marks is inserted. Its maximal births correspond to the star's maximal faces. An old maximal face contained in a birth must omit some mark. Using a different point of that part would already enlarge it before insertion. [No losses](Lean/Incidence/FaceAdjoin.lean)

**Implement the operations.** Pinning preserves the width bound and an independent part adds only forbidden pairs. Recording the feasible $p$-sets recovers every face decision from size $p$ up, since a small conflict can be padded to a missing record. Automatically accepted smaller faces do not affect either rank, births or the replacement argument. In oriented graphs retain the vertices and arcs compatible with the pin, direct all cross arcs forward into each new part, then isolate forbidden vertices. This preserves decisions from size two up. Deleting the arc between marks removes exactly the faces containing both marks. [Abstract closure and recording](Lean/Incidence/FaceGlobal.lean) · [Arc identity](Lean/Incidence/FaceOriented.lean)

**Consequences.** At fixed $d,m,k,w$, every arity $p\ge w$ has the same feasible budgets. Orient ordinary edges by one total order to preserve all cliques. Transitive tournaments have conflicts of size at most three. Thus the [comparison](Lean/Incidence/FaceBudget.lean) gives

$$
\beta_{\mathrm{3\text{-}uniform}}\le\beta_{\mathrm{transitive}}\le\beta_{\mathrm{graph}}.
$$

At $m=3$ both inequalities can be strict, only the right one strict, or both equalities, as the [three rows](#levels) show. The directed upper bound from [ordered products](Lean/Incidence/FaceSeries.lean) and the [pentagon products](Lean/Incidence/FacePentagons.lean) now give actual loss-free promotions. [One common arc and six uniform cells](Lean/Incidence/FaceJoint.lean)

**Computational scope.** Removing forbidden points leaves at most $am$ points in the static test, by covering the domain with maximal faces. This gives a finite search for a budget. The theorem concerns existence. Hardness for a specified input and the parallel and online consequences use separate [wiring arguments](docs/FACE-LIFT.md#scope). Counting projected keys may merge distinct choices, invalidating the $b\delta$ bound. Prescribed parts and temporal or signed constraints require their own closure and recording proofs. Ordinary Core has $r<p$ and lies outside this theorem.

<a name="width"></a>

## Which part of an edit determines the threshold?

Fix one missing record $E$ of size $p$ in a simple $p$-uniform hypergraph. Use $r=p+d,\ s=r+q,\ d\ge0,\ q\ge1,\ k\ge2$. For the post-edit face family $P$, the **link** consists of the outside sets $U$ such that $E\cup U$ is feasible. Bound the size of a link face by $d+q$. Its **width** is the largest size of a minimal nonface, with width zero when none exist. A singleton can be forbidden.

**Arity transfer.** For $2\le w\le p$, the minimum birth count for an old promotion under link width at most $w$ is exactly the unrestricted rank-$w$ minimum with object and witness sizes $w+d,w+d+q$ and the same $k$. The minimum is unchanged if we require zero losses and cap the whole host at $s$. The result holds even when no closed form for this minimum is known. [Statement](docs/FACE-WIDTH.md#transfer)

For example, fix $(p,r,s,k)=(4,5,7,3)$. Varying only the link width bound over 2, 3 and 4 gives minima **7, 5 and 4**. Use the triangles of the complement of a seven-cycle, consecutive triples of a five-cycle, and all triples of a four-set. At $k=3,q\ge2,d\ge2$, the ratio of the thresholds at widths two and three is $(4/3)^{\lfloor d/2\rfloor+1}$ even at the same physical arity. [Formulas](docs/FACE-WIDTH.md#formula) · [Physical checks](scripts/check_face_width.py)

**Proof.** Removing $E$ bijects maximal births with maximal link faces, including short ones. An active family in the local test becomes a nonempty family of size-$(d+q)$ link faces where each occurring $d$-set has at least $k$ extensions. Adding the anchor back reverses this step. The local test is necessary for promotion by [extraction](Lean/Incidence/FaceBranch.lean). [Lean equivalences](Lean/Incidence/FaceLink.lean)

An absent physical record inside $E\cup U$ leaves a forbidden subset of $U$ of size at most $p$. Conversely, given a link $F$ of width at most $w$, choose an anchor $A$ of size $a\ge w$ disjoint from the points used in $F$. Include exactly the $a$-records $T$ with $T\setminus A\in F$. A set $X$ of size at least $a$ is feasible exactly when $X\setminus A\in F$. Any forbidden subset of size at most $w$ can be padded to a missing record inside $X$. All full witnesses thus contain $A$. This gives both directions by taking $a=w$ and $a=p$. If physical records must have size at least two, the least arity that can represent the whole link is the maximum of two and its actual width. Downward recoding can reuse any $w$ old anchor points. Upward recoding can reserve fresh points. [Lean record construction and minimum arity](Lean/Incidence/FaceRecode.lean)

To wire an optimum, pin any varying outside vertex. This preserves the width bound since one can remove that vertex from a forbidden set after pinning. If the pinned rows still passed the local test, recoding the smaller family at the same arity would contradict optimality. Exchanging an anchor for the varying vertex gives an old object with positive local support below $k$. The [isolation construction](docs/RANK-ISOLATION.md#host) attaches along old faces missing an anchor point. Each private attachment point is incompatible with at least one anchor point and thus adds only a forbidden singleton to the link. The [replacement construction](docs/FACE-COPIES.md#physical) has the same property. Only one physical record is inserted per switch. This transfers the static and one-step P-completeness results, the uniform NC implication and the conditional online lower bounds at equality. The width promise applies to each edited link. [Details and costs](docs/FACE-WIDTH.md#cost)

For fixed parameters, the width test is in uniform AC⁰. Check each outside set of size at most $p$ for a forbidden subset of size at most $w$ whenever it fails. The same test accepts a complete birth list as input by checking containment in a listed facet. [Lean width criterion and local lower bounds](Lean/Incidence/FaceWidth.lean) · [Numerical budget to interface and higher-rank exclusion](Lean/Incidence/FaceWidthPort.lean). These formal results take a finite ground set and the stated hypotheses. For matching local constructions see [the width thresholds](#jump). The [budget equivalence](#lift) now formalizes the general comparison of optima. Circuit wiring and complexity reductions have written proofs.

<a name="levels"></a>

## One arc attains three promotion thresholds

[中文推导](docs/FACE-LEVELS.md#result) · [Matrix](README.md#levels) · [Lean statements](Lean/Incidence/FaceThreeLevels.lean) · [Checks](scripts/check_face_series.py)

Insert a missing record of size $p$ and cap faces at $s=p+3$. Put $d=r-p$, $q=s-r$. At level $k$ each retained $r$-face needs $k$ distinct $s$-faces whose every $r$-subset is retained. Use the greatest such set. The table gives the fewest new maximal faces, including short ones, permitting an old object to enter that set. Each cell is attainable with zero losses.

| External subset requiring support | $(d,q,k)$ | 3-uniform hypercliques | Transitive tournaments | Ordinary cliques |
|---|---|---:|---:|---:|
| Each occurring pair | $(2,1,3)$ | 18 | 21 | 27 |
| Each occurring point | $(1,2,9)$ | 21 | 21 | 27 |
| Empty set | $(0,3,21)$ | 21 | 21 | 21 |

The first and last columns also hold for unrestricted uniform hosts under [link width caps](#width) three and two respectively, provided the cap is at most $p$. The last applies to balanced cliques allowing one faction and simultaneous cliques with a previously absent edited pair by [filtering](docs/FACE-ANCHOR.md#cut). The directed edit adds one arc to a previously empty pair in an oriented graph. We compare external sizes, with physical witness size six in the first column and five in the other two.

**Common reduction.** [Extraction](docs/FACE-BRANCH.md#local) yields a nonempty family $C$ of maximal triples in the link of the inserted record. Every occurring $d$-set lies in at least $k$ rows. Write $M=|C|$ and $n$ for the number of used points. The count of all births is at least $M$.

### The width-three minimum

Each four-set contains at most three rows. Otherwise width at most three would make the four-set feasible, violating the size cap. Counting extensions of triples by a point gives $M(n-3)\le3\binom n4$.

For pair support three, let $H_x$ consist of pairs left after removing $x$ from rows through it. On its used vertices the minimum degree is at least three. If every $H_x$ has at least five vertices, every point lies in at least eight rows, so $3M\ge8n$. For $n=5,6$ the four-set bound gives $M\le7,15$ respectively, a contradiction. For $n\ge7$ this requires at least 19 rows.

Otherwise some $H_x$ is complete on four vertices $U$. No triple of $U$ is feasible since adjoining $x$ would give a four-set with every triple feasible. Each of the six pairs in $U$ needs three rows, and no row covers two such pairs. Hence $M\ge18$. At equality every row consists of a pair from $U$ and one outside point. Each outside point gives a graph on $U$ of minimum degree three on its nonisolated vertices. It therefore uses all six pairs. There are exactly three outside points. Conversely choose two of four points and one of three independently. [Lean lower bound and construction](Lean/Incidence/FaceEighteenWidth.lean)

For single-point support nine, we have $n\ge6$ and $3M\ge9n$. The four-set bound excludes six points, giving $M\ge21$. The tournament below realizes this using its transitive triples as the allowed triples. For empty-set support 21, the lower bound is immediate.

### Why orientation costs three more births

Filter the endpoints to get the external oriented graph. For general pair support $k\ge2$, call two points active neighbors if some row contains both. Let $P(x,y)$ be the possible third points in rows through $x,y$.

**Middle vertex lemma.** In a row ordered $x\to y\to z$, the sets $P(x,y)$ and $P(y,z)$ are disjoint. A common point $t$ with $t\to y$ also precedes $z$ and can be inserted before $y$ in one of two positions. If $y\to t$, then $x\to t$ and it fits after $y$. Both violate maximality. Thus $y$ has at least $2k$ active neighbors, and $n\ge2k+1$. At equality every middle vertex is an active neighbor of every other point and each of the two consecutive pairs has exactly $k$ completions. Every active pair is consecutive in some row. Otherwise all its completions are in the middle, so two completions cannot have an arc between them, contradicting universality. [Lean proof](Lean/Incidence/FaceMiddle.lean)

In $H_x$, at least $\lceil k/2\rceil$ neighbors of any one vertex lie on the same side of it in arc direction. They form an independent set in $H_x$. An edge between them would yield a transitive triangle after filtering at $x$ and a transitive four-set on restoring $x$. Any one of them needs $k$ neighbors outside that set. Thus $H_x$ uses at least $k+\lceil k/2\rceil$ vertices.

For $k=3$ each $H_x$ has at least eight edges. If $n\ge8$ then $3M\ge64$. If $n=7$, the middle vertex lemma makes every $H_x$ cubic. It has at least five and at most six vertices, hence exactly six by parity. Each point lies in nine rows and $M=21$. [Lean from promotion](Lean/Incidence/FaceTwentyOne.lean)

**Attainment and rigidity.** Take the [seven-point tournament used for directed Truss](Lean/Directed/Cohesive.lean), with $x\to y$ for differences $y-x$ in $\{1,2,4\}$ modulo seven. Each out-neighborhood is a cycle. Each arc has three transitive completions. Thus the 21 transitive triples are exactly the maximal faces and each vertex occurs nine times. [Kernel-checked certificate](Lean/Incidence/FacePaley.lean)

At equality for pair support three, every pair among the seven points has an arc. No vertex can have four out-neighbors or four in-neighbors since any four vertices of a tournament contain a transitive triple. Fix a vertex. Its out- and in-neighbors form two cyclic triangles. Index the former cyclically as $x_0,x_1,x_2$. Each $x_i$ loses to exactly one in-neighbor $y_i$ and these pairs form a matching by regularity. The out-neighbors $x_{i+1},y_{i+1},y_{i+2}$ of $x_i$ must form a cycle, forcing $y_{i+2}\to y_{i+1}$ modulo three. This determines all arcs on used points up to isomorphism.

### From the link to one physical insertion

For ordinary cliques the first two rows follow from the exact minimum $c^{d+q}$ at $k=c^q$, $c=3$. The new [Lean proof](Lean/Incidence/FaceBand.lean) includes the lower bound $kc^d$ throughout $(c-1)c^{q-1}<k\le c^q$. In the [largest-frequency argument](docs/FACE-GROWTH.md#closed), choosing a point meeting the most rows gives a multiplier $a$ equal to its closed conflict neighborhood size and removes at least $a$ points. For $q$ successive choices the product bounds the number of rows. The discrete tangent inequality in [FaceMean](Lean/Incidence/FaceMean.lean) bounds this product by $(c-1)c^{q-1}$ if the sum is below $cq$. Thus fixing $d$ positions requires at least $cq$ remaining points. Iterating the [large neighborhood lemma](Lean/Incidence/FaceConflict.lean) first gives at least $c(d+q)$ points overall. Summing the inductive row bound over all single-point restrictions and dividing by $d+q$ proves the claim. For the last row take three complete multipartite classes of sizes 7, 3 and 1.

Add $p$ independent parts and take one designated vertex per part as $E$. Allow their free combination with the external faces. For uniform inputs use records avoiding the forbidden subsets. For oriented inputs order these parts after the external graph with all cross arcs forward. Remove $E$ and restore it. Any old face inside a new one can be extended using an alternative to a missing designated vertex. No maximal face is lost. Births are exactly the external facets joined to $E$.

Use parts of size three in the seven-point construction. The post-edit oriented graph has 13 vertices and $21+7\cdot6+9=72$ arcs. Releasing $q=1,2,3$ positions in a full face gives at least 3, 9 and 21 completions respectively by multiplication, so all full faces survive. Delete one designated point and $q-1$ external points from a full face to get an old object. Its full extension counts change from 2 to 3, 6 to 9 and 18 to 27 respectively. **One and the same arc insertion attains the three minima.** Use a third part of size three for the uniform realization. The [adjacent constructions](#swaps) use parts of size three as well. In the last ordinary cell use two added parts of size seven and retain one designated point and one point from the external part of size seven. Its count rises from 18 to 21.

The [static, one-step, parallel and conditional online results](docs/FACE-LEVELS.md#host) follow separately for each fixed cell by the [uniform](docs/FACE-WIDTH.md#cost) and [directed](docs/FACE-ANCHOR.md#host) reductions. Below the minimum, promotion is impossible. At equality with zero losses, static membership and one-step designated or global promotion are P-complete even allowing the old table and birth list for the step. Uniform NC decomposition implies P = NC. Under [OMv](docs/ONLINE.md#time), per-update reporting excludes amortized $O(N^{1/2-\varepsilon})$ for fixed $\varepsilon>0$, counting vertices and physical records, even timing only histories where old target labels stay frozen.

### Improved directed rates and larger gaps

For $q=1$, set $a=\lfloor k/2\rfloor$, $b=\lceil k/2\rceil$ and $I(k)=k^k[2(k+a)]^a[2(k+b)]^b$. Then $\beta_{m-1}\ge (I(k)^{1/(2k)}/2)^m$. In the [exchange proof](#swaps), the product on a ridge with $h$ choices split into parity classes $i,j$ is at least $h^h[2(h+i)]^i[2(h+j)]^j$. For $h=k$ strict convexity of $x\log(k+x)$ gives its minimum at the two closest integers. When $h>k$, the old geometric mean bound $3h^2$ already dominates $I(k)^{1/k}$ because $2k(k+b)\le3(k+1)^2$. Repeating the product argument yields $I(k)^m\le(2^m M)^{2k}$. This strictly improves the lower rate for every odd $k$ and preserves the even case. [Integer inequality](Lean/Incidence/FaceInteger.lean) · [Ridge grouping](Lean/Incidence/FaceRidge.lean) · [Promotion](Lean/Incidence/FaceDirectedRate.lean)

For general $m=d+q$, put $S(m)=21^{\lfloor m/3\rfloor}3^{m\bmod 3}$. When $k\le S(q)$, the directed minimum is at most $S(m)$. Order seven-point blocks with all cross arcs forward and fill leftover positions by independent parts of size three. Releasing 0, 1, 2 or 3 positions in one block gives 1, 3, 9 or 21 choices. Since $21\le3^3$, $S(i+j)\le S(i)S(j)$, so every occurring $d$-set has at least $S(q)$ completions. [Formal composition](Lean/Incidence/FaceSeries.lean) · [Transfer](docs/FACE-ANCHOR.md#host)

For $q=1,k=3$ this places the [limiting rate](#swaps) between $\sqrt[6]{21600}/2$ and $\sqrt[3]{21}$, improving both ends of the previous interval. At $m=6$ the upper bound drops from 512 to 441. For every gap, $2^q<k\le S(q)$ gives exponential separation from ordinary cliques, whose [eventual growth rate](#growth) is three.

**Scope.** Lean covers the [nine optima and the shared 13-vertex update](Lean/Incidence/FaceJoint.lean) and the [general directed upper bound from a physical insertion](Lean/Incidence/FaceOriented.lean). Rigidity, limits and complexity reductions have written proofs. [Independent checks](scripts/check_face_series.py) enumerate 2,640 labelled regular tournaments of order seven, verify the 240 surviving labellings form one orbit, and reconstruct all nine edits plus the two-block case. Exact directed rates for odd support remain open.

<a name="swaps"></a>

## Adjacent ranks separate three input models exponentially

[中文证明](docs/FACE-SWAPS.md#result) · [Matrix](README.md#swaps) · [Reproduction](scripts/check_face_swaps.py)

Insert a missing record $E$ of size $p$. Set $r=p+d$, $s=r+1$, $m=d+1$ and cap faces at size $s$. Each surviving $r$-face requires at least $k\ge2$ distinct $s$-faces whose every $r$-subset survives. Take the greatest such set. Write $\beta_d$ for the minimum number of new maximal faces, including short ones, that permits an old object to enter this set. A full new witness uses $m$ points outside $E$.

**A. Uniform hypercliques.** For simple $p$-uniform hypergraphs without part restrictions, bound the [link width](#width) by $2\le w\le p$. Put $a=k-1$, $b=w-1$, $H_a(i)=\binom{a+i}{i}$ and $m=bt+u$ with $0\le u<b$. Then

$$H_a(b)^{m/b}\le\beta_d\le H_a(b)^t H_a(u).$$

The growth rate $\lim_{m\to\infty}\beta_{m-1}^{1/m}$ is $H_a(b)^{1/b}$ since the ratio of the bounds is bounded independently of $m$. The lower bound is attained exactly when $b\mid m$. Equality forces independent groups of size $a+b$, each contributing $b$ points per row, on the used points. For $b\ge m$ the [binomial theorem](#packing) also gives the exact price $H_a(m)$.

**B. Transitive tournaments.** Insert one arc on a previously empty pair in an oriented graph without antiparallel arcs. Count transitive vertex sets. With $c=\lceil k/2\rceil$,

$$(k\sqrt3/2)^m\le\beta_d\le [c(2k-c)]^{\lfloor m/2\rfloor}k^{m\bmod 2}.$$

The growth rate exists for every $k$. For even $k$ it equals $k\sqrt3/2$, with exact minimum $(3k^2/4)^{m/2}$ for even $m$.

**Comparison.** For $k>2$ the width-three uniform rate $\sqrt{k(k+1)/2}$ is strictly below $k\sqrt3/2$. The directed rate is at most $\sqrt{c(2k-c)}<k$. Width two gives $k^m$ exactly for ordinary cliques and, by [filtering](docs/FACE-ANCHOR.md#cut), for balanced cliques allowing one faction and simultaneous cliques with a previously absent edited pair. Thus even two models admitting the same maximum conflict size of three can have exponentially different thresholds. At $k=4$, $m=2t$, the three minima are $10^t,12^t,16^t$. We fix $d,q,k$ across models. The first uses $p=3$ and the other two use $p=2$.

### Counting exchanges on the incidence graph

By [extraction](docs/FACE-BRANCH.md#local), some nonempty family $C$ of maximal link faces of size $m$ has at least $k$ rows through each occurring ridge (a set of size $m-1$). Write $M=|C|$. Each row accounts for one birth. For each row $W$ and $x\in W$, choose once and for all $a$ other rows $T$ containing $W-x$. Each such exchange has $W=T-y+x$ for a unique $y\in T$.

Restrict to rows containing $X$ and let $M_X$ count them. For a retained target $T$ missing $x$, let $r_X(T,x)$ count incoming exchanges dropping $x$ from a retained source. The possible $y$ are distinct points of $T\setminus X$. Since $T+x$ is forbidden, some conflict uses $x$ and at most $b$ points of $T$. Every such $y$ must belong to that conflict. For $x\notin X$ each row containing $X+x$ keeps all its choices, so

$$r_X(T,x)\le b,\qquad \sum_{T\supseteq X,\ x\notin T} r_X(T,x)=aM_{X+x}.$$

**Product lemma.** In every nonempty restriction,

$$V_X=\prod_{T\supseteq X,\ x\notin T} H_a(r_X(T,x))\le M_X^{aM_X}.$$

Induct on $n=m-|X|$. At zero there is one row and every factor is one. Fix $x\notin X$ with $N=M_{X+x}>0$. For each positive $r=r_X(T,x)$ take $r$ copies of $(a+r)/r$. The $aN$ entries sum to at most $aN+a(M_X-N)=aM_X$. By arithmetic and geometric means,

$$\prod_{T:\ r>0}((a+r)/r)^r\le(M_X/N)^{aN}.$$

Each pair $(T,x)$ recurs in the $n$ children obtained by fixing one $y\in T\setminus X$. Exactly $r$ children lose one source each. The others keep all sources. Since $H_a(r)/H_a(r-1)=(a+r)/r$, this gives

$$V_X^n=\left(\prod_{y\notin X:\ M_{X+y}>0}V_{X+y}\right)
\prod_{T,x:\ r_X(T,x)>0}\left(\frac{a+r_X(T,x)}{r_X(T,x)}\right)^{r_X(T,x)}.$$

Apply induction and the mean bound. All $N^{aN}$ cancel, and $\sum_{x\notin X}M_{X+x}=nM_X$ proves the lemma. Now $H_a(r)^{1/r}$ decreases strictly for positive $r$ as the geometric mean of the first $r$ terms of $1+a/i$. At the root the incoming counts sum to $amM$. Therefore $H_a(b)^{amM/b}\le V_\varnothing\le M^{aM}$, proving A's lower bound for any hereditary link of bounded width.

[Integer mean](Lean/Incidence/FaceMean.lean) · [Weights](Lean/Incidence/FaceWeight.lean) · [Child identity](Lean/Incidence/FaceReturns.lean) · [Induction](Lean/Incidence/FaceVolume.lean) · [Promotion bound](Lean/Incidence/FaceSwaps.lean)

### Equality determines the link on used points

Suppose $M^b=H_a(b)^m$. Discard unused points. Every inequality in the induction must be tight.

1. All positive root counts equal $b$. Tightness of the sum in the mean bound forces every row $T$ missing a used $x$ to have $b$ sources. Their positions $S_T(x)$ together with $x$ form a conflict by the width cap. Every feasible replacement of a point of $T$ by $x$ must therefore use one of those positions, so the resulting row is active and its reverse exchange was selected. Applying this in both directions shows that each row has exactly $a$ active exchanges per point.
2. For any distinct $x,y$, membership of $y$ in $S_T(x)$ is constant over rows containing $y$ and missing $x$. Indeed, after fixing $y$ the counts are $b-1$ or $b$. If a row contains both points, tightness in the child mean requires all these counts to be positive and equal. Otherwise their sum is zero.
3. Join two points when some pair of rows exchanges them. By step 2 the neighbors of $x$ in any row $T$ missing it are precisely $S_T(x)$. They form a clique with $x$, since replacing two different positions separately yields two rows differing by an exchange.
4. In a row $W$ containing $x$, exactly $a$ neighbors of $x$ lie outside $W$ by steps 1 and 3. For any such neighbor $z$, take $T=W-x+z$. Its $b$ neighbors of $x$ are $z$ and the $b-1$ neighbors inside $W$. Thus all inside neighbors are adjacent to each other and to every outside neighbor. Two outside neighbors are adjacent by comparing the two replacement rows.
5. Each component is consequently a clique of size $a+b$, meeting each row in $b$ points. All independent choices occur by repeated exchanges. Every $b+1$ points in a component form a conflict by step 1, and every legal subset extends to a row. This determines the entire restricted link and forces $b\mid m$.

If the birth count meets the real lower bound, so does $M$. Conversely use $t$ groups of capacity $b$ and, if $u>0$, one of capacity $u$. A group of capacity $i$ allows at most $i$ of its $a+i$ points. All maximal faces fill every group, and releasing any one position leaves $a+1$ choices. This proves the upper bound and attains equality at multiples.

**Any rank gap.** Put $J_{a,b}(n)=H_a(b)^{\lfloor n/b\rfloor}H_a(n\bmod b)$. For $q=s-r\ge1$ and any integer $a\ge1$ such that $J_{a,b}(q)\ge k$, the same construction gives $\beta_d\le J_{a,b}(d+q)$. After fixing any occurring $d$ points, residual capacities $i_j$ sum to $q$ and give $\prod_j H_a(i_j)$ completions. Moving a unit from a smaller positive capacity to a larger one below $b$ cannot increase this product, by the decreasing successive ratios. Its minimum is thus at least $J_{a,b}(q)$. This extends the [case with one spare point](#period). [Local counts](Lean/Incidence/FaceComplete.lean) · [Construction and exact multiples](Lean/Incidence/FaceLayers.lean)

### The additional restriction imposed by orientation

[Filter the endpoints](docs/FACE-ANCHOR.md#cut) to obtain an external oriented graph. Minimal conflicts are missing pairs and cyclic triples. Retain **all** active exchanges, so any target still has at most two sources dropping the same point.

**Adjacent insertion positions.** Let $W=A+x$ exchange to $T=A+y$. If $T$ has a second source dropping $x$, that source is $A-z+x+y$ for some $z\in A$. Now $A+x+y$ is a tournament, since that source supplies the arc between $x,y$. Maximality prevents transitivity. A cyclic triple must contain $x,y,z$, since deleting any one of the three gives a transitive row. If $x\to y$ then $y\to z\to x$. In the order of $A$, the predecessors of $x$ are those of $y$ plus exactly $z$. Indeed any other predecessor of $x$ precedes $y$ by transitivity on $A-z+x+y$. Conversely a predecessor of $y$ precedes $z$ and hence $x$. The reverse arc interchanges the roles. Thus the two insertion positions have opposite parity. [Slots](Lean/Incidence/FaceSlot.lean) · [Order proof](Lean/Incidence/FaceOrder.lean)

**Upper bound on a product of scores.** Fix $X$, a retained row $W$ and $x\in W\setminus X$. Write $A=W-x$ and let $h\ge k$ be the number of rows through $A$. Count each of those targets, including $W$, with weight two, reduced to one for each of the $e$ targets having two retained sources dropping $x$. Write $U=2h-e$ and $F=2hU$. For fixed $x$, summing $U$ over the $N=M_{X+x}$ sources charges each retained target at most twice, so $\sum_W U\le 2M_X$.

For each $y\in A\setminus X$, fixing $y$ leaves $h$ unchanged and increases $U$ by some $\delta_y\ge0$. Every double target loses its other source for at least one such $y$, so $\sum_y\delta_y\ge e$. With $n=m-|X|$, keep just the constant and linear terms in the expansion to obtain

$$U\prod_y(U+\delta_y)\ge U^{n-1}(U+\sum_y\delta_y)\ge U^{n-1}2h.$$

Consequently $F^n\le U^2\prod_y F_{X+y}$. Multiply over retained rows and their unfixed points, writing $P_X$ for their product of $F$ values. Each child factor occurs once. Induct from the empty product at $n=0$. For each $x$ with $N>0$, multiply the child bound $(2^{n-1}N)^{2N}$ by the squared mean bound $\prod_W U^2\le (2M_X/N)^{2N}$. This leaves $(2^n M_X)^{2N}$. Summing the exponents and taking the $n$th root proves $P_X\le(2^n M_X)^{2M_X}$.

[Incoming counts](Lean/Incidence/FaceDouble.lean) · [Removing duplicates](Lean/Incidence/FaceReveal.lean) · [Product inequality](Lean/Incidence/FaceRoute.lean) · [Induction](Lean/Incidence/FaceCharge.lean)

**Lower bound at the root.** Group the factors by ridge $A$. Split its $h$ choices by insertion parity into classes of sizes $i,j$. Only the opposite class can give double targets. Thus $U$ is at least $h+i$ and $h+j$ respectively. Since

$$\frac{i}{h+i}+\frac{j}{h+j}\le\frac23$$

by $(i-j)^2\ge0$, the harmonic mean of these $h$ scores is at least $3h/2$. Their geometric mean is at least as large. The geometric mean of $F$ on each ridge is therefore at least $3h^2\ge3k^2$. We get $(3k^2)^{mM}\le P_\varnothing\le(2^m M)^{2M}$, proving B's lower bound. [Regrouping](Lean/Incidence/FaceRidge.lean) · [From an arc insertion](Lean/Incidence/FaceDirectedRate.lean)

**Construction and limit.** Take $\lfloor m/2\rfloor$ [cyclic tripartite blocks](docs/FACE-PACKING.md#models) with parts of sizes $c,c,k-c$. Each maximal transitive set within one block takes two points from different parts, giving $c(2k-c)$ choices. If $m$ is odd add an independent block of $k$ points. Direct all arcs between blocks forward. Each ridge has at least $k$ completions. [One block in Lean](Lean/Incidence/FaceCyclic.lean)

Write $D_m=\beta_{m-1}$. Joining two optimal external graphs in this order multiplies their maximal face counts, including short ones. Their active rows combine by Cartesian product, with each ridge supported on the side where a point was removed. By the [equivalence with external optima](docs/FACE-ANCHOR.md#host), $D_{m+n}\le D_mD_n$. Set $D_0=1$ for convenience. Fix $h\ge1$, write $m=th+u$ with $0\le u<h$, and take $m$th roots of $D_m\le D_h^tD_u$. The upper limit is at most every $D_h^{1/h}$ and the lower limit at least their infimum.

### Physical promotions, computational costs and proof scope

For the adjacent-rank product constructions add $p$ independent parts of $k$ points, taking at most one per part, free to combine with the external link. For uniform inputs keep the $p$-records avoiding all forbidden subsets. Padding a conflict to a record detects it on every set of size at least $p$. In the directed case order the two added parts before the external graph. Choose one point per added part to form $E$, remove the record, then restore it. All ridges of full faces have at least $k$ completions afterwards. Delete one designated point from a full face through $E$. The resulting old object originally had exactly $k-1$ full completions and is now promoted. Any old face inside a new face lacks a designated point and can extend with an alternative from that part, even for short faces. Thus no maximal face is lost. The new maximal faces are precisely $E$ joined to maximal link faces.

For each fixed parameter choice, the old promotion bit is constantly false below the threshold. At equality with zero losses, separate [uniform](docs/FACE-WIDTH.md#cost) and [directed](docs/FACE-ANCHOR.md#host) reductions give [P-completeness](docs/FACE-BRANCH.md#cost) for static membership and for designated or global one-step old promotion. The latter two allow the old table and complete birth list. Uniform NC decomposition would imply P = NC. Under [OMv](docs/ONLINE.md#time), online reporting excludes amortized update time $O(N^{1/2-\varepsilon})$ for fixed $\varepsilon>0$ and input size $N$ counting vertices and records, even when timing only histories with frozen old target labels. The exponential rates above measure the required output change as ranks grow.

Lean proves both lower bounds from promotion, the local uniform construction for all gaps and local exactness at multiples. The [general realization theorem](#lift) turns the uniform certificates into promotions. The equality classification, limits, the specific directed block constructions here and complexity reductions have written proofs. [Independent checks](scripts/check_face_swaps.py) cover 447 family, width and support combinations on five points, recovering all 64 equality partitions, all 59,049 oriented graphs on five points and the three physical edits at $m=k=4$. General finite minima with a partial group, directed rates for odd support and matching lower bounds above the basic capacity at $q\ge2$ remain open here.

<a name="period"></a>

## How fast does the first promotion threshold grow with conflict width?

Fix the [insertion model](#width), with $r=p+d,\ s=r+q$, maximum face size $s$, and support $k\ge2$. Write $\beta_d$ for the least number of maximal births permitting an old object to enter level $k$. Count short maximal faces too. Define

$$R_w(n)=w^{\lfloor n/(w-1)\rfloor}(1+n\bmod(w-1)).$$

**Growth theorem.** For unrestricted $p$-uniform hypercliques with link width at most $w$, where $2\le w\le p$, suppose $k\le R_w(q)$. Take the least $j$ with $k\le R_w(j)$. Then

$$R_w(d+1)\le\beta_d\le R_w(d+j),\qquad \lim_{d\to\infty}\beta_d^{1/d}=w^{1/(w-1)}.$$

The rate decreases strictly with $w$ on the common support range, even at fixed physical arity. Indeed $\log w>1-1/w$ for $w>1$. The same bounds hold for ordinary cliques, balanced cliques allowing one faction and simultaneous cliques with a previously unseen edited pair at width two. Use width three for transitive tournaments under insertion of an arc on a missing pair in an oriented graph. [Model transfer](docs/FACE-ANCHOR.md#cut)

**Exact thresholds at width three.** Write $R=R_3$. Both the directed model and the unrestricted uniform model with $p\ge3$ and link width at most three satisfy the following formulas.

| Support | Gap | Depth | Minimum |
|---|---|---|---|
| $2\cdot3^a,\ a\ge0$ | $q\ge2a+1$ | all $d$ | $R(d+2a+1)$ |
| $3^a,\ a\ge1$ | $q\ge2a$ | $d=2t$ | $R(d+2a)$ |
| $3^a,\ a\ge1$ | $q=2a$ | $d=2t+1,\ t\ge a+3$ | $R(d+2a)$ |

Thus for every $q$ at $k=R(q)$, **$\beta_{d+2}=3\beta_d$** from the start for odd gaps and at least from $d=q+6$ for even gaps. Small depths need care. At $q=2,k=3,d=1$ the [true cost](#odd) is five. At $q=3,k=6$ and $d\ge5$ the ordinary and directed costs are $2^{d+3}$ and $R(d+3)$ respectively, a ratio of $(4/3)^{\lfloor(d+3)/2\rfloor}$. [Comparison](docs/FACE-PERIOD.md#result)

**Proof of the rate.** By [local extraction](docs/FACE-BRANCH.md#local), some nonempty family of active rows in the link consists of size-$(d+q)$ faces and supports each occurring $d$-set at least $k$ times. Smaller occurring sets inherit the bound by completion inside a row. All rows are maximal. The number $M$ of rows is at most the number of maximal births. At each prefix of at most $d$ points, two rows give an obstruction in their union. Shrink it to an inclusion-minimal set absent given the prefix. If its size is $b+1\le w$, pinning all but one point gives $b+1$ disjoint branches at a cost of $b$ positions each. Recurse until the depth exceeds $d$. The inequality $R_w(n)\le (b+1)R_w(\max(0,n-b))$ gives the lower bound. [Branch lemma](Lean/Incidence/FaceProduct.lean)

Partition $d+j$ slots into groups of capacity $w-1$ plus at most one smaller group. In a group of capacity $b$ forbid taking all of its $b+1$ points. Add $q-j$ compulsory points. Maximal rows omit one point per group. An occurring $d$-set leaves at least $j$ group slots free, with $u+1$ completions in a group with $u$ free slots. Transferring a unit from a smaller positive remainder to a larger one below capacity decreases their product of choices. Hence there are at least $R_w(j)$ completions. [Physical local upper bound](Lean/Incidence/FaceCapacity.lean) For directed graphs use cyclic triangles and nonadjacent pairs, with all arcs forward between groups. Order the two anchor points before them. The upper and lower bounds differ by a bounded factor for fixed $q,k,w$, giving the limit.

**Sharper lower bounds.** In width three every used point missing from a row is blocked by at most two points of that row, by maximality. This property persists when restricting to rows containing a fixed set. At depth zero $M\ge k$. At depth one count occurrences of the three entries of a conflict, repeating a point if necessary. Each occurs at least $k$ times, with at most two hits per row. At larger depths either two used points never occur together, giving two branches costing one slot each, or a missing triple gives three branches costing two slots each by pinning each pair. Induction gives $M\ge k3^t$ at $d=2t$ and $2M\ge3k3^t$ at $d=2t+1$. A triple absent from the active rows may be physically feasible, so disjointness here applies only to active rows. [Lean](Lean/Incidence/FaceTernary.lean)

For odd depth, suppose each row has at most $d+2j$ points outside a common set $X$, with $2\cdot3^j<3k$. For $0\le l\le3$ and $t\ge j+l$ we claim

$$6M\ge(9+l)k3^t.$$

Induct on $t$. Level zero follows from the preceding bounds. If $j=0$, pinning one row outside $X$ determines it uniquely, impossible at support two or higher. Otherwise $l,j\ge1$ and $t\ge2$. An absent pair already gives the full claim by the even bound. Assume every pair occurs. A conflict below is a triple absent from the rows.

1. If a row misses two points of a conflict, pin a blocking pair for each missed point. These at most four pins give an extra branch disjoint from all three pair branches of that conflict. The latter use $(t-1,j,l-1)$ after adding their pins to $X$. Together they pay $(9+l-1)k3^t$ toward $6M$. The extra branch pays at least $9k3^{t-2}$, exactly the increment needed.
2. Otherwise every row takes two points per conflict. Identify points with equal incidence columns. Conflicts sharing two columns coincide because the first two values determine the third. If distinct conflicts $abc,auv$ share one column, all four combinations containing $a$, one of $b,c$ and one of $u,v$ occur. A missing combination would give two shared columns. By the even bound these four disjoint branches pay at least $4k3^{t-1}$ rows. Pinning $bc$ forces $uv$ too. All four points were variable, so this branch adds four points to $X$ while using only two pins. Apply $(t-1,j-1,l)$, obtaining $6M\ge (24+9+l)k3^{t-1}$ as needed. [Forced positions and extra branch](Lean/Incidence/FaceFork.lean)
3. With disjoint conflicts on columns, every variable column occurs in a conflict by the blocking property. Each conflict consumes at least two positions outside $X$ and has at most three patterns. Thus $M\le3^{t+j}$, contradicting the odd bound. [Capacity](Lean/Incidence/FaceTight.lean)

Take $l=3$ and $X$ empty. The resulting $M\ge2k3^t$ for $q\le2j,\ 2\cdot3^j<3k,\ t\ge j+3$ gives the third exact row with $j=a$. [Lean proof from promotion](Lean/Incidence/FacePeriod.lean)

**Scope.** Lean covers the width-three lower bounds from promotion and the local uniform upper construction. The [realization theorem](#lift) also promotes the uniform certificates. The directed construction in this argument, limits and [complexity transfers](docs/FACE-PERIOD.md#cost) are written proofs. For each fixed parameter choice, use the [directed](docs/FACE-ANCHOR.md#host) or [uniform](docs/FACE-WIDTH.md#cost) wiring. Below the minimum, old promotion is impossible. At equality with no losses, static membership and one-step designated or global promotion are P-complete. Uniform NC decomposition implies P = NC. The [conditional OMv update bound](docs/FACE-BRANCH.md#cost) applies even with timing restricted to histories with all old target labels frozen. [Reproduction](scripts/check_face_period.py) checks small links, overlapping conflicts and two actual edits. Beyond [adjacent ranks](#swaps), the general growth rate for $q\ge2,\ w\ge3,\ k>R_w(q)$ and the optimal constants for intermediate supports remain open.

<a name="profile"></a>

## How many positions decide the eventual constant?

[Detailed proof in Chinese](docs/FACE-PROFILE.md#result) · [Reduction in Lean](Lean/Incidence/FaceProfileCore.lean) · [Replication](scripts/check_face_profile.py)

For the [ordinary graph problem](#growth) put $m=d+q$, $c=\lceil k^{1/q}\rceil$, $\rho=k/c^q$ and let $h$ be the largest integer in $[0,q]$ with $(1-1/c)^h\ge\rho$. Then $h<q$. Eventually
$$\beta_d=c^m\lambda.$$
We can compute $\lambda$ with at most $L=\max(0,3h-1)$ positions on at most $cL$ vertices. A polynomial in $q,c$ suffices for the starting rank. The finite optimization can still take exponential time.

### A separation exponential in the gap

Fix $t\ge1$, $a\ge0$, $q=t+2$, $d=t+a$ and $k=5\cdot2^t$. At the **same** ranks $r=2+d$, $s=r+q$ and the same support threshold, ordinary and prescribed $s$-partite graphs satisfy
$$\beta_{\rm ord}\le 5^{t+1}3^a,\qquad \beta_{\rm part}\ge 3^{t+a}k,\qquad
\beta_{\rm part}/\beta_{\rm ord}\ge (6/5)^t.$$
This holds throughout $d\ge q-2$. Each fixed gap can still have the same eventual growth multiplier in both models.

Join $g=t+1$ pentagons and $a$ independent triples by all cross edges. Maximal cliques choose one edge per pentagon and one vertex per triple. A pentagon has $1,2,5$ completions for zero, one or two free positions. An independent triple has three for one free position. Each empty position pays a factor of at least two. Among $q=g+1$ empty positions at least one whole pentagon or one triple is free, gaining at least another factor of $5/4$. The resulting minimum is $5\cdot2^t$.

Add two more independent triples and restore one missing edge between them. The same count makes every full witness survive. An old object containing one endpoint, one vertex per pentagon and one per original triple has $2\cdot2^g$ extensions before and $3\cdot2^g$ after. Every old clique contained in a new clique could already extend by an alternative endpoint. There are no losses. Conversely $2^q<k\le3^q$ forces at least three choices in some remaining coordinate in the partite model, even after any prefix of fewer than $d$ pins. Otherwise fixing down to $q$ remaining positions permits at most $2^q$ extensions. Branch for $d$ steps and count $k$ leaves per prefix. [Lean local product, coordinate bound and ratio](Lean/Incidence/FacePentagons.lean)

With zero losses and at most the ordinary upper budget, old promotion is impossible on the prescribed parts and [P-complete on ordinary graphs](docs/FACE-BRANCH.md#cost) for each fixed parameter choice. The example proves attainability. The hardness reduction uses separate wiring. The general comparison does not assume tightness of either bound.


### Computing the eventual coefficient

**Support profile.** In a conflict graph with independence number $\ell$, take a nonempty family of independent $\ell$-sets covering its vertices. For each $0\le j\le\min(q,\ell)$, every occurring $(\ell-j)$-set must lie in at least $\lceil\rho c^j\rceil$ rows. Minimize $B/c^\ell$, counting **all** maximal independent sets in $B$. Include the empty graph at rank zero. Pinning any used point, retaining the rows containing it, deleting it and restricting to the remaining used points preserves the profile. Distinct maximal sets of this restriction extend to distinct original facets containing the pin.

To lift a profile, add $m-\ell$ isolated copies of $K_c$ in the conflict graph. Leaving $j$ positions free in the profile leaves $q-j$ other choices of a position, each with $c$ options. This gives at least $k$ extensions. Conversely, if an original instance has $a\ge q$ such components, project off them and deduplicate rows. For any occurring $(\ell-j)$-set, pin also $a-(q-j)$ of those components as in a preimage. The resulting $d$-set has at least $k$ extensions, with multiplicity at most $c^{q-j}$ per projection. The projected profile has cost divided by $c^a$, even for short facets.

**Reduction.** At rank $\ell$ we need $n\ge c\ell-h$ vertices. At rank $q$, the [closed neighborhood product bound](#growth) on $cq-h-1$ vertices gives at most $(c-1)^{h+1}c^{q-h-1}<k$ rows. Pad a shorter profile with free components. At larger ranks, some closed neighborhood has size at least $c$, since otherwise at rank $q$ the product is at most $(c-1)^q$. Pin its center and induct. [Lean](Lean/Incidence/FaceShortage.lean)

Without a $K_c$, if all closed neighborhoods have size at most $c$, cover the vertices by the closed neighborhoods of a row. Vertices covered only at one specified position form a clique, since two compatible ones could replace that position. Thus $2n\le(2c-1)\ell$, giving $\ell\le2h$. Otherwise pin a point eliminating at least $c+1$ vertices and iterate. This proves $(c+1)\ell\le n+3h$ for profiles. Original instances can stop at rank $q$, giving $(c+1)m\le n+S$ with $S=h+\max(q,2h)$.

At positive rank with $n\ge c\ell$, some point belongs to at most $B/c$ facets by summing point counts. A $K_c$ gives the same conclusion by disjointness. Pin such a point. The normalized cost cannot increase. A terminal positive rank has no $K_c$ and $c\ell-h\le n<c\ell$, so $\ell\le3h-1$. This proves the finite minimum claim for profiles. Replacing $(q,k)$ by $(q+u,kc^u)$ preserves $c,h,\rho$ and only adds tests. The optimum is nondecreasing, and **constant once $q\ge L$**.

**Polynomial starting bound.** Put $t=n+h-cm$. If $t<d$, there are at least $m-2h-t[1+(c+1)(c+t)]$ isolated copies of $K_c$. Indeed every closed neighborhood has size at most $c+t$ by the vertex lower bound after pinning. Repeatedly pin a center with closed neighborhood larger than $c$. Removing $v$ points spends $v-c\ge1$ units of $t$, so at most $t$ pins remove at most $(c+1)t$ points. At terminal rank $m'$ there are at least $2n'-cm'$ singly covered vertices. At least $m'-2h$ positions therefore have $c$ private vertices, each such group an isolated clique. Restoring deleted points spoils at most $c+t$ groups per point. [Lean avoidance and restoration](Lean/Incidence/FaceIsolated.lean)

Choose the smallest positive $J$ with $2^J k\ge c^S$, put $t_0=h+2cJ$, and let $N$ be the smallest positive multiple of $J$ at least
$$\max\{S,L,q+t_0+1,\ 2h+q+t_0[1+(c+1)(c+t_0)]\}.$$
Write $F_m=\beta_{m-q}$. For $m\ge N$ the lift gives $F_m\le c^m\lambda$. Strict inequality forces $n>cm+2cJ$ in any optimum, since otherwise at least $q$ components can be projected off. The charge $mF_m\ge nF_{m-1}$ propagates any strict shortfall backwards. Also $F_N\ge k c^{N-S}$ by branching on a $K_c$ or, when absent, counting all points using $n\ge cm$ above $S$. A shortfall at $2N$ forces a multiplier at least $c(1+J/N)$ for each of the last $N$ steps. As $(1+J/N)^{N/J}\ge2$, this gives $F_{2N}\ge c^{2N}$, a contradiction. Equality therefore holds for all $m\ge2N$. From $2N+1$ on, every optimum on used points has $n\le cm$ by charging, so the isolated component bound applies with $t\le h$. [Lean recurrence and arithmetic](Lean/Incidence/FaceOnset.lean)

**The third range at $c=3$.** For $8/27<\rho\le12/27$ we have $h=2$. At $q=3$ the eventual coefficients for $k=9,10,11,12$ are respectively $25/81,25/81,4/9,4/9$. At every $q\ge4$ the four successive right-closed intervals ending at $25/81,1/3,10/27,4/9$ have coefficients equal to their right endpoints. The constructions use two disjoint pentagons, one isolated vertex, a pentagon and an edge, or two disjoint edges, respectively. Two pentagons have minimum extension counts $1,2,4,10,25$ for $j=0,1,2,3,4$. Gap three omits the last test.

Here is the lower bound. Terminal graphs are triangle-free with $n=3\ell-e$, $e=1,2$, and maximum degree at most $4-e$ by pinning. For maximum degree two, the only connected components with $3\alpha-n=1$ are an edge and a pentagon. At deficit two they are a single point, a four-vertex path, a square or a seven-cycle, by counting independent positions in paths and cycles. Testing these and pairs of deficit-one components gives the stated bounds.

A degree-three point $x$ requires $e=1$. Its neighbors $A$ form an independent triple. After deleting its closed neighborhood all remaining vertices must be used by the pinned rows, by the lower bound on their number. The residue has deficit two and maximum degree two. In particular any two degree-three points are at distance at most two. A triangle-free graph on nine vertices with independence number three is impossible. Deleting the closed neighborhood of a point of degree at most two leaves six vertices with an independent triple, by considering three neighbors or three nonneighbors of one vertex. All nine degrees would therefore equal three, violating parity.

* At rank five the residue is two pentagons. If one is entirely touched by $A$, two members of $A$ have two contacts each there, so the other pentagon has no contacts by the distance condition. Deleting it gives the impossible nine-vertex graph. Otherwise each pentagon has at least three touched points, since the untouched vertices together have independence number at most two. There are then ten degree-three points. Each uses its entire radius-two neighborhood to reach the other nine, leaving no edges to the remaining four points, impossible on the cycles.
* At rank four the residue is a pentagon and an edge. A seven-cycle has only seven rows and at least nine are needed. Untouched vertices form a clique, so at least five vertices are touched. Both endpoints need contacts. Otherwise any independent set in the remaining nine vertices could add the untouched endpoint, forcing the impossible nine-vertex graph. Distinct members of $A$ must touch the two endpoints. A degree-three member $a$ touches the edge and must reach all touched cycle vertices via one cycle neighbor. Thus exactly three consecutive cycle vertices and both edge endpoints are touched. Two degree-three members hitting the edge would share the middle cycle neighbor, exceeding its degree bound. Thus the other endpoint is touched only by a degree-two member. The third member must hit both outer cycle vertices. Take these last two members, the endpoint touched by $a$, the middle cycle vertex and one untouched cycle vertex. They form an independent set of five.
* Rank three needs at least nine rows. For $\rho>1/3$, every point needs four rows, so the residue consists of two disjoint edges. Every endpoint touches $A$, and some $a\in A$ touches both edges. At most one endpoint is private to any member of $A$, since two would be independent and could join the other two members. At most four triples contain $a$, including $A$ itself, so $A$ is active. Each pair in $A$ needs a second extension. Each member therefore owns one private endpoint. The fourth endpoint touches exactly two members, by triangle freedom. Counting triples through $x$, then the others with three, two or one members of $A$, gives $4+1+3+4=12$.

For $q=3,k=9,10$ the formula **$\beta_d=25\cdot3^{d-1}$ holds from $d=1$**. At zero use $k$ rows. A triangle or $n\ge3m$ gives growth by at least three. Otherwise the original bound with $S=6$ gives $m\le5$. Rank four with eleven points has at least $\lceil11\cdot9/4\rceil=25$ rows. With ten points it requires two pentagons. Rank five is impossible by the same degree argument after pinning down to rank four. The [partite coefficients](#kernel) at these two supports are eventually $1/3,4/9$.

[Scope and costs](docs/FACE-PROFILE.md#audit) cover width-two links, balanced cliques allowing one faction, and synchronous cliques on a previously absent pair. Projection, lifting, the classification, the assembly of the recurrence and computational reductions are written proofs. Lean checks the indicated intermediate theorems.


<a name="growth"></a>

## Does the threshold stabilize without a prescribed partition?

**Ordinary graph theorem.** Fix the gap $q=s-r\ge1$ and support $k\ge2$. Put $d=r-2$, $m=d+q$ and $c=\lceil k^{1/q}\rceil$. Under the size cap $s$, let $\beta_d$ be the least number of maximal clique births allowing an old $r$-clique to enter level $k$ after one edge insertion. Then **$\beta_{d+1}=c\beta_d$ for all sufficiently large $d$**. The constant can be computed on graphs of a bounded rank. For gap two, the eventual formula is $c^{d+1}\lceil k/c\rceil$ except at $k=5$, where it is $5\cdot3^d$ for every $d$. The [partite minimum](#kernel) is eventually $6\cdot3^d$ at five. [Full proof and bounds](docs/FACE-GROWTH.md#result)

**Proof.** Work in the complement of the common neighborhood of the edited pair. Maximum independent sets have size $m$. Active rows are a nonempty family of such sets supporting every occurring $d$-set at least $k$ times. Count all maximal independent sets, including short ones. Discard unused vertices. Distinct maximal sets in a restriction extend to distinct maximal sets in the original graph. Pinning a used vertex gives a smaller problem, hence $n\beta_{d-1}\le m\beta_d$ on $n$ used vertices in an optimum. A conflict clique $K_c$ gives $c$ disjoint branches. The disjoint union of $m$ copies of $K_c$ gives $\beta_d\le c^m$.

Write $D=3q(c-1)$. Every maximal row hits each closed neighborhood. If these had size at most $c-1$, then after pinning any occurring $d$-set, branching on successive hits would count at most $(c-1)^q<k$ extensions. Thus one can remove at least $c$ vertices per pin, giving $n\ge cd+q$. In the absence of a $K_c$, the vertices covered by just one particular member of a fixed row form a clique, since two nonadjacent ones could replace that member. If all closed neighborhoods have size at most $c$, counting hits gives $2n\le(2c-1)m$, hence $m\le2q(c-1)$. Above that rank one can instead remove at least $c+1$ vertices per pin. Thus $n\ge(c+1)m-D$ without a $K_c$. Branching on a $K_c$ when present and summing point degrees otherwise gives at least $k c^{\max(0,d-D)}$ active rows. [Lean counting](Lean/Incidence/FaceScarce.lean)

A $K_c$ missed by some row costs at least $k c^{d-c-D}$ additional rows for $d\ge D+c$. Pin at most $c$ points in that row blocking its members. [Lean extra branch](Lean/Incidence/FaceFacetGrowth.lean) Otherwise take a maximal disjoint collection of $t$ copies of $K_c$. Each row meets each group exactly once. If $t\le d$, pin one row's choices. No further $K_c$ remains, so $n\ge(c+1)m-t-D$.

For each group with an outgoing conflict choose one external endpoint. At most $3(q-1)$ chosen endpoints occur in any row, counting repetitions. On their groups, draw an arrow to the group containing that endpoint, if any. Outdegree is at most one. Repeatedly select a vertex of indegree at most one and remove it and its neighbors. More than $3(q-1)$ groups would yield $q$ mutually nonadjacent groups. Free those choices and pin the rest of the row. Every chosen endpoint stays pinned, leaving at most $(c-1)^q$ extensions. This contradicts support. Each endpoint occurs at least $k c^{d-1-D}$ times, so at most $R=3(q-1)c^{D+q+1}$ groups have external conflicts. [Lean interaction bound](Lean/Incidence/FaceTouch.lean)

With $q$ isolated $K_c$ components, close the active family under permutations within them and append one independent component. A new $(d+1)$-set fixing the new choice inherits support. One fixing only old points fixes some isolated choice because only $q-1$ positions remain free. Release that choice, then restore its prescribed value. At most $c$ extensions collapse into one and the new component restores the factor. This operation multiplies the entire maximal family by $c$ and can be repeated.

Put $h=D+R+q,\ L=D+c,\ N=2h+L$. For $d\ge N$, $\beta_d\ge c\beta_{d-1}$. Either the optimum extends as above or $\beta_d\ge c\beta_{d-1}+c^{d-L}$. Indeed, a missed group already suffices. Otherwise, fewer than $q$ isolated groups would give $t<R+q$, hence $n\ge(c+1/2)m$. Apply the incidence bound and the active row bound at $d-1$. Every such extra cost raises $\beta_d/c^{d-L}$ by at least one, while this ratio is bounded by $c^{L+q}$. Once extension succeeds, equality persists. [Lean arithmetic](Lean/Incidence/FaceEventual.lean)

At $d\ge N+c^{L+q}+2$ we have $n\le cm$, no missed group and at least $m-D-R$ isolated components. Strip $d-h$ of them, keeping at least $q$. Each occurring $h$-set can be extended to a pinned $d$-set with those choices, so its extensions remain distinct after projection. Thus $\beta_d=c^{d-h}\gamma$, where $\gamma$ minimizes the rank-$h$ problem requiring $q$ isolated groups. At most $(h+q)c^{h+q}$ vertices suffice. [Details](docs/FACE-GROWTH.md#kernel)

**Two explicit ranges.** At the last $q$ positions, repeatedly choose a vertex occurring in the most rows. Its closed neighborhood hits all rows, so the count is at most the product of the $q$ successive neighborhood sizes, whose sum is bounded by the number of remaining vertices. Balancing factors maximizes this product. Thus $k>(c-1)c^{q-1}$ forces $n\ge cm$. In the stable range equality holds. All closed neighborhoods have size at most $c$ by pinning, and the neighborhoods of one row partition the graph into isolated $K_c$ components. The price is $c^m$, for every $d$ when $k=c^q$ by incidence alone.

For $q\ge2$ and $(c-1)^2c^{q-2}<k\le(c-1)c^{q-1}$ the same argument gives $n\ge cm-1$. In the stable range, at $n=cm$ either all components are as above or pinning a point with closed neighborhood larger than $c$ gives an optimal section with exactly $c(m-1)-1$ points. At $cm-1$ points, closed neighborhoods have size at most $c$. Covering by one row leaves either one smaller component or one overlap, with $m-2$ isolated groups and a remainder on $2c-1$ vertices. Its complement is triangle-free of minimum degree at least $c-1$. In the bipartite case it is complete with sides $c-1,c$. Otherwise every vertex has at most two neighbors on a shortest odd cycle, so $5(c-1)\le2(2c-1)$. Only a five-cycle at $c=3$ survives. This yields $(c-1)c^{m-1}$ except at $c=3,k\le5\cdot3^{q-2}$ within this range, where the price is $5\cdot3^{m-2}$. [Matching constructions, the all-rank proof at five and six, and proof scope](docs/FACE-GROWTH.md#closed)

The transfer to balanced and first-appearance simultaneous cliques uses [pairwise compatibility](docs/FACE-ANCHOR.md#result). The complete assembly, extension, classification and [complexity reductions](docs/FACE-GROWTH.md#audit) are written proofs. [Independent tests](scripts/check_face_growth.py)

<a name="balance"></a>

## When does one outside point suffice for a closed formula?

In the [uniform link model](#width), set $d=1$, $m=q+1$ and choose the least $n$ with $\binom{n-1}q\ge k$. For $w\ge m+1$, **$\beta=\lceil nk/m\rceil$ at every support**, without the packing density assumption. Every used point needs $k$ rows, so at least $n$ points are needed. Conversely choose $\lceil nk/m\rceil$ distinct rows on $n$ points. If a point has degree below $k$, another has degree above $k$. Swapping the latter for the former in some row is possible without duplicating a row by comparing their exclusive degrees. The total deficit strictly decreases. Take the downward closure. [Lean exchange](Lean/Incidence/FaceBalance.lean) · [Lean exact price](Lean/Incidence/FaceOne.lean)

For general $d\ge1$, put $m=d+q$ and use $a,K,n$ from [packing](#packing). Each $(m+1)$-set contains a conflict of size at most $w$, so it contains at most $w$ active rows. On $v$ used vertices this implies $(m+1)M\le w\binom vm$. When $(m+1)k>wK$, the lower bound on $M$ excludes $v=n$ and forces at least $\lceil(n+1)A_{d-1}/m\rceil$ births. At $d=1,n=m+2,w=m$, the original price is attained exactly when $2k\le m^2$. Indeed it then costs at most $k+m$ rows. At most $m$ avoid any given vertex, so each $(m+1)$-set misses an $m$-set. [Detailed proof](docs/FACE-BALANCE.md#width) · [Lean equivalence](Lean/Incidence/FaceTwoExtra.lean)

<a name="packing"></a>

## When does a packing determine the cost of one edit?

Keep the [link model](#width) and let $\beta$ be the least number of maximal births permitting an old object to enter level $k$. Write $m=d+q$. Choose the least $a\ge1$ with $K=\binom{q+a}q\ge k$ and set $u=K-k,\ n=m+a,\ T=\binom nm$. A packing consists of distinct $m$-sets on $n$ points with each $d$-set in at most $u$ of them. Let $P$ be its maximum size.

**Our packing theorem.** If $(a+1)u\le K$, every promotion costs at least $T-P$ maximal births. For an unrestricted uniform host with $m+1\le w\le p$ this is exact. When also $au\le q$, it gives $\beta=T-u$. [Full proof in Chinese](docs/FACE-PACKING.md#packing) · [Lean budget equivalence](Lean/Incidence/FacePacking.lean)

**Counting active witnesses.** In the link, let $M$ count the extracted active rows. They are distinct maximal $m$-sets, and every *occurring* $d$-set lies in at least $k$ rows. Pinning one used point and deleting it from the rows containing it decreases both $d$ and $m$ by one. At $d=0$, the $k$ required $q$-sets use at least $q+a$ points. Induction gives at least $n$ points at the root. Count point-row incidences to obtain

$$M\ge A_d\ge Tk/K,\qquad A_0=k,\qquad A_i=\left\lceil\frac{(i+q+a)A_{i-1}}{i+q}\right\rceil.$$

This applies at all widths and densities. [Lean recurrence](Lean/Incidence/FaceFront.lean)

**Compression.** We prove by induction on $d$ that some $n$ used points admit a packing $H$ with $M+|H|\ge T$. For $d=0$ omit any $u$ rows. At exactly $n$ used points, every set of size at most $d+1$ occurs. Otherwise take a minimal absent set $Y$ of that size or smaller, pick $x\in Y$ and extend $Y\setminus\{x\}$ inside a row to a $d$-set. Its extensions all avoid $x$, leaving at most $\binom{q+a-1}q<k$ choices. Hence *all* $d$-sets are supported and the missing rows form a packing. [Lean minimum case](Lean/Incidence/FacePack.lean)

With at least $n+1$ points, pin a minimum-degree point $x$ appearing in $b$ rows. Put $T'=\binom{n-1}{m-1}$. Then $(n+1)b\le mM$ and $b\ge T'k/K$. The density condition gives $(a+1)b\ge aT'$, so $M\ge b+T-T'$ by $mT=nT'$. By induction the pinned family admits $H'$ with $b+|H'|\ge T'$. Adjoin $x$ to every omitted row in $H'$. Each $d$-set containing $x$ inherits the packing bound. For one avoiding $x$, bound its load by that of any of its $(d-1)$-subsets in $H'$. Thus the lifted packing suffices. [Lean compression](Lean/Incidence/FaceCompress.lean)

Conversely, omit the packing from the full layer and take the downward closure of the remaining rows. Every $d$-set retains at least $K-u$ extensions. All facets have size $m$, so width at most $m+1$ suffices for [record realization](#width). If $au\le q$, any $u+1$ omitted rows share at least $n-(u+1)a\ge d$ points. Thus $P=u$, attained by any $u$ omissions. If $u=1,a=q+1$, the complements of the omissions must be pairwise disjoint and this suffices, so $P=\lfloor n/a\rfloor$. For $d=q=2,k=9$ this gives $35-2=33$. This last evaluation is a written corollary.

**Rigidity and all new ranks.** When $k=K$, at least $T$ active rows are required. Applying the [integer binomial shadow bound](Lean/Incidence/FaceShadowSize.lean) repeatedly shows that at least $\binom nj$ new faces of size $p+j$ appear for every $0\le j\le m$. If $d\ge1$ and there are just $T$ maximal births, each used point occurs at least $\binom{n-1}{m-1}$ times. Double counting forces exactly $n$ points. All their $m$-sets are active and no extra facets remain. Thus the entire link is the downward closure of this layer. Every $(m+1)$-set on these points is a minimal nonface. This proves $\beta=T$ exactly for $w\ge m+1$, where the full layer attains every rank bound simultaneously. For $q=1,d\ge1$ we get $\beta=\binom{d+k}{d+1}$ exactly for $w\ge d+2$. [Lean profile and equivalence](Lean/Incidence/FaceBinomial.lean)

**Beyond the density condition.** For $d=q=2,\ p\ge w\ge5$, supports $2$ through $10$ give $4,5,11,14,15,25,28,33,35$ maximal births respectively. At $k=7$ we have $(a+1)u=12>K=10$. The recurrence gives 25. To attain it, partition the edges of a complete graph on five points into two complementary five-cycles. Give each cycle a distinct extra point. For every cycle edge, omit the four-set complementary to the edge and its cycle's extra point in this seven-point ground set. A pair of extra points loses no rows. Every other pair loses three, so the 25 retained rows suffice. [All nine cases](docs/FACE-PACKING.md#examples) · [Lean certificates for supports four, seven and eight](Lean/Incidence/FaceOmissions.lean)

**Which graphs can realize the optimum?** For $d=q=1$ the active rows form a graph of minimum degree at least $k$. Uniform hosts with $p\ge w\ge3$ attain $\binom{k+1}2$. Ordinary graphs give a triangle-free link, hence at least $2k$ points by disjoint neighborhoods at an edge. The complete bipartite graph with sides of size $k$ attains $k^2$. For transitive tournaments in oriented graphs, the [filtered link](docs/FACE-ANCHOR.md#cut) has no transitive triangle. Each active point has $c=\lceil k/2\rceil$ neighbors in one direction forming an independent set $A$. Repeat at a point in $A$ to obtain a disjoint independent set of size $c$. Count $ck$ edges incident to $A$, then at least $c(k-c)$ more from the second set avoiding $A$. A cyclically oriented complete tripartite graph on parts $c,c,k-c$ attains $c(2k-c)$. Place the edited endpoints first in order. [Lean promotion bound](Lean/Incidence/FaceOrientation.lean) · [Lean cyclic construction](Lean/Incidence/FaceCyclic.lean)

**Consequences and limits.** Below the minimum the old promotion flag is always false. At equality the [uniform](docs/FACE-WIDTH.md#cost) and [directed](docs/FACE-ANCHOR.md#host) wiring arguments preserve zero losses. Static membership and one-step promotion are P-complete, uniform NC decomposition implies P = NC, and the [online OMv exclusion](docs/FACE-BRANCH.md#cost) uses physical input size. These reductions are written proofs. The packing test need not be efficient. Its necessity beyond the density condition is open here, as is the general adjacent-rank minimum for $2<w<d+2$ when $w-1\nmid d+1$ ([exact multiples](#swaps)). [Checks from physical records](scripts/check_face_packing.py)

<a name="jump"></a>

## Two thresholds and a divisibility condition for higher support

Keep the [link model](#width) without part restrictions. An old $r$-face enters level $k$ if it newly belongs to the largest set of $r$-faces each supported by at least $k$ distinct $s$-faces, each with all its $r$-subfaces present in the set. Let $\beta$ be the fewest maximal births permitting such a promotion. Take $d\ge1,\ k\ge3,\ q\ge1$ and $n=2d+k$. Define $c(n)=\lceil n/2\rceil+\mathbf 1_{n\bmod 4=2}$.

| Width cap | Lower bound on $\beta$ | Necessary and sufficient for equality |
|---|---:|---|
| $w\ge d+k$ | $d+k$ | $q\ge k-1$ |
| $w<d+k$ | $n$ | $w\ge c(n)$ and $q\ge d+k-2$ |

**Odd boundary.** If $n=2w$ and $w=2a+3$, then $\beta=n+1$ whenever $d+q\ge4+6a$. Thus the table and this additional case determine every width at least $\lceil n/2\rceil$ for sufficiently large $q$. At $(p,r,s,k)=(7,10,17,4)$ the exact minima for width caps 5, 6 and 7 are **11, 10 and 7**. For smaller gaps a failed equality test only improves the lower bound by one. For example, the minimum gap attaining 11 at $(d,k,w)=(3,4,5)$ remains to be determined here. [Full argument in Chinese](docs/FACE-JUMP.md#result)

**Pinning.** Use the nonempty active rows of length $d+q$ in the link certificate. They are maximal, so their number $M$ is at most the total birth count. Any occurring set of $i\le d$ points extends to a $d$-set in a row, hence occurs in at least $k$ rows. Until $d$ points are pinned, choose two remaining rows and pin a point in just one. This loses at least one row per step, giving $d-i+k$ rows initially. If $M=d+k$, each used point misses at most one row. In any fixed row we can select a different point missing from each other row, so $d+q\ge d+k-1$. For equality use all single omissions on $d+k$ points and pad with common points. Splitting $d+k-1$ into parts of size $w-1$ and a remainder, then independently taking one omission on each part enlarged by one, gives the general upper bound $R_w(d+k-1)$ for $q\ge k-1$. Here $R_w(t)=w^{\lfloor t/(w-1)\rfloor}(1+t\bmod(w-1))$. [Pinning](Lean/Incidence/FaceSlope.lean) · [Products](Lean/Incidence/FaceBuild.lean)

**Narrower links.** Adding any varying point to a row missing it creates a nonface. Take a physical obstruction of size at most $w$ inside this set, then shrink it until it is minimally absent from the active rows. The resulting set contains the point and has size $2\le h\le w$. Whenever $h<d+k$, induct on the remaining pin budget $d$, starting with $k$ rows at zero. For $h\le d+1$, the $h$ disjoint classes containing all but one point yield $h(d-h+1+k)\ge2d+2k-2>n$. Otherwise some point in the missing set misses at least two rows, since $M\ge d+k>h$. Pin it. The other $h-1$ points remain minimally absent. Induction leaves at least $2(d-1)+k$ rows. This proves the second lower bound. [Structure at equality](Lean/Incidence/FaceJump.lean)

At equality all maximal faces are active. Repeat the argument pinning any chosen varying point in its own obstruction. At most two rows can miss it. Thus $n\le2w$. If the union has $t$ more points than a row, then $t\ge1$. At $t=1$ the omissions are all different. At $t\ge2$, counting omissions gives $nt\le2(d+q+t)$. Both imply $d+q\ge n-2$.

**Why squares are forced.** At $n=2w$, any set of used points whose omissions cover all rows contains a subcover of size at most $w$, by the physical width and maximality statement. Its omissions must be disjoint pairs. Every varying point belongs to such a subcover by adding it to a row missing it. Draw an edge between the two rows missing each varying point and suppress parallel edges. Minimum degree is at least two by row incomparability. Every edge cover contains a perfect matching. [Pairing](Lean/Incidence/FacePairing.lean)

For any two neighbours $U,T$ of $A$, allow edges incident to $A$ or avoiding both $U,T$. These edges cannot cover everything, since any matching covering $U,T$ would have to use $A$ twice. An uncovered vertex $B$ therefore has neighbourhood exactly $\{U,T\}$. Apply this rule to neighbours $A,B$ of $U$. The resulting vertex must be $T$ because it is adjacent to $B$. Thus $T$ has neighbourhood exactly $\{A,B\}$, as does $U$ by symmetry. A third neighbour of $A$ would need a second common neighbour with $U$, which is impossible. Each component is a square, giving $4\mid n$. [Neighbourhood proof](Lean/Incidence/FaceParity.lean) · [Divisibility](Lean/Incidence/FaceSquare.lean)

**Construction.** Take a cycle of length $4+(n\bmod4)$ and fill out the remaining vertices with squares. A point corresponds to an edge and is absent exactly in its endpoint rows. Use the downward closure of the rows. Minimal nonfaces are minimal edge covers. In a cycle their selected paths have one or two edges, so lengths 4 through 7 have maximum minimal cover sizes 2, 3, 4 and 4. These add to $c(n)$. Each row has $n-2$ points. Pad to length $d+q$. Pinning $d$ points excludes at most $2d$ rows.

For the odd boundary start with seven rows and columns missing the triples $\{i,i+1,i+3\}$ modulo seven. These Fano lines pairwise intersect, so any $j>0$ columns miss at most $2j+1$ rows in total. Every minimal cover has size three. Add $a$ squares with one opposite pair of edges doubled in each. Every row omits exactly three columns. There are $7+4a=n+1$ rows of length $4+6a$ before padding. Width is $3+2a$, and any $d$ points still leave at least $k$ rows. [Kernel-checked finite blocks](Lean/Incidence/FaceCycles.lean) · [Composition](Lean/Incidence/FaceRing.lean)

**Scope.** [FaceExact](Lean/Incidence/FaceExact.lean) proves local lower bounds and matching uniform-record certificates, including support two for $w\ge2$ and support three for $q\ge2,w\ge3$. Each certificate gives [a loss-free promotion in Lean](Lean/Incidence/FaceBudget.lean). The [wiring proof](docs/FACE-WIDTH.md#cost) realizes these optima with zero losses and gives the static, dynamic and parallel consequences under the same hypotheses as [arity transfer](#width). These reductions remain written proofs. The [independent test](scripts/check_face_jump.py) reconstructs an actual support-four promotion on 70,901 triples with seven births and zero losses. Models with additional role or time constraints require separate realizability arguments.

<a name="four"></a>

## A separation at support four with the same width bound

Take $r=p+1$, $s=r+q$ and $k=4$. Cap the whole host at $s$. For a pair edit $p=2$, for a triple edit $p=3$. The comparison fixes the outside object size at one. Count distinct vertex sets, including short maximal births. [Full table and proofs](docs/FACE-FOUR.md#result)

| Family | $q=1$ | $q=2$ | $q\ge3$ |
|---|---:|---:|---:|
| Ordinary cliques, balanced signed cliques allowing one faction, first occurrence of a simultaneous pair | 16 | 8 | 8 |
| Transitive subtournaments in oriented graphs | 12 | 8 | 7 |
| Unrestricted three-uniform hypercliques | 10 | 7 | 7 |
| $s$-partite ordinary or uniform hypercliques | 16 | 8 | 8 |
| Simultaneous sets with at least one earlier occurrence of the edited pair | 1 | 1 | 1 |

Each used point occurs in at least four active rows of size $q+1$ in the first four models. At $q=1$ these rows form a graph of minimum degree four. Five points suffice for triples by allowing all pairs and forbidding all triples. Five would force a tournament in the directed case, where two arcs with the same direction at one vertex force a transitive triangle. Six suffice by orienting three parts of size two cyclically. Ordinary cliques require disjoint neighbourhoods at the endpoints of any active edge, giving at least eight points, attained by $K_{4,4}$. Multiply the vertex counts by two for the sharp edge bounds.

At $q\ge2$ a conflicting pair of used points forces eight rows. Such a pair exists for ordinary cliques and also for the partite model by comparing two distinct rows in a part where they differ. Three pairs of alternatives and $q-2$ fixed points attain eight. For both width-three models the [square condition](#jump) excludes six births. For triples allow all subsets avoiding $abc,ade,bde$ on five points. The seven remaining triples are the facets, each point in at least four. Pad with common points for larger gaps.

**The direction constraint at gap two.** At most seven births would force exactly five used points by counting incidences and every pair must occur. In the resulting tournament at least seven triples are transitive. Each four-set must contain a directed triangle. A triangle lies in only two four-sets, so there are exactly three cyclic triples. Their complementary pairs cover five points, hence form a two-edge path and a disjoint edge. Relabel the cycles as $abc,ade,bde$ and assume $d\to e$ and $a\to b$. Then $e\to a,b$, $a,b\to d$ and $b\to c\to a$. Avoiding extra cycles forces $c\to d$ and $e\to c$, creating the fourth cycle $cde$.

At gap three a [seven-vertex tournament](docs/FACE-FOUR.md#seven) attains seven. [FaceSeven](Lean/Incidence/FaceSeven.lean) checks every subset, the support certificate and the lower bounds of seven and eight in the respective models. Append common sinks in order for larger gaps. The repeated-pair row follows from the [history theorem](#history). The adjacent counts, five-vertex exclusion, padding, wiring and [complexity consequences](docs/FACE-FOUR.md#scope) are written arguments. [Tests](scripts/check_face_jump.py) enumerate all 1,024 five-vertex tournaments and reconstruct physical edits for all three gap regimes.


<a name="anchor"></a>

## A pair edit can have a three-vertex obstruction

Fix $2\le r<s,\ k\ge2$ and a cap of $s$ vertices on feasible faces. Support counts distinct $s$-vertex witnesses whose $r$-subsets all survive. Maximal births count short faces too. Use $d=r-2,\ q=s-r$. Write $b_G(d,q,k)$ for the [ordinary graph minimum](#cube) and $b_D$ for the same optimization with cliques replaced by transitive subtournaments of an oriented graph.

**Anchor theorem.** For one missing pair, the minimum birth budget for an old promotion is $b_G$ for arbitrary signed graphs with balanced cliques allowing one camp, and for simultaneous cliques when the edited pair has never appeared. It is $b_D$ for induced transitive tournaments. Each minimum has the [static, dynamic and parallel consequences](#isolation) with zero losses and simultaneous freezing at the other scalar rank pairs. The results concern vertex-set support. Cycle and flow quotas and event-based peeling have different keys.

For a hereditary family $P$, pin $A$ and test $P_A(X)=P(A\cup X)$. Its maximal faces are exactly the original maximal faces containing $A$. For signs, fixing an endpoint determines every candidate's camp, so keep edges consistent with the resulting signs. A first occurrence of a temporal pair fixes the common time, so use its common neighborhood at that time. For directed inputs retain vertices and arcs that separately form transitive tournaments with $A$. Any directed triangle touching $A$ has already been excluded. It remains to test transitivity among the retained vertices. Conversely, prepend a totally ordered anchor to any external oriented graph. This also works when pinning an extra vertex. [Two-way constructions](docs/FACE-ANCHOR.md#cut)

**An exponential separation.** At support two,

$$
 b_G(d,q,2)=2^{d+1},\qquad b_D(d,q,2)=3^{\lfloor(d+1)/2\rfloor}2^{(d+1)\bmod 2}.
$$

A nonface in the directed model contains a missing pair or a directed triangle. Hence the [bounded obstruction recurrence](docs/RANK-ISOLATION.md#profile) applies with width three even though the edited record has size two. Two binary branches cost four choices over two positions, while a triangle costs three. Order disjoint directed triangles, an optional nonadjacent pair and $q-1$ singletons, directing all arcs forward between blocks. Full rows omit one point in each nonsingleton block. Any occurring $d$-point restriction leaves a choice. This attains the bound and the simultaneous rank profile. [Proof](docs/FACE-ANCHOR.md#width)

At support three and $q\ge2$ the [exact answer at all depths](#odd) agrees with unrestricted three-uniform hypergraphs at equal $d=r-|E|$. The [general uniform-rank theorem](#critical) explains the exceptional value at depth one.

At a minimum, the rows containing a varying vertex cannot meet all local demands, since pinning it would cut down the physical birth family. Exchange an endpoint for that vertex at a deficient object to obtain an old interface of positive support below $k$. Extend its order into the connecting witness and orient permanent blocks consistently with their interfaces. Copying endpoint arcs preserves transitivity on each replacement. Thus the [isolation construction](docs/FACE-ANCHOR.md#host) retains its fixed-parameter costs.

[FaceAnchor](Lean/Incidence/FaceAnchor.lean) checks filtering, directed realization and exchange. [FaceLocal](Lean/Incidence/FaceLocal.lean) proves the local graph recurrence. [FaceProduct](Lean/Incidence/FaceProduct.lean) and [FaceTriple](Lean/Incidence/FaceTriple.lean) prove the width and leading-count bounds. The constructions, coefficient bounds and complexity reductions are written proofs. [Physical tests](scripts/check_face_anchor.py)

<a name="critical"></a>

## Support three in every uniform rank

In an unrestricted simple $p$-uniform hypergraph a face contains all its internal records. Insert one missing record $E$. Cap face size at $s$, count all maximal births including short ones, and require three distinct surviving $s$-witnesses for each surviving $r$-face. Fix $3\le p\le r,\ q=s-r\ge2,\ d=r-p$. Write $d+2=u(p-1)+a,\ 0\le a<p-1$.

**The minimum number of births allowing an old object to enter level three is**

$$
\beta=\begin{cases}
2p-1 & d=p-2,\ q\ge p-1,\\
p^u(a+1) & \text{otherwise}.
\end{cases}
$$

For $p=4,r=6$, increasing the witness size from eight to nine lowers the minimum from eight to seven. At $p=4,r=9$ the minimum is 32 for every $q\ge2$. The [isolation theorem](#isolation) gives freezing below the minimum even with losses, P-completeness at equality with zero losses for static membership and one-step promotion, the uniform NC barrier for decomposition and the conditional OMv bounds for online flags. [Statement and costs](docs/FACE-CRITICAL.md#result)

**Two constructions.** In the [product](docs/FACE-CRITICAL.md#product), use $u$ groups of size $p$, an extra group of size $a+1$ if $a>0$, and $q-2$ fixed points outside $E$. Exclude all records containing an entire group. Each maximal extension omits one point per group. Fixing $d$ outside points leaves at least two group positions to fill, hence at least three choices. At the exception, take a disjoint union of one five-cycle for odd $p$ or one seven-cycle for even $p$, and enough four-cycles to reach $2p-1$ vertices. Its edges are the outside points, padded by $q-p+1$ fixed points. Exclude records covering all cycle vertices. Every minimal edge cover consists of paths on two or three vertices, hence has exactly $p$ edges across these cycles. Each maximal extension misses the two edges incident to one vertex. Fixing $p-2$ points leaves at least three possible vertices. [Cycle proof](docs/FACE-CRITICAL.md#ring)

**Counting active rows.** Pin the edit and any further prefix, then delete the prefix. Write $d$ for the remaining object size. Each active row is a maximal face of size $d+q$. Each occurring set of at most $d$ points occurs at least three times. Pin one point at a time separating two rows. Each step discards at least one row, giving $d+3$ rows. For any used point missing from a row, adding it exposes a physical nonface of size at most $p$. Shrink this to a minimal set of $h$ points never occurring together. It still contains the added point. Pinning all but one point in each possible way gives $h$ disjoint branches.

At $d=p-2$, if $h<p$ this yields $h(p+2-h)\ge2p$. If $h=p$, each single omission has at least one row. If some omission $x$ has only one, pin all except $x,y$ for each $y\ne x$. Apart from that one row, at least two rows must omit $y$, disjoint across choices of $y$. This gives $2p-1$. Below $2p$, repeat the argument through each varying point with that point fixed to get at least $2p-3$ occurrences. Each point thus misses at most two rows. If each row misses $t$ used points, $t=1$ needs at least $2p-1$ points by distinctness. Otherwise $(2p-1)t\le2(d+q+t)$ implies $q\ge p-1$. [Proof](docs/FACE-CRITICAL.md#deficit) · [Lean counting](Lean/Incidence/FaceDeficit.lean) · [Lean critical bound](Lean/Incidence/FaceCritical.lean)

For $d\ge p-1$, put $n=d+2$ and $R(n)=p^u(a+1)$. Let $F(n)=R(n)$ except for $q\ge p-1,a=1,u\ge1$, where we subtract $p^{u-1}$. Branching with $c=h-1$ costs $(c+1)F(n-c)\ge F(n)$. For an undiscounted child this follows by merging group sizes. For a discounted child, $c=p-1$ gives equality, and for smaller $c$ it suffices that $(c+1)(2p-1)\ge p(c+2)$. This proves the active row bound. [Arithmetic](docs/FACE-CRITICAL.md#branch)

<a name="components"></a>

## Why the exception cannot repeat

For $d=2p-3$, suppose there are fewer than $2p^2$ physical maximal faces. Every set of at most $p-1$ used points co-occurs. Otherwise a minimal missing set of size $c+1\le p-1$ already gives $(c+1)F(2p-1-c)\ge2p^2$ active rows. Also, if $S+x,S+y$ are missing $p$-sets, then $x,y$ have identical incidence columns. Indeed, a row containing $x$ but missing $y$ has at most $p-1$ points blocking the addition of $y$. Pin these with $x$ to get at least $p$ such rows. The $p$ branches from $S+y$ already give $p(2p-1)$ other rows. [Column proof](docs/FACE-COMPONENTS.md#columns)

Identify equal columns. A set of columns is feasible when the union of their points is feasible. Minimal nonfaces form a $p$-uniform hypergraph. Each active row gives a distinct maximal independent set. Conversely distinct maximal independent sets extend to distinct physical maximal faces, since their union cannot be feasible. [Proof](docs/FACE-COMPONENTS.md#quotient)

For any hyperedge $Z$, pin all except $i$ for each $i\in Z$. Each branch has at least $2p-1$ rows, so some branch has exactly that many. Every outside column occurs in this branch by column uniqueness. Every set of at most $p-1$ outside columns occurs there too, by the small obstruction bound at $d=p-2$. Thus every edge meeting $Z$ contains this particular $i$. Edge intersection is transitive, and the whole component shares $i$. [Common column](docs/FACE-COMPONENTS.md#center)

That branch omits $i$ and takes everything else in the component by maximality. Hence there are at least $2p-1$ patterns outside. If the component has another edge $Y$, choose $j$ in $Z$ outside $Y$. Each column of $Y$ occurs in the branch omitting $j$, so it must use at least two distinct component patterns. Together the $p$ branches yield at least $p+1$ patterns. Independent choices across components give at least $(2p-1)(p+1)>2p^2$ maximal faces. If all edges are disjoint, the count on columns is a power of $p$ already at least $p(2p-1)$, hence at least $p^3$. Both cases contradict the budget. For larger $u$, a smaller missing set again suffices, or branch on a physical $p$-nonface to multiply the preceding maximal-face bound by $p$. [Counting and induction](docs/FACE-COMPONENTS.md#count) · [Finite tests](scripts/check_face_odd.py)

**Lean proof for arbitrary width.** [FaceRate](Lean/Incidence/FaceRate.lean) and [FaceRows](Lean/Incidence/FaceRows.lean) establish the active-row recurrence. [FaceCluster](Lean/Incidence/FaceCluster.lean) works on the original vertices, with equal columns treated as shared points. It uses all missing active $p$-sets, including physical nonfaces. [FaceComponents](Lean/Incidence/FaceComponents.lean) proves a slightly different counting argument. If any component offers $p+1$ distinct patterns, combine these with $2p-1$ outside choices. Otherwise, among $2p-1$ rows agreeing on one component, two must agree also on a second component where some of the rows differ. Independently replacing both patterns gives $2p^2$ physical maximal extensions. [FaceThree.uniformPromotion](Lean/Incidence/FaceThree.lean) concludes the lower bound from an old promotion. [FaceExact.three](Lean/Incidence/FaceExact.lean) now supplies matching local constructions. Wiring and complexity reductions are written proofs. Width three also has the separate proof below.

<a name="odd"></a>

## Width three and the first eighteen births

For either transitive subtournaments in an oriented graph or unrestricted three-uniform hypercliques, set $d=r-|E|=2v+b$ with $b\in\{0,1\}$. For $q\ge2$ at support three the exact threshold is five for $d=1$ and $3^{v+1}2^b$ otherwise. In the directed construction use $v+1$ directed triangles, an optional missing pair, and $q-2$ singletons with all arcs forward between groups. At depth one use the regular tournament on five vertices instead of the nonsingleton groups. The [encoding](docs/FACE-ANCHOR.md#three) preserves the external family using triples. For $d\ge2$ the [ordinary graph threshold](#cube) is larger by a factor of $(4/3)^{v+1}$.

**Independent Lean proof for odd depths.** At depth three, any missing pair of used points gives two disjoint nine-row families. Otherwise each pair occurs at least five times and each occurring triple at least three times. Assume at most seventeen maximal faces. Identify equal columns. Missing triples intersect in at most one column by the same column argument. A region crossed by no missing triple can exchange its pattern with that of another row. Restrict to used points first. Any crossing triple occurs, so feasibility is preserved. An extension on either side would also extend the original pattern. Distinct restricted maximal faces extend to distinct physical maximal faces. [Recombination](Lean/Incidence/FaceMix.lean)

Two missing triples sharing a column force four disjoint three-row choices through it. Each neighbor misses at least six rows, so cannot itself be such a center. At least five rows omit the center, taking all its neighbors. Recombination gives twenty faces. With disjoint triples, each row takes two columns per triple. Five rows agree on one triple, so they differ on a second one. Two agree on both, allowing $2\cdot3^2=18$ recombinations. At larger odd depths branch on a missing pair or a physical forbidden triple. [Details](docs/FACE-ODD.md#columns) · [Columns](Lean/Incidence/FaceColumns.lean) · [Base case](Lean/Incidence/FaceEighteen.lean) · [Promotion](Lean/Incidence/FaceOdd.lean) · [Realized promotion](scripts/check_face_thresholds.py)

<a name="history"></a>

## A sharp threshold for repeated temporal pairs

A vertex set is feasible if all its pairs occur at some common time. Count a set once even if it occurs at several times. In the previous notation, let $t$ bound the number of previous times for the pair being inserted. No such bound is needed for other pairs. For fixed $t$, the minimum birth budget is

$$
 \beta_t =
 \begin{cases}
 b_G(r-2-2t,q,k) & 2+2t\le r,\\
 1 & 2+2t>r .
 \end{cases}
$$

At support two this is $2^{\max(0,r-1-2t)}$. With adjacent ranks it is $k^{\max(0,r-1-2t)}$. Below the threshold no old promotion is possible, even with losses. At equality with zero losses, the same P-completeness, uniform NC barrier, conditional OMv bounds and isolation apply as [above](#anchor). Only $t+1$ times are needed, and every edited pair can occur at exactly $t$ earlier times. [Statement and model](docs/FACE-HISTORY.md#result)

**Lower bound.** A promotion needs a new active witness. Inside it, take the edited pair and a missing pair from each earlier time containing the edited pair. At most $2+2t$ vertices now certify that every face containing them is new and occurs only at the edited time. Pad to that size within the witness when $2+2t\le r$. The common neighborhood of the pinned vertices is an ordinary graph. Every occurring object containing the pins must obtain all its support there, and every maximal extension there counts as a physical birth. [Proof](docs/FACE-HISTORY.md#lower)

**Attainment.** Let $p=\min(r+1,2+2t)$. Use controls of $p$ vertices joined to optimal ordinary external graphs, or a single $s$-clique when $p=r+1$. Cover each control by $t+1$ internal pairs, with its edited pair used just once. At each earlier time omit the corresponding pair of every control. At the final time omit only the edited pairs of closed controls. No aggregate clique contains chosen pairs from two different controls. Consequently a set is a simultaneous clique exactly when it is an aggregate clique avoiding all closed controls in full. A single insertion activates an entire control. [Projection](docs/FACE-HISTORY.md#mask)

For separation between controls, replace each connecting witness by a chain of $r$ witnesses. At each step exchange one old point for a fresh one. Give each intermediate object $k-2$ permanent supports and protect it to level $k-1$. At level $k$ the two adjacent witnesses are required together. This gives the original feedback condition with entirely private terminal points. At $(r,s,k)=(2,3,2)$ use two different missing pairs incident to the same controlled row in a tripartite host. The rows of different controls are nonadjacent. [Construction and costs](docs/FACE-HISTORY.md#host)

[FaceHistory](Lean/Incidence/FaceHistory.lean) checks pinning, extraction from a promotion, padding to exact width, the graph recurrence transfer and the simultaneous projection of multiple controls. The physical wiring and cost analysis are written proofs. [Event checks](scripts/check_face_history.py)

<a name="cube"></a>

## From surviving witnesses to maximal births

Insert a missing record $E$ of size $p$ into a simple $p$-uniform hypergraph of clique number at most $s$. A face has every internal record. Assume $2\le p\le r<s$, $k\ge2$, $d=r-p$ and $q=s-r$. A local certificate is a nonempty family $C$ of size-$s$ faces containing $E$ such that each occurring $r$-subset containing $E$ appears at least $k$ times. Write $\beta_d$ for the minimum number of maximal faces containing $E$ in such an instance, including short ones. These are exactly the births. Optimize separately with and without an $s$-partite restriction.

**Why this number matters.** By [rank isolation](#isolation), fewer births preclude promotion of any old object at level $k$, even with losses. At the minimum with no losses, static membership and one-step promotion are P-complete. A uniform NC decomposition implies P = NC. Reporting an online promotion flag excludes amortized $O(N^{1/2-\varepsilon})$ under OMv in the [stated model](docs/FACE-BRANCH.md#cost). All other scalar rank pairs can [freeze simultaneously](#copies). The [ordered, signed and single-time restrictions](docs/FACE-COPIES.md#transfer) preserve these conclusions for ordinary graphs.

**Rounding in graphs.** Let $p=2$ and $h=\lceil\log_2 k\rceil$. Set

$$
 A_0=k,\qquad A_1=\min(2^{1+h},2k+1),\qquad
 A_{i+2}=\min(2^{i+2+h},2A_{i+1}+A_i).
$$

When $h>q$ use only the second arguments. Then $\beta_d\ge A_d$. When $h\le q$, take a complete multipartite common neighborhood of the two endpoints with $d+h$ binary parts and $q-h$ singletons. This attains $2^{d+h}$. Equality follows whenever the recurrence reaches this value, in particular for $d\ge5$ or dyadic $k$.

To see the lower bound, pin a prefix occurring in $C$, leaving $i$ more vertices to reach object rank. At $i=0$ count $k$ rows. Otherwise consider nonadjacent pairs of used vertices outside the prefix. If some row misses both endpoints of a pair, pinning either endpoint gives disjoint counts of at least $A_{i-1}$. The missed row contributes one more if $i=1$. For $i\ge2$, by maximality it contains a blocker of each endpoint. Pin both blockers, padding to two vertices if they coincide. The resulting family avoids both endpoints and contributes at least $A_{i-2}$.

Otherwise each row chooses one endpoint of every conflict. Each nontrivial connected component of the conflict graph is bipartite. A row takes one whole shore per component and all isolated points. The shores have equal size, since switching from a smaller to a larger shore would exceed the size cap. Every independent choice of shores gives a full physical clique. With $b$ components of this kind there are $2^b$ choices, at least the number of surviving rows, which is at least $2^i k$ by [binary branching](docs/FACE-BRANCH.md#count). Thus $i+h\le b\le i+q$. Before saturation the first five recurrence terms end at $70k+29>32\cdot2^h$. Saturation persists. When the second argument strictly exceeds the ceiling, equality forces exactly $d+h$ nontrivial components and no unused common neighbors. [Proof](docs/FACE-CUBE.md#proof)

**Three thresholds.** For $k=3$ and every $q\ge2$, ordinary graphs have $\beta_0=3,\beta_1=7$ and $\beta_d=2^{d+2}$ for $d\ge2$. The complement of a seven-cycle joined to $q-2$ universal vertices attains seven. At $d=1$ requiring parts raises seven to eight. Indeed, six surviving rows would hit every conflict, forcing eight physical cliques. With seven rows and no extra births, each varying coordinate splits the rows three to four. Merge coordinates with identical minority supports. Between different classes all pairs involving a majority co-occur. Thus the rows are exactly the cliques, including the empty one, of the graph joining classes with intersecting minority supports. Each class belongs to three cliques and has degree at least two. At least three classes are necessary. Three already give a triangle and eight cliques, and more give at least nine by counting edges and singletons. For partite $p\ge3$, deleting opposite corners of a binary three-dimensional box and padding by singletons attains six. [Details](docs/FACE-CUBE.md#three)

[FaceCube](Lean/Incidence/FaceCube.lean) proves rounding by recursively splitting a family that hits every conflict. [FaceDyadic](Lean/Incidence/FaceDyadic.lean) proves the two-argument lower recurrence from a global promotion and its saturation by step five. The purely local version, the stronger rule for $h>q$, rigidity and matching constructions use written proofs. [Graph tests](scripts/check_face_cube.py)

<a name="kernel"></a>

## Stabilization for partite inputs

Fix $p,q,k$ and vary $d$ in $s$-partite inputs. Set $m=\lceil k^{1/q}\rceil$. After pinning $E$, a face is a partial assignment to $d+q$ coordinates avoiding forbidden patterns of width at most $p$. Conversely, omit every cross-part record containing any forbidden pattern. Every violation inside a face containing $E$ extends to a missing record there.

**A constant on just $q$ coordinates.** Minimize the number $c$ of maximal partial assignments over systems of this kind with $q$ coordinates and at most $m$ values per coordinate. Require a nonempty relation $R$ of feasible complete rows in which every occurring pattern on $j$ coordinates has at least $\lceil k/m^j\rceil$ extensions, including $j=0$. Thus $k\le c\le m^q$. Put

$$
 J=\max\{j:m^j<k\},\quad S=J+(p-1)(m^q-k),\quad
 H=\min\{i:(m+1)^ik\ge m^ic\}.
$$

Then $km^d\le\beta_d\le cm^d$ for all $d$, and **$\beta_d=cm^d$ if $c=k$ or $d\ge S+H-1$**. The upper bound adds $d$ independent coordinates of size $m$. Fixing $j$ original coordinates among $d$ pins leaves $j$ new coordinates free, enough to restore support $k$.

**Proof.** Suppose every active domain has size at most $m$ and $d\ge S$. Branch to depth $d$ on any remaining coordinate with $m$ choices. Such a coordinate exists by extending the prefix to $d$ pins and using $k>(m-1)^q$. At a leaf $D$, the remaining $q$ active domains have at most $m^q-k$ complete assignments incompatible with $D$. For each, select one missing record. It uses at most $p-1$ coordinates of $D$. Their union $Z$ has size at most $d-J$.

Project all active rows agreeing on $Z$ to the remaining $q$ coordinates. Each projection is compatible with $D$ by the selected records. For an occurring pattern of size $j\le J$, choose a preimage and retain its values on $d-j$ prefix coordinates including $Z$. Together with the pattern this fixes $d$ positions. At least $k$ rows agree, with at most $m^j$ preimages per projection. Larger patterns need just one extension. The projected family qualifies as $R$. Each leaf therefore costs at least $c$ maximal partial assignments. Restricting domains preserves the lower bound because two distinct restricted maximal assignments cannot extend to the same global one. Leaves disagree on a fixed coordinate.

An oversized domain instead gives $m+1$ disjoint subproblems at depth $d-1$. If $c>k$, iterate the alternative for at most $H$ steps. Early stops have enough depth for the argument above. At the last step basic branching yields $(m+1)^Hkm^{d-H}\ge cm^d$. [Proof](docs/FACE-KERNEL.md#pins)

**Closed forms.** Put $b=m-1$, let $a$ be the first index with $m^a b^{q-a}\ge k$, and set $t=q-a$, $z=\lceil k/m^a\rceil$. Then $c\ge m^az$ by branching on full domains for $a$ steps. Equality holds for $t\le p$ or $z=b^t$. Use $a$ free $m$-ary coordinates and delete $u=b^t-z$ rows from a box of side $b$ in dimension $t$. If $u>0$, minimality of $a$ gives $u<b^{t-1}$. Choose the holes on a zero-sum hyperplane modulo $b$. Every proper partial assignment extends. Fixing $j$ tail coordinates leaves $\ell=t-j\ge1$ free and loses at most $\min(u,b^{\ell-1})$ rows. The inequality $m^j(b^\ell-\min(u,b^{\ell-1}))\ge z$ is tightest at $u=b^{\ell-1}$ and follows from $(b+1)^j(b-1)\ge b^{j+1}-1$. In particular $p=2,q=3,k=28$ gives $\beta_d=28\cdot4^d$ at every depth. [Examples](docs/FACE-KERNEL.md#formula)

[FaceKernel](Lean/Incidence/FaceKernel.lean) verifies the pin bound, projection counting under the stated coding hypotheses, the hole inequality and the final recurrence arithmetic. The full section construction and physical realization are written proofs. [Exact small solver](scripts/check_face_kernel.py) · [Remaining questions](ATLAS.md#open)

<a name="rank-cap"></a>

## Projection, edit degree and bounded lists

A budget query outputs every distinct solution up to $K$ or an overflow flag if there are more. The budget is unary or polynomially bounded, with a separate result for fixed $K$. Circuits are logspace-uniform. The dynamic task compares explicit endpoint snapshots on the same vertex set and reports both directions. The bounds count input reading and do not require an old solution list.

**Static theorem.** For forbidden sets of rank at most fixed $r\ge2$, budgeted enumeration of maximal independent sets lies in $\mathrm{NC}^{2r-1}$. This includes mandatory vertices, minimal transversals by complementation, uniform hypercliques by forbidding missing records, and the joint difference after a single insertion. [Proof](docs/RANK-CAP.md#result)

Split the ground set in half and extend each target projection to a maximal face on its half. For each pair $A,B$ of such faces compute the maximal faces of their union. Fixing $J\subseteq B$, let $M_A(J)$ denote the maximal subsets of $A$ compatible with $J$. Every relevant forbidden set crosses the two sides, so these lists have rank at most $r-1$ after contraction. Each entry extends to a maximal face of the union with that same projection. All subdomain and conditional lists are therefore bounded by the final count.

Start with all $J$ of size at most $r-1$. To validate a proposed projection $X$, enumerate $Y\in M_B(X)$ and retain the pair exactly when $X\in M_A(Y)$. If $X\in M_A(J)$, extending $J$ inside $B$ guarantees at least one such pair. In each subsequent round try intersections of up to $r$ retained left projections. For a target $X\in M_A(J)$, partition $J$ into $r$ nearly equal blocks. Omit each block in turn and extend $X$ to a maximal left projection. Every excluded left vertex is blocked by a forbidden set using at most $r-1$ vertices of $J$. At least one omission preserves that obstruction. Thus the $r$ projections intersect in exactly $X$. Logarithmically many rounds suffice at each level of the balanced split tree. Each increase of rank adds two to the depth exponent, starting at three for graphs. [Join](docs/RANK-CAP.md#join) · [Lean](Lean/Enumeration/RankJoin.lean) · [Simulation](scripts/rank_cap.py)

**Counting theorem.** Let $P,Q$ be hereditary, with obstructions for $Q$ of size at most $r$. For $Q$-feasible $A$, let $M_m$ count the locally maximal $P$-faces in $A$ omitting at most $m$ points of $A$. With $L$ losses and $B$ births on $n$ vertices,

$$
M_m\le L+B^r+(n+1)^{r-1}(r-1)^m.
$$

Complete a local face $X$ globally in $P$. Its intersection with $A$ recovers $X$, so genuine losses account for at most $L$ candidates. For a common completion choose a minimal set $J$ of its exterior points making $X$ maximal in $A$ under $Q$. If $|J|\ge r$, omit one of $r$ distinct points at a time. All $r$ projections strictly extend $X$, hence extend to direct births, and the intersection lemma recovers $X$. Otherwise there are at most $(n+1)^{r-1}$ choices for $J$. Each residual obstruction in $A$ has at most $r-1$ points. Branch on one omitted point of an obstruction at most $m$ times. [Proof](docs/EDIT-DEGREE.md#charge) · [Lean classification and branching](Lean/Enumeration/RankCharge.lean)

**Dynamic consequence.** For fixed uniform rank $r\ge3$, mixed edits of bounded vertex degree have budget circuits in $\mathrm{NC}^{2r-1}$ and in AC⁰ for fixed budgets. Within a direct change, let $b$ be the number of missing opposite records. Greedily packing records at intersection-graph distance at least three yields an induced matching of size $m=\Omega(b)$ under the degree bound. Its union has $r^m$ local choices. The counting theorem implies $b=O(\log(n+D+2))$, where $D=L+B$. With $D\le K$ this allows polynomial tables of all possible deletions. For constant $K$, small moduli isolate the sparse edit positions and constant-depth tables count the occupied buckets. A separate [local list criterion](docs/EDIT-DEGREE.md#upper) covers dense edits and transfers the static delay question. [Fixed-budget proof](docs/EDIT-DEGREE.md#fixed) · [Tests](scripts/check_rank_cap.py)

**One exceptional vertex.** Insert one record per variable consisting of a common point and a private petal of size $r-1$. The only birth contains these points. The losses omit one value per petal. A clause vertex tests an omitted value through the presence of all other values. Unary restrictions retain precisely the two Boolean values. Thus $D=1+\#\mathrm{SAT}$, even with all old core, simplex and intersection-triangle labels frozen. Deciding overflow at $K=1$ is NP-complete and output-polynomial joint enumeration would imply P=NP. [Physical construction](docs/EDIT-DEGREE.md#star) · [Lean assignment correspondence](Lean/Enumeration/StarBatch.lean) · [Tests](scripts/check_star_batch.py)

**Constant budgets and known lists.** For any hereditary AC⁰ feasibility test, if there are at most $K$ maximal faces each can be isolated with at most $K-1$ mandatory points. Recover each by testing every single extension of that seed. At most $K$ further points can witness a missed solution. When a polynomial list is already known, a local move toward a missing face of greatest overlap exposes a seed with no known extension. If local moves can be generated in AC⁰, at most $K$ rounds recover all missing items or detect overflow. In the [extension theorem](#net-route), projections of local moves from direct changes already cover every region candidate extending to a common solution. Thus the ordinary, balanced and ordered models admit AC⁰ for fixed joint budgets, as do frequency intervals with fixed quota. [Proof](docs/KNOWN-GAP.md#apply) · [Lean](Lean/Enumeration/KnownGap.lean) · [Tests](scripts/check_constant_cap.py)

**Bounded local defects.** Under symmetric incompatibility, each vertex can impose a hereditary rule on at most $d$ incompatible neighbors, with fixed $d$. The incompatible neighbors of an added vertex and their own incompatible neighbors in the solution occupy at most $d^2$ old positions. Guessing those positions yields domains supporting every feasible extension, and the same domains generate all one-point local maxima. This gives polynomial joint delay and space for arbitrary batches, AC⁰ for fixed budgets and $\mathrm{NC}^{2d+3}$ for polynomial budgets. For k-plexes $d=k-1$. No minimum size or connectivity constraint is imposed. [Proof](docs/KNOWN-GAP.md#defect) · [Lean](Lean/Enumeration/DefectRegion.lean) · [Tests](scripts/check_defect_delta.py)

The structural lemmas are formalized. Uniform circuit construction, asymptotic counts, and the physical SAT and freezing reductions use mathematical arguments. The [related papers](docs/REFERENCES.md#enumeration-work) concern incremental generation and static k-plex enumeration.

<a name="net-route"></a>

## From extension arcs to joint enumeration and parallel output budgets

**Theorem.** Compare explicit snapshots on a common ground set. List the symmetric difference of the two families of inclusion-maximal faces, with direction and without repetitions. Allow arbitrary output order. No previous solution list is supplied. The following bounds include reading the input, reporting the first item and detecting exhaustion. The parallel task returns all $D$ changes if $D\le K$, otherwise an overflow flag. The budget $K$ is unary or bounded by a fixed polynomial. No promise is made about $D$.

| Face family | Sequential delay and space | Logspace-uniform circuits |
|---|---|---|
| Ordinary cliques including mutual-arc and cross-part projections | Polynomial, joint | NC³ |
| Balanced signed cliques | Polynomial, joint | NC³ |
| Induced transitive tournaments | Polynomial, joint | NC⁴ |
| Vertex-and-time maximal cliques with a frequency quota in every window | Polynomial, joint | NC³ |
| Closed bicliques including empty shores | Polynomial even on either side separately | NC² |

**Extension criterion.** Assume hereditary feasibility, polynomial tests and polynomially enumerable minimal obstructions. Require that both families support the following operations. First, generate the at most $h(n)$ inclusion-maximal subsets of a feasible set plus one point in polynomial time. Second, for every minimal $P$-obstruction $F$ feasible in $Q$ and $x\in F$, cover the $Q$-faces containing $F-\{x\}$ that can add $x$ by polynomially many regions $E\subseteq C\subseteq Y\subseteq V\setminus\{x\}$, with $F-\{x\}\subseteq E$ and $x\notin Y$. Every feasible $Q$-face in the region must admit $x$. Compute this cover in polynomial time. For the first three rows $h(n)=n+2$ suffices. A neighborhood, a mandatory vertex fixing relative signs, or a guessed predecessor of $x$ supplies the region. [Proof](docs/NET-ROUTE.md#criterion) · [Lean](Lean/Enumeration/NetRegion.lean)

**The accounting argument.** First search both sides for direct changes, maximal on one side and infeasible on the other. Use each opposite obstruction as a mandatory seed. Next, in each region, enumerate locally maximal $P$-faces $C$ containing $E$. Complete each to a globally maximal $P$-face $U$ by a fixed greedy order. Every indirect change occurs as its own candidate. Deduplicate by replaying earlier tasks on $U\cap Y$, the only possible preimage.

If $U$ is also maximal in $Q$, extend $C+x$ to a direct $Q$ change. Walk toward $U$ by adding a missing vertex, keeping the current intersection with $U$, taking a locally maximal face and completing globally in $Q$. The intersection strictly grows. At the first $P$-feasible completion, the predecessor is still a direct change and the intermediate locally maximal face intersects $Y$ in exactly $C$. Hence each previously reported opposite direct change accounts for at most $nh(n)$ such candidates per region. With $d$ direct and $e$ region tasks, the first $t$ candidate steps have already produced at least $t/(d+(1+nh(n))e)$ distinct answers whenever there is a task. [Geometric amortization](docs/NET.md#scheduler) converts this to polynomial delay and space. [Proof](docs/NET-ROUTE.md#walk) · [Lean](Lean/Enumeration/NetRoute.lean)

**Intervals.** Compress both histories together at window boundary events. Require pairs blocking extension at either available endpoint. A direct change on an intersection graph stretches uniquely to a genuine opposite output, preserving the accounting bound. A solution that loses only its exact time span belongs to its unique longer direct counterpart. [Proof](docs/NET-ROUTE.md#time) · [Lean](Lean/Enumeration/NetSpan.lean)

**Parallelization.** Cap each direct task at $K$ and each region at $(1+nh(n))K$. Filter the region candidates themselves for global maximality and indirect change. The circuit never needs a greedy completion. A restricted domain has at most as many maximal solutions as the full task, by intersection with a completion. Thus static subproblems can use the same cap. Doubling intersections of rows gives a closed-biclique table in NC². Merging pairs of child cliques with these tables over a balanced tree gives NC³. Two transitive chains require an additional logarithmic number of rectangle rounds. Guessing a selected pivot forces all cross arcs from the earlier side to the later side. This reduces each merge at that pivot to a closed-biclique table. [Circuit construction](docs/NET-CAP.md) · [Lean pivot](Lean/Enumeration/NetMerge.lean) · [Sequential simulation](scripts/net_cap.py)

**Hypergraph separation.** For every fixed uniform rank $r\ge3$, deciding $D>1$ is NP-complete. Hardness holds with only insertions sharing $r-2$ points and otherwise disjoint, one birth and all old Core, simplex and intersection-triangle labels frozen. Take the common points and a complementary literal pair per variable. Insert the common points together with each pair. A shield excludes its matching common point. A clause vertex excludes every satisfying literal and every complete complementary pair. Materialize all final $r$-sets avoiding these conflicts. The common points and all literals form the only birth. Each lost face must lie inside it, contain every common point to block the shields, and select exactly one literal per variable. Blocking all clause vertices is exactly satisfaction. Loss counting is parsimoniously #P-complete. Even joint output-polynomial total time would imply P=NP by truncating at the one-output time bound. [Construction](docs/SUN-BATCH.md#sat) · [Freezing](docs/SUN-BATCH.md#freeze) · [Lean correspondence](Lean/Enumeration/SunBatch.lean)

When the edits are covered by logarithmically many $(r-1)$-faces the joint polynomial-delay question is equivalent to static transversal enumeration at rank at most $r$. The rank-three single-record question stays open. [Proof](docs/SUN-BATCH.md#cover)

The Lean links certify the indicated structural lemmas. The physical encodings, resource bounds and circuit uniformity use mathematical proofs. [Enumeration checks](scripts/check_net_route.py) · [Uniform instances](scripts/check_sun_batch.py) · [Related enumeration work](docs/ENUMERATION.md#delay)

<a name="slide"></a>

## One event per tick, two independent peeling problems

Every integer time, including the initial window, carries one undirected event. Advance the same width $W$ by one tick each step. Compare only events present in both snapshots. The time stamp identifies an event, so two records on the same pair are distinct. [Definitions](docs/SLIDE.md#result)

**Fixed radius.** At radius $d$, encode a candidate solution by its membership bits. Checking one bit uses at most $2d+1$ consecutive positions. Every segment records feasible pairs of $2d$-bit boundary states. For each pair there is a greatest feasible output string, since feasible traces are closed under union. When joining two segments, take the bitwise union of all feasible middle states. The two child strings at this state concatenate to the greatest parent string. A pair of child equivalence classes identifies the parent string exactly. [Proof](docs/SLIDE.md#band) · [Lean](Lean/Incidence/BandPeel.lean)

Two adjacent windows share a long interval with identical tests. Compare their greatest strings by using the **same** interval table in both contexts, then check the explicit boundary bits. Incrementally building suffixes of the last completed block gives worst-case $2^{O(d)}$ time per slide and $W2^{O(d)}$ space and preprocessing. For fixed $d$ all levels at this radius admit NC¹ circuits and worst-case constant time for the change flag. A tree supports reporting $h$ changes in $2^{O(d)}(1+h)\log(2W)$ time. [Algorithm](docs/SLIDE.md#queue) · [Tests](scripts/check_band_peel.py)

**Growing radius.** Set $D=W/6$ and hold the aggregate graph and hence its maximal cliques fixed. Only one threshold at radius $D$ can change on survivors. For every fixed target below, the indicated completeness applies to static membership and the one-step target change flag.

| Target | Complexity | Independent observable |
|---|---|---|
| [Event Core 2](docs/SLIDE-CORE.md#two) | NL-complete | Every Truss label is zero |
| [Event Core $k\ge3$](docs/SLIDE-CORE.md#gate) | P-complete | Every Truss label is zero |
| [Event Truss $k\ge2$](docs/SLIDE.md#clock) | P-complete | [Every surviving Core label is fixed](docs/SLIDE.md#core) |

For Truss, the expiring event and either possible arrival have identical multisets of triangle spans. For Core, a private block switches on exactly one radius above the target. Under OMv even amortized $O(N^{1/2-\varepsilon})$ updates on completely frozen histories are excluded for a deterministic exact word RAM with polynomial preprocessing. [Truss reduction](docs/SLIDE.md#cost) · [Core reduction](docs/SLIDE-CORE.md#cost) · [Lean clock and local tests](Lean/Temporal/SlideClock.lean) · [Core tests](scripts/check_slide_core.py) · [Truss tests](scripts/check_slide.py)

<a name="batch-cap"></a>

## A batch of sign flips can use unchanged witnesses

**Incidence theorem.** For mixed insertions and deletions of witnesses on fixed objects, checking feasibility of all old layers only requires retesting the minimum-level members of lost witnesses at their own old levels. To exclude all gains, it suffices that each fresh witness has a member whose old level reaches its new raw support. This test is also necessary if each fresh witness has some member meeting its new raw bound on at least one side. The certifying object and level can vary by witness. Linear work on explicit incidence tables, uniform TC⁰ in parallel. [Proof](docs/BATCH-CAP.md#test) · [Lean](Lean/Incidence/BatchCap.lean)

**Signed application.** Preserve the raw balanced triangle count of each of $t$ simultaneously flipped edges. Exactly one maximal balanced clique disappears and one appears. Supply the correct old decomposition. For fixed $k\ge2$, detecting any change in the $k$-layer is in AC⁰ through $t=k$ and P-complete at $k+1$. If every flipped edge with changed witnesses has raw support at most $k$, the two thresholds move to $k+1$ and $k+2$. For the full decomposition the flag is in TC⁰ through two flips and P-complete at three. [Statements](docs/BATCH-CAP.md#result) · [Upper bound](docs/BATCH-CAP.md#upper) · [Tighter case](docs/BATCH-CAP.md#spare)

All changed triangles on the new side lie in its unique new maximal clique. A flipped edge outside that clique has only unchanged balanced triangles. Each such triangle consumes another flipped edge. At most $t-1$ can help. The lower bounds place these unchanged triangles in a balanced clique whose incident signs change together. [First construction](docs/BATCH-CAP.md#star) · [Raw cap construction](docs/BATCH-CAP.md#tight) · [Online consequence and scope](docs/BATCH-CAP.md#cost) · [Tests](scripts/check_batch_cap.py)

<a name="exchange"></a>

## One changed object, three different thresholds

**Model.** Only witnesses containing one persistent object $z$ can change. Each witness counts once for each incident object and needs every incident object alive. The raw count at $z$ is $r$ on both sides. A level is the largest feasible support threshold. In signed graphs $D$ counts lost plus born maximal balanced cliques. Fix $k\ge2$ and test for any change, including at $z$. [Definitions and theorem](docs/EXCHANGE.md#result)

| Input and question | Easy range | P-complete instances |
|---|---|---|
| Sign flip, full decomposition, correct old table | $D\le3$ in TC⁰, AC⁰ for fixed $r$ | [$D=4$, $r=k$](docs/EXCHANGE.md#signed) |
| Sign flip, full decomposition, graph only | $D\le2$ frozen | [$D=3$, $r=k$](docs/EXCHANGE.md#probe) |
| Sign flip, threshold $k$, correct old table | $D\le2$ frozen, $r<k$ frozen, $D\le3$ easy if $r=k$ | [$D=3$ for every fixed $r>k$](docs/EXCHANGE.md#three), $D=4$ for $r=k$ |
| Retime one event, full table supplied | No exchange at any radius freezes everything | [One witness replaced at radius 3 only](docs/EXCHANGE.md#time), $r=k$ there |

**Why a single layer can certify the whole table.** If $z$ survives at level $r$ on either side, equality at all levels is equivalent to finding $z$ in the old $r$-layer and verifying that layer in the edited graph. All old and new witnesses at $z$ must then lie inside this layer, using the entire raw budget. For every lower level the union of the two solutions is feasible on both sides. Higher levels cannot use $z$. With $D\le3$ at least one side has just one maximal balanced clique through the pivot when it has common neighbors. This clique contains all effective neighbors on that side and certifies the hypothesis. [Proof](docs/EXCHANGE.md#test) · [Lean](Lean/Incidence/Exchange.lean)

**Why the three questions differ.** Start with a feedback circuit whose root is required by every source object. Each bit has two literal gates. A real edit exchanges which gate may use the last unit of support. Whenever the bit flips, some stationary label changes exactly when the old or new root is true. One sign flip selects a balanced triangle. One retiming exchanges spans 3 and 4. The same circuit also gives P-complete static membership of a designated stationary edge. [Physical graph](docs/EXCHANGE.md#host) · [Lean interface](Lean/Incidence/LiteralSwitch.lean)

- With $r=k$, two maximal cliques on each side suffice to hide the feedback even when every old label is supplied. One clique holds $k-1$ permanent support units and the other carries the computation.
- With one old clique holding $k$ units and two new cliques holding $k-1$ units plus a test edge, equality reads the **old** membership of that edge. Computing this bit from the graph is already P-complete.
- With $r>k$, one old clique guarantees $r$ and a new protected clique guarantees $r-1$. The pivot always drops. A second new clique still controls a circuit at level $k$, where the pivot survives on both sides.

**Dynamic consequences.** The four-clique-change and retiming reductions give conditional square-root update barriers under OMv even charging only histories with all labels frozen. A single fixed-duration slide and an online FIFO queue of records have separate guarantees. The latter compares survivors and may change the projection graph. [Costs and scope](docs/EXCHANGE.md#cost) · [Audit limits](docs/EXCHANGE.md#audit) · [Physical tests](scripts/check_exchange.py)

<a name="quota"></a>

## Arbitrary positive quotas on a single incidence graph

Fix $2\le e\le r$, $s=r+h<p$, $h\ge1$. In a $p$-partite $e$-uniform input require each surviving $r$-face to have at least $t_J>0$ distinct active $s$-faces for **each set** $J$ of $h$ missing colors. All $r$-subsets of each witness must survive. Insert one record with color set $U$ and zero maximal face losses. Count all maximal births. Let $a=r-e$, $q=p-e$, $d$ be the largest quota on an entirely exterior group, $k$ the largest overall, and $c$ the number of endpoint colors common to all groups with quota above one. Set $c=e$ if all quotas are one. [Full statement](docs/QUOTA.md#result)

| Input condition | First new survivor $\beta$ | First old promotion $\alpha$ | Global flag reduction budget $\gamma$ |
|---|---|---|---|
| Full births allowed, $d=1$ | 1 | $a+2$ if $c=e$ and $k\le e$, otherwise 1 | $a+2$ if $k\le c+1$, otherwise 1 |
| Full births allowed, $d>1$ | First viable link | $\beta$ | First deficit |
| Full births forbidden | First viable short link | $\beta$ | First deficit in a short link |

**Two peeling passes.** Use the cone consisting of the new facets and all their subfaces. First exempt old objects. The new survivors are exactly the solution on the record's link at ranks $(a,a+h)$. Mark all old objects in candidate new witnesses as ports. Then pin just these ports, peel the entire cone and check every port quota. If all pass, the ports certify themselves in every host. The global flag is precisely a missing old port bit. If a port fails, even external support at every port cannot increase its internal count beyond that of the pinned solution. In the last two rows private replacements cannot contribute. A feedback wire can therefore supply the final missing unit while an edit supplies a different essential unit, even in the same quota. [Proof](docs/QUOTA.md#test) · [Wiring](docs/QUOTA.md#feedback) · [Lean boundary](Lean/Incidence/KeyedDeficit.lean) · [Lean cone](Lean/Multipartite/QuotaCone.lean)

**Why $c$ matters.** Zero losses guarantee an individual same-color replacement for every endpoint of a full birth. The original and the $c$ replacements have distinct extensions for every high request. Before insertion the $e$ replacements suffice if every high request includes all endpoints and none needs more than $e$ credits. Private replacements outside the common colors can be eliminated by a high request omitting their color. [Proof](docs/QUOTA.md#common) · [Lean bundle and counting lemmas](Lean/Multipartite/QuotaBlock.lean)

**Consequences.** Below $\gamma$ the global flag with correct target bits is in uniform AC⁰. At $\gamma$ static membership and one-step designated and global promotion are P-complete. The latter reductions can supply all positive old tables at the same ranks and preserve every other positive profile, even on yes instances. Uniform NC decomposition would imply P = NC. Under OMv the amortized square-root barrier holds even with supplied births and timing restricted to histories with all those old profiles frozen. The reduction also preserves every scalar level with witness rank below the number of parts, and all scalar levels when full births are forbidden. [Isolation](docs/QUOTA.md#isolate) · [Costs and sources](docs/QUOTA.md#cost) · [Audit scope](docs/QUOTA.md#audit)

**One expensive group.** Let $a=1$ and raise just one exterior group to $d\ge2$. All models have $\alpha=\beta=d$. Ordinary, balanced and simultaneous cliques have $\gamma=2d$ for $h=1,2$, dropping to $d+1$ for $h\ge3$. Transitive tournaments and $e\ge3$ inputs have $\gamma=d+1$ for every gap. A single additional short facet can join two partial assignments once at least three colors are requested. For smaller gaps the directed or higher-arity model can forbid a triple. [Proof](docs/QUOTA-COUNT.md#jump)

**No full birth.** At $a=0$ minimize the sum of nonnegative omission counts $m_i$ subject to $\sum_{i\notin J}m_i\ge t_J$ for every exterior group. This is the common value of all three budgets. For constant exterior quota $d$ it equals $d+h\lceil d/(q-h)\rceil$. More generally, for any rank and multiplicatively separable exterior quotas the budgets coincide and strictly increase with $a$ for fixed exterior data. The same strict step holds when the union of all elevated exterior groups has size at most $a+1+h$. A plain star projection can merge keys. Among colors missed by at least one facet, maximize the active population divided by the color weight, take a least-used vertex of that color and duplicate it to the population size. The copies compensate for the erased coordinate, while the facet count strictly decreases. [Proof](docs/QUOTA-COUNT.md#star) · [Lean multiplicity bound](Lean/Incidence/QuotaTransfer.lean) · [Finite solver](scripts/check_quota_cone.py)

**When $e>r$** no object is new. A single short birth suffices for P-complete promotion for $s<p$, except the three-part unit vertex core in NL. In three parts any raised vertex quota permits a two-input rule. The vertex reduction only needs the target table. [Proof](docs/QUOTA.md#vertex)

<a name="gap"></a>

## Unit support for every missing color set

Fix $1\le r<s=r+h\le p$ and $2\le e\le s$. In a $p$-partite $e$-uniform input, a face is a rainbow set with every $e$-subset recorded. For every set of $h$ missing colors, each surviving $r$-face must extend by exactly those colors to an $s$-face whose every $r$-subset survives. Take the greatest such family. Count all maximal face births from inserting one record, with zero losses.

**The first old promotion.** At $s=p$ membership is full-transversal coverage in uniform AC⁰ and old bits freeze. At $s<p$ the sharp budget is $b=\max(1,r-e+2)$. Below it, every old bit freezes and a new face survives exactly when covered by a full birth. Given initial bits this gives uniform AC⁰ for a low-budget history, or O(1) per update with supplied births. At $b$, static membership and one-step designated and global promotion are P-complete, even with correct old target bits and the birth list for the update. Uniform NC decomposition would imply P = NC. The single exception is $r=1,e=s=2,p=3$, where all three problems are NL-complete and in NC². [Model and proof](docs/GAP.md#result)

**Why the budget is independent of the gap.** Put $a=r-e\ge0$. A gain needs an active new witness outside every full facet. If there are at most $a$ full births and at most $a+h$ births in total, keep one short facet covering this witness aside. Select all full births and as many others as possible up to $a$. Inside the witness choose an object containing the edit and one point escaping each selected facet that misses the witness. Request a missing color from each unselected facet. The resulting witness lies in strictly fewer facets and still escapes all full ones. Descent is impossible. Thus at equality for $h\ge2$ there is exactly one short and $a+1$ full births. [Proof](docs/GAP.md#cover) · [Lean](Lean/Multipartite/PartGap.lean)

**How to attain it.** Start with a short witness and an old interface missing one endpoint and $h-1$ extra colors. Complete one full branch for each of $a+1$ interface points outside the edit, omitting that point. These cover all new objects while missing the interface. If $e>r$ a single short witness suffices. Route two outstanding demands through a moving sequence of faces, changing one point per step. The two missing routing colors follow a nonbacktracking walk on at least four colors. Vertex objects use separate rules. With three parts and ordinary edges, cyclic orientation gives precisely the directed in/out $(1,1)$ core. With four parts two independent input tests implement conjunction. [Switch](docs/GAP.md#switch) · [Routing](docs/GAP.md#wire) · [Vertex proof](docs/GAP.md#core) · [Lean for the logical tests](Lean/Multipartite/GapCore.lean)

**Isolation.** The same hard update can preserve every scalar old level at every rank pair $(i,j)$ with $j\ge e$. For $e\le r$ it can also preserve every positive demand profile with $j<p$ except the chosen unit test. At $j=p$, raising only the demand indexed by the complement of an object's colors reads its raw full-extension count. Any full birth is therefore visible at every object rank. [Proof](docs/GAP.md#freeze) · [Lean for the readout and exclusion lemmas](Lean/Multipartite/GapQuota.lean)

**Freezing full extensions.** For $e\le r$, forbid all full births. In the link of the edited record take the same unit test with object rank $a$ and gap $h$, including the empty object for $a=0$. The minimum number of facets in a realizable link with a survivor and no full facet is the exact new budget for survival, promotion and hardness. Restricting to the star of an active vertex drops the object rank and strictly reduces the facet count when some facet misses its color. Hence at the minimum, the $(a+1)$-subsets of active witnesses must fail some demand at the next rank. That missing support connects to the circuit. [Finite optimization](docs/GAP-SHORT.md#result) · [Lean](Lean/Multipartite/GapStar.lean) · [Realization](docs/GAP-SHORT.md#host)

**Graph types diverge.** Set $q=p-e,a=1,h=q-2$. For $q\ge6$, transitive tournaments need exactly $2q$ births. Ordinary, balanced and simultaneous cliques need strictly more, at least $3q-2\lfloor\log_2(3q)\rfloor-1$. With $3\le e<q$ the answer is $2q$, and with $e\ge q$ it is $q$. A parity cycle creates two solutions per omitted color. A directed triangle can forbid alternating triples. Pair constraints alone force additional maximal solutions. [Proof and small cases](docs/GAP-SHORT.md#cycle) · [Solver](scripts/check_gap_budget.py)

**Online.** In each hard case, under OMv there is no deterministic exact word-RAM algorithm with polynomial preprocessing reporting the target flag in amortized $O(N^{1/2-\varepsilon})$ time, even with supplied births and timing only on target-frozen histories. The same update bound together with one final $O(N^{1-\varepsilon})$ root query is excluded. $N$ counts vertices and input records. [Reduction and sources](docs/GAP.md#cost) · [Formalization limits](docs/GAP.md#audit)

<a name="part-link"></a>

## When does an old table suffice?

**A theorem for keyed incidence graphs.** Suppose an insertion preserves old rules and their dependencies, and every rule for a new object is new. Exempt old objects from their tests and peel the new objects. For every new rule of an existing recipient and applicable demand whose dependencies pass this upper test, collect its old recipient and old prerequisites. If any old object gains membership, one of the collected objects does. If all collected objects are guaranteed to survive after the edit, the flag is exactly a missing old bit among them. The upper test then recovers every new bit too. Restrict the post-edit solution to old objects to prove the first statement, and adjoin all upper-test survivors to prove the second. This works with duplicate keys. [Proof](docs/KEYED.md#port) · [Lean](Lean/Incidence/KeyedPort.lean)

**Application to higher ranks.** Fix $p\ge r+2$, $r\ge3$, and a positive profile $t$. Keep the greatest set of $r$-cliques admitting, in each missing part $i$, at least $t_i$ extension vertices whose resulting clique has every $r$-subset alive. Insert $xy$ with endpoint demands $k\ge l$. The budget bounds maximal clique births, including short cliques, with zero losses. Write $\beta$ for first possible survival of a new object and $\alpha$ for first possible promotion of an old one. The finite test below gives $\gamma$. With a correct old membership table, the global promotion flag is in uniform AC⁰ below $\gamma$ and P-complete at $\gamma$. [Statement](docs/PART-LINK.md#result)

| Demands outside the endpoints | Endpoints | $(\beta,\alpha,\gamma)$ |
|---|---|---|
| All one | $(1,1)$ | $(1,r,r)$ |
| All one | $(2,1)$ | $(1,1,r)$ |
| All one | Other | $(1,1,1)$ |
| Some above one | $(1,1)$ | $(\beta,\beta,\text{first deficit})$ |
| Some above one | Other | $(\beta,\beta,\beta)$ |

**Finite test.** Each maximal clique of the common neighborhood gives one birth. Peel its $(r-2)$-cliques using exterior demands to obtain $H$. Let $W$ consist of $(r-1)$-cliques all of whose codimension-one faces are in $H$. Among $r$-cliques whose codimension-one faces lie in $W$, peel using exterior demands to get $Q$. Minimize the birth count subject to nonempty $H$ for $\beta$. A deficit means some $M$ in $W$ has fewer than $t_i$ extensions in $Q$ in a missing exterior part $i$. With unit endpoint demands and no deficit, take all $xyH,xW,yW,Q$ together. They support each other and contain every candidate old recipient. At fixed budget the common neighborhood has bounded size. [Proof](docs/PART-LINK.md#test) · [Lean specialization](Lean/Multipartite/PartLink.lean)

**Extremal structure.** Put $m=r-1$. The product $P$ of the largest $m$ exterior demands equals $\beta$ exactly when at most $m$ exterior demands exceed one. At equality the entire common neighborhood must be complete multipartite with sizes given by the demands. An extra active point in a selected part $i$ costs at least $P/t_i$ more births. With at most $m$ births every member of $W$ extends to a full transversal. For a finite search bound, glue one complete exterior box of the required sizes on each codimension-one face of an $m$-clique. The clique has no extensions and the budget is one plus $m$ times the product of all exterior demands. [Proof](docs/PART-LINK.md#rigid) · [Lean](Lean/Multipartite/PartRigid.lean) · [Examples](docs/PART-LINK.md#examples) · [Solver](scripts/check_part_link.py)

**Hard side.** Leave one old arm $yM$ unprotected. Reserve one endpoint support for $x$ and one deficient exterior support for a feedback circuit. Lift the triangle wiring by the shared clique $M-h$ for a chosen $h$ in $M$. Guard the old faces of each strictly higher profile's standalone post-edit solution in advance. This freezes all other positive profiles at the same rank, including on yes instances. At $\gamma$, static membership and one-step designated or global promotion are P-complete even with all old positive tables for the update. Uniform NC decomposition would give P = NC. Under OMv the flag rules out amortized $O(N^{1/2-\varepsilon})$ updates even with supplied births and timing only on fully frozen histories. Below $\gamma$, on target-frozen histories the target flag takes O(1) with supplied facets or amortized $O(\sqrt N)$ with raw edges. [Wiring](docs/PART-LINK.md#host) · [Isolation](docs/PART-LINK.md#isolate) · [Costs](docs/PART-LINK.md#cost) · [Scope of formal verification](docs/PART-LINK.md#audit)

**Transfer with arbitrary signs or multiple timestamps.** It suffices that the faces containing the inserted pair reduce to cliques of one graph on compatible common neighbors. For balanced cliques, the signs incident to one endpoint determine all vertex labels up to a global flip. For simultaneous cliques with at most one record per pair, the insertion fixes the timestamp. Both models inherit the same three budgets, counting extensions by missing part. For transitive tournaments in arbitrary orientations, split common neighbors into three ordered intervals around the new arc. Cycles within one interval still matter. The same classification uses minima over oriented links with transitive faces, so numerical equality with the undirected minima is not assumed. [Transfer proof](docs/PART-LINK.md#transfer) · [Lean for signs and time](Lean/Incidence/LocalFlag.lean) · [Tests](scripts/check_local_flag.py)

**An unbounded gap between graph types.** For $p=5,r=3$, endpoint demands $(1,1)$ and exterior demands $(1,d,1)$ with $d\ge2$, both first-survival and first-promotion budgets equal $d$. The global flag threshold is $2d$ for ordinary, balanced or simultaneous cliques, but $d+1$ for transitive tournaments. At $d$ births each low-demand survivor must occur in every facet. At $d+1$ make one of the $d$ triangles through the same low-demand pair cyclic. It contributes two maximal arcs and leaves one missing support. [Proof and directed search](docs/PART-LINK.md#gap)

<a name="isolation"></a>

## One hard coordinate among frozen ranks

Take simple $p$-uniform inputs with clique number at most $s$, optionally restricted to $s$ parts. Write $(i,j)$ for the level of an $i$-face under joint support by $j$-faces. Consider all $p\le j\le s$, $1\le i<j$. A single $p$-edge is inserted. All parameters are fixed.

**Choose any target $(r,s)$, including vertices.** For support $k\ge2$ the [local minimum](#branch) still governs the first promotion without a partition. At that minimum, with zero losses, static membership, a designated old promotion and the global promotion flag are P-complete. The same conditional OMv bounds hold on histories with all old target labels frozen. The exception is the ordinary 2-core, where one birth can change membership but the [problem is L-complete](docs/BIPARTITE.md#low) and admits polylogarithmic updates. [Full statement](docs/RANK-ISOLATION.md#theorem)

**Isolation.** For every fixed $k\ge2$ and every rank gap, all other coordinates can have every old label frozen even on positive instances. For example, in a tripartite graph with one new maximal triangle and no losses, the ordinary core and edge truss can both freeze while detecting a vertex entering triangle support two is P-complete. [Vertex and higher-rank constructions](docs/RANK-ISOLATION.md#host) · [Proof of isolation](docs/RANK-ISOLATION.md#freeze)

**Minimum growth at every rank.** For $p\le r$, set $b=p-1$ without a partition and $b=1$ with the partite restriction. Write $r+1-p=ub+a$, $0\le a<b$. At support two the minimum birth count is $(b+1)^u(a+1)$. Put $F_c(x)=(1+x)^{c+1}-x^{c+1}$. The minimum number of all new $(p+j)$-faces equals the coefficient of $x^j$ in

$$(1+x)^{s-r-1}F_b(x)^u F_a(x).$$

One construction attains all coefficients at once and realizes the hardness results. The proof adapts a missing-face argument of [Goff, Klee and Novik, Theorem 3.1](https://arxiv.org/pdf/0907.1669#page=5) to a family of surviving witnesses in an ambient complex. It requires no homology hypothesis. At $k=3,r=p+1,s=r+2$, the new unrestricted cases give **4** births for $p\ge4$ and **5** for $p=3$, alongside the earlier **6, 7, 8** examples. [Proof and comparison](docs/RANK-ISOLATION.md#profile)

[FaceShadow](Lean/Incidence/FaceShadow.lean) proves filtering and the interface from inclusion minimality. [FaceProduct](Lean/Incidence/FaceProduct.lean) proves the unrestricted leading coefficient lower bound. [FaceGuard](Lean/Incidence/FaceGuard.lean) proves the triangle correspondence and freezing under a witness elimination order and endpoint protection. Other coefficients, matching hosts, the physical protection construction, and complexity bounds are paper proofs. [Rank tests](scripts/check_face_shadow.py) · [All five interfaces](scripts/check_face_port.py)

<a name="copies"></a>

## Strict growth and shared replacements

Fix the input class, $p,s$ and $k\ge2$. Write $\beta_r$ for the minimum number of maximal births allowing a nonempty family of new $s$-faces that supports all its $r$-subfaces containing the inserted record $E$ at level $k$. For $p\le r<i<s$,

$$\beta_i\ge\left\lceil\frac{s-p+1}{s-p}\,\beta_r\right\rceil>\beta_r.$$

**Why the threshold drops at a minimum site.** If a family is feasible at rank $i$ and level $k$, it is feasible at $r$ by enlarging subfaces within a witness. At a minimal rank-$r$ site the exchange lemma would then supply an old $r$-face $T$ containing all but one point of $E$, with between one and $k-1$ extensions in that family. Enlarge $T\cup E$ to an $i$-face in one extension. Its $k$ extensions all contain $T$, a contradiction. For the quantitative bound, each exterior point used by a surviving witness at rank $i$ yields a feasible rank-$r$ site by filtering on that point together with $E$. Count the incidences of at least $s-p+1$ such points with maximal births. [Detailed proof](docs/FACE-COPIES.md#drop)

**How the construction works.** Filter the minimum site on $E$, so every top face contains $E$. Make $m=\max(p,k-1)$ copies of its post-edit records, replacing one point of $E$ by a fresh point per copy and covering every point of $E$. All copies are present initially. Only the original $E$ is inserted. No clique of size at least $p$ can mix two replacements or use one with its original. Every possible lost facet already extends in a copy. Both the new faces and maximal births are preserved. [Physical proof](docs/FACE-COPIES.md#physical)

For a family $H$ of original top faces, let $d_H(X)$ count its members containing $X$. At level $t$ and rank $i$, the active witnesses at the isolated site are exactly all available realizations of the largest $H$ satisfying the following test for every $i$-subface $X$ of its members. Use $b=0$ before insertion and $b=1$ afterwards.

| Subface | Required support | Reason |
|---|---|---|
| $X$ meets $E$ | $d_H(X)\ge t$ | In any active copy through the projected subface, exchange one anchor for the replaced point. The incidence column stays identical. Supports for that private point must be distinct within one copy. With only original witnesses the count holds directly. |
| $X$ misses $E$ | $(m+b)d_H(X)\ge t$ | The very same subface appears in every realization. |

Conversely, take all available realizations of any family passing both tests. The first row is satisfied within each copy and the second across copies. For $i>r$ the first row already rules out any nonempty family at $t\ge k$ by the threshold drop. Below $k$ the second row holds automatically. Every old subface of an active new witness omits an anchor, so it already survives in the copy replacing that anchor. [Exact correspondence](docs/FACE-COPIES.md#compression)

**Preserving the target.** The rest of the host meets the site in at most $r$ points per attachment. It cannot supply a private subface at target rank. Hence every active copy at level $k$ projects into the greatest locally feasible rank-$r$ family. Since $T$ meets $E$, the same exchange would require at least $k$ distinct extensions of $T$ in that family. Thus copies cannot support $T$ at level $k$. The original logical connection still determines its promotion. Lower coordinates use the earlier descending protection order. [Connection proof](docs/FACE-COPIES.md#port) · [Which graph models preserve every scalar coordinate](docs/FACE-COPIES.md#transfer)

[FaceCopies](Lean/Incidence/FaceCopies.lean) proves the threshold drop, both directions of the support test and port exclusion. [FaceReplica](Lean/Incidence/FaceReplica.lean) proves clique classification, exact births, zero losses and local freezing from actual records. The numerical budget comparison and the global reduction remain paper proofs. [Independent tests](scripts/check_face_copies.py) compare physical and compressed peeling, reproduce failures of two weaker constructions, and exercise both states of a wired site.

<a name="branch"></a>

## When does the first possible promotion already encode computation?

Fix $2\le r<s$, $2\le p\le s$ and support $k\ge2$. Insert a $p$-edge $E$ in an $s$-partite uniform hypergraph, or an ordinary edge in a graph with clique number at most $s$. Count every new maximal clique. A witness is an $s$-clique supporting all its $r$-subsets together.

**Local optimization.** Take the new witnesses and peel only on $r$-faces containing $E$. Minimize births subject to a nonempty remainder. This minimum $\beta$ is computable by a [finite search](docs/FACE-BRANCH.md#local). Below it no old level-$k$ membership changes, even allowing losses. At it, with zero losses and all old labels supplied, detecting any promotion and querying a designated old object are P-complete. Static membership is P-complete too. Even supplying the new cliques leaves the [conditional online barrier](docs/FACE-BRANCH.md#cost) on histories with every old label frozen.

**Why the same threshold?** Every promotion needs a surviving new witness. In a minimum solution, restricting to the witnesses using a varying point must break local support, since retaining all facets through that point would otherwise lower the cost. Exchanging that point for an edited endpoint gives an old object receiving between one and $k-1$ local witnesses. One additional witness connects this object to a [logical row](docs/FACE-BRANCH.md#host) for $k\ge3$. At support two a direct product suffices. For $p>r$ one birth suffices.

**Values.** Put $q=s-r$ and assume $p\le r$. In the partite case $km^{r-p}\le\beta\le kM^{r-p}$ where $m=\lceil k^{1/q}\rceil$ and $M$ is the least possible largest factor in a product of $q$ positive integers equal to $k$. Both input classes have $\beta=2^{r-p+1}$ for $k=2$ and $\beta=k^{r-p+1}$ for $q=1$. At $q=2,k=3,r=p+1$ one gets **6** for partite rank at least three, **7** for ordinary graphs and **8** for partite graphs. [Counting proof](docs/FACE-BRANCH.md#count) · [Transversals](docs/FACE-BRANCH.md#width)

[FaceBranch](Lean/Incidence/FaceBranch.lean) proves extraction, the exchange under a failed restriction, branching, coordinate counting and the adjacent-rank cover bound. The later [filtering proof](Lean/Incidence/FaceShadow.lean) derives failure from inclusion minimality. The physical host and complexity transfers are paper proofs. [Product tests](scripts/check_face_branch.py) · [Interface tests](scripts/check_face_port.py)

<a name="hubs"></a>

## Triangle transversals, multiplicities and one-arc reductions

Let $h$ be the minimum number of vertices meeting every triangle and $d$ the maximum number of triangles containing an edge. We count support directly, so support two is called 4-Truss in [Couto and Fernandes, Proposition 4](https://arxiv.org/pdf/2509.13584#page=15). Their general static hardness is a starting point. Our restrictions concern both parameters, the edit and the other labels.

| Restriction | Support-two membership and detection of an old promotion |
|---|---|
| $h<2$ or $d<2$ | No edge survives |
| Two adjacent vertices cover all triangles | An edge survives exactly when it belongs to a four-clique |
| $h\le2$ or $d\le2$ | In L, and L-complete even when both hold |
| $h=d=3$ | P-complete even with all vertex core numbers fixed at four |

The hard one-step instances come with all old labels and create exactly two maximal cliques without losing any. For every fixed $k\ge3$, support $k$ is impossible for $h<k$ and P-complete at $h=k$. This last statement places no upper bound on edge multiplicity. [Theorems and sources](docs/HUBS.md#boundary)

**Why the change at three?** With two nonadjacent covering vertices, take the 2-core on their common neighborhood. Its internal edges and its spokes to both vertices are the exact answer. At multiplicity at most two, a connected component of edges linked by triangles survives exactly when every edge has two witnesses. At three covering vertices, give each row three columns. A column of type $i$ is adjacent to the other two covering vertices. A surviving row requires a second row in every column it uses. Alternating columns around a ring force the entire ring, and the remaining column per row can encode a logical requirement. Two opposite copies of a supplier make it independent of the requester. This realizes [arbitrary monotone support](#universal) with one edge per input switch and size linear in the explicit support lists for bounded thresholds. [Physical construction](docs/HUBS.md#host) · [Core and higher thresholds](docs/HUBS.md#higher)

**Online.** With two fixed nonadjacent covering vertices and $d\le2$, zero losses give worst-case O(log N) updates. Allow one loss per step and raw insertions cost amortized O(√N), optimal in the exponent under OMv even if time is bounded only on histories with no level-two promotions. Two losses suffice for the same lower bound under complete label freezing. Providing the new maximal cliques restores the logarithmic algorithm in both cases. With three covering vertices and $d\le3$, even this list cannot beat the conditional barrier at zero losses. [Algorithms](docs/HUB-ONLINE.md#alg) · [Sampling and promise handling](docs/HUB-ONLINE.md#lower) · [Three-vertex lower bound](docs/HUB-ONLINE.md#hard)

**Directed.** Orient the ring rows alternately. Each row edge has one cyclic and one transitive witness when the whole row is present. Each column used in the lifted solution has both signs. The resulting directed Truss membership and one-arc change flag are P-complete even at $(1,1)$ without reverse arcs. A single maximal transitive tournament is born and none is lost. Private triangles preserve the single-coordinate labels on negative streams. The construction extends to every fixed positive pair. [Directed proof](docs/HUB-TRANSFER.md#directed) · [Seven input models and size conditions](docs/HUB-TRANSFER.md#input)

**Which flag is requested?** With two fixed independent covering vertices, $d\le2$ and at most one loss, charge time only on histories where all old labels freeze. The level-two flag now takes O(1) worst-case time. The full-label flag still has a conditional square-root barrier, even with one birth and an empty second layer. The algorithm must be correct on every legal history. [Algorithm and reduction](docs/HUB-ONLINE.md#history) · [Lean projection](Lean/Peeling/HubHistory.lean) · [Tests](scripts/check_hub_history.py)

**Proof scope.** [HubTruss](Lean/Peeling/HubTruss.lean) proves the two-cover formulas, multiplicity-two criterion and general width bound. [ThreeHub](Lean/Peeling/ThreeHub.lean) certifies the physical graph and its row equations. [HubOrientation](Lean/Peeling/HubOrientation.lean) proves the directed projection and lift given both row signs at each used column. Ring allocation, padding, complexity classes and RAM arguments are paper proofs. [Exhaustive checks](scripts/check_hub_boundary.py) · [Compiler](scripts/check_hub_truss.py) · [Core lift](scripts/check_hub_lifts.py) · [Directed templates](scripts/check_hub_direction.py)

<a name="part-budget"></a>

## One hard positive Truss profile with all scalar ranks frozen

Fix $p\ge4$ parts and any strictly positive integer vector $t$. Each edge needs $t_i$ distinct live triangles through vertices of each missing part $i$. Insert $xy$ between parts $A,B$. Let $d$ be the largest non-endpoint demand. Count maximal cliques of every size, including those missing a part.

**Below $d$ births** no old edge can enter the target profile, even with losses. **At $\max(2,d)$ births and zero losses** static membership, designated old promotion, any old promotion and the change flag across all positive profiles are P-complete. The old positive Core and Truss tables and all births may be supplied for the edit. The same instances freeze every other positive Truss profile, the full positive Core table and every scalar $(i,j)$ clique-support coordinate on old objects. The [one-birth theorem](#universal) handles the remaining cases when $d=1$. In particular, with all demands one and no losses, one birth forces freezing and two suffice for P-completeness. [Classification](docs/PART-BUDGET.md#result)

**Why the budget is necessary.** Any gain requires the new edge to survive. Different common neighbors in the same part require distinct maximal births. For objects of size $r$ and extension by one vertex, a stronger necessary bound is the product of the largest $r-1$ non-endpoint demands. Fix one new vertex at a time. If its part is already present, first exchange that point using a spare part while preserving the prefix. Distinct branches can never fit into one rainbow facet. Counting prefixes of length $m\le r-1$ instead gives the degree-$m$ elementary symmetric sum of the exterior thresholds as a lower bound on all new $(2+m)$-cliques. The edge construction attains the bounds for both edges and triangles. [Proof](docs/PART-BUDGET.md#count) · [Lean](Lean/Multipartite/PartProduct.lean)

**Construction.** Choose a part $D$ attaining $d$ and another exterior part $C$. For $d\ge2$ make the common neighborhood a disjoint union of $d$ cliques, with part $i$ present once in each of the first $t_i$ groups. At $d=1$ separate the single $D$ point from the others. Each group has private endpoint replacements, preventing losses. The replacements fail a required color, leaving one edge from $y$ to a $C$ point to test the switch. Each gate edge accepts alternative triangles. Their two sides run through chains of consecutive triangles with a four-periodic coloring. Two different missing colors require support from opposite ends of the chain. Extra protected triangles fill all but one slot in each required direction. Thus an active chain needs both the consuming gate and the input, which prevents any partial activation on false instances. [Construction](docs/PART-BUDGET.md#switch) · [Logical correspondence](Lean/Multipartite/PartStrip.lean)

**Isolation and costs.** Complete partite blocks protect lower and incomparable profiles. Above the target, a mandatory triangle through $D$ cannot obtain excess endpoint support. Further blocks with a deficient or absent color protect scalar ranks. Triangle-free blocks make every positive Core table the same box. The bounded-degree circuit layout has linear size. Under OMv the online change flag excludes amortized $O(N^{1/2-\varepsilon})$ updates even charging time only on fully frozen histories. For a single final designated membership query, this update bound and $O(N^{1-\varepsilon})$ query time cannot coexist. [Old tables](docs/PART-BUDGET.md#table) · [Scalar isolation](docs/PART-BUDGET.md#freeze) · [Costs and reductions](docs/PART-BUDGET.md#cost)

[PartBudget](Lean/Multipartite/PartBudget.lean) proves the direct cause, birth bound, group counts, losslessness and profile isolation under local hypotheses. [PartShield](Lean/Multipartite/PartShield.lean) proves block and Core criteria. Physical instantiation, table generation and complexity reductions are paper proofs. [Independent reconstruction](scripts/check_part_budget.py)

<a name="universal"></a>

## One insertion for a general support system

**The reduction.** An object can require several thresholds. Each threshold counts distinct keys. Each key can have several witnesses, one of which must have all its dependencies alive. Dependencies may be cyclic. On an explicitly listed system, membership of an object in the greatest feasible set reduces to one old-label change flag in a four-part graph at $(3,1,1,1)$. The insertion creates exactly one maximal clique and loses none. Only this profile can change, so the flag for all positive profiles is equivalent. The construction has linear size for bounded thresholds and polynomial size in general. It is computable in logspace. [Model and seven encodings](docs/KEYED.md#model) · [Compiler](docs/KEYED.md#compiler) · [Physical realization](docs/ONE-BIRTH.md#host)

**Why cycles work.** Write $F$ for the support operator, $q$ for the query and $b$ for the final switch. Use $z=b\land X_q$ and $X_x=z\land F(X)_x$. If any object survives, the surviving set satisfies the original constraints and contains $q$. Conversely, when enabled and $q$ survives, the original greatest set with the root on certifies every true output. Distinct keys are ORs of complete witnesses. A prefix counting circuit tests each threshold. Shared input bits each have a single switch. A negative answer keeps the whole logic inactive, even with cyclic dependencies. The target profile’s old table can be supplied before the final switch. Storage is measured against the explicit lists of keys, witnesses and dependencies. Generating those lists from a graph may be expensive.

**Sharp distinction between queries.** Fix $r\ge2$ and at least $r+2$ parts. Objects are all $r$-cliques. Each missing part has a positive threshold for extending vertices, with all $r$-subfaces required. Assume one birth and zero losses. The following [classification](docs/ONE-BIRTH.md#classification) lists the edited parts first. If the new facet misses a part or a non-endpoint threshold exceeds one, no old membership changes. Otherwise write $k\ge l$ for the endpoint thresholds.

| Endpoint demands | Any old promotion, given the old table for this profile | A designated old promotion, same input |
|---|---|---|
| $(1,1)$ | Always false | Always false |
| $(2,1)$ | Uniform AC⁰ | P-complete |
| $k\ge3$ or $(2,2)$ | P-complete | P-complete |

Without the old table the $(2,1)$ flag is also P-complete. With preprocessing and no old promotions, the same flag takes O(1) per supplied facet or amortized O(√N) per raw insertion. The raw exponent is optimal under OMv. Higher thresholds in the last row still have the conditional lower bound with the facet supplied. [Static proof](docs/ONE-BIRTH.md#static) · [Online proof and promise handling](docs/ONE-BIRTH.md#online) · [OuMv source](https://arxiv.org/pdf/1511.06773#page=14)

**Proof scope.** [Keyed](Lean/Incidence/Keyed.lean) proves the ordinary projection, recovery from a boundary assignment, comparison under mixed edits, and the root guard. [PartFaces](Lean/Multipartite/PartFaces.lean) proves necessary conditions for promotion, replacement, unit freezing and the low flag formula. The compiler, physical layout and complexity reductions are paper proofs. [Compiler tests](scripts/check_keyed.py) · [Graph tests](scripts/check_one_birth.py) · [Online tests](scripts/check_one_stream.py)

## Face incidence graph and the first possible label change

For fixed 2≤p≤s and 1≤r<s, insert a p-edge into a uniform hypergraph with no maximal clique losses. The minimum birth count allowing a change in an old (r,s) label is **max(1,r−p+2)**. The lower side works for any finite hereditary family under one relaxed prohibition. For p>r, every real insertion has a birth. See the [argument](docs/INCIDENCE.md#theorem) and [roadmap](docs/INCIDENCE.md#plan).

| Logical step | Formal entry |
|---|---|
| An old change has a direct witness somewhere | [Incidence.boundary](Lean/Incidence/Incidence.lean) |
| Moving support from one complete block to another | [FaceCount.embed, transport](Lean/Incidence/FaceCount.lean) |
| A small birth budget gives a local condition, then strict descent handles overlapping facets | [FaceBarrier.small, descend](Lean/Incidence/FaceBarrier.lean) |
| Exact new-object formula even with losses, all old levels frozen without losses | [FaceBarrier.fresh, frozen, barrier](Lean/Incidence/FaceBarrier.lean) |
| Membership equivalence under a port layout with permanent witnesses | [Incidence.strip, attach, transfer](Lean/Incidence/PortTransfer.lean) |

At the boundary, the [physical construction](docs/PORTS.md) proves the layout, actual birth count and zero losses on paper. The same fixed levels k≥max(1,p−r)+3 give P-complete static membership and one-edit change, and an OMv-conditional online barrier. The physical proof and complexity claims are outside the Lean transfer lemma. The [feedback construction](docs/COLOR-HARD.md#switch) gives the one-edit result at this lower level. At three levels higher, at most one old membership needs to change. See [port tests](scripts/check_incidence.py) and [feedback tests](scripts/check_colored.py).

<a name="thresholds"></a>

## Typed objects and simultaneous demands

The [face incidence graph](docs/INCIDENCE.md#model) stores all feasible vertex sets, with arcs adding one vertex. Fix one object profile $r$ and witness profiles $s^a\ge r$. Each coordinate counts vertices of one color. Witnesses of type $a$ require every contained object to survive and contribute one unit to each of them. A layer is the greatest set of objects meeting every threshold $k_a$. Insert a missing $p$-edge with profile $e\le r$. A birth is a new maximal clique, of any profile. The support requirements can be simultaneous and distinct.

Suppose at least one color used by the edit grows in some requirement. Minimize $r_i-e_i$ over all growing colors for $d$, or only over growing colors touched by the edit for $D$. Define $U=d+2+\max(0,d+2-p)$, $V=D+2$ and $T=\min(U,V)$. The budget $B$ counts births. Here is the [sharp result](docs/SHARP.md).

1. For $B<U$, every surviving new object belongs to one born facet providing all requirements. The proof chooses a counterexample lying in the fewest facets. Exchanging one vertex forces distinct facets. Counting a facet only at its last omitted vertex avoids double counting. [At U](docs/ATTAIN.md#one), two facets can jointly sustain a new object that neither can sustain alone.
2. For $B<V$, restrict peeling to the closed star of the edit, the sets whose union with the inserted edge is feasible. New membership is exact there. Force the old objects surviving there to stay, then peel on the old graph to recover all old memberships. The flag is true exactly when some forced old object was previously absent. With fixed parameters and the old table, it is in [uniform AC⁰](docs/SHARP.md#parallel). [At V](docs/ATTAIN.md#feedback), the flag can be P-complete even with this table, with a separate conditional online bound.
3. If each deleted edit vertex in each born facet can be replaced by an outside vertex of the same color in the old graph, no old label changes for $B<T$. [At T](docs/ATTAIN.md#two) an old label can change and flag detection from the two snapshots can be P-complete for fixed positive thresholds. A general hereditary family with the same replacement promise needs just d+2 births. Merely forbidding losses can allow one birth to suffice in a [two-color example](docs/COLOR-HARD.md#weak).

**A query separation at the same budget.** In the single-witness-profile case with $U<V$, set $B=U$. For one fixed threshold, given its old table, detecting at least one promotion is in uniform AC⁰. Detecting at least two, or testing a designated old object, is P-complete. The [online reduction](docs/ATTAIN.md#query) for the latter two tasks needs the time guarantee only on histories with exactly one old promotion per insertion. The all-frozen case at U remains open.

The first two upper bounds on computation allow losses. These results apply to unrestricted color patterns in a uniform hypergraph. For restricted graphs check the [model assumptions](docs/COLOR.md#model). The physical layouts, circuit sizes and complexity reductions are paper proofs. The following formal results establish the combinatorial lower bounds and membership formulas.

| Logical step | Formal entry |
|---|---|
| Complete a prescribed profile and transfer capacity by color | [ColorCount.complete, embed, transport](Lean/Incidence/ColorCount.lean) |
| Select a new object and descend across witness types | [ColorLayer.small, descend](Lean/Incidence/ColorLayer.lean) |
| Determine new membership, recompute old membership, detect a change and prove freezing | [ColorLayer.fresh, reduce, flag, barrier, inert](Lean/Incidence/ColorEdit.lean) |
| Cover a forbidden set of arbitrary bounded size and specialize to graphs | [ColorLayer.obstruction, rankFresh, rankRule, rankBarrier, rankTwo](Lean/Incidence/ColorGraph.lean) |
| Count facets through a point and separate the two graph budgets | [ColorLayer.popular, graphFresh, replaceEdited, graphRule, graphBarrier](Lean/Incidence/ColorGraph.lean) |
| Minimize containing facets and force a swap | [ColorLayer.minimize, exchange, expose](Lean/Incidence/ColorSwap.lean) |
| A facet pays for only one omitted vertex | [ColorLayer.stableColor, second](Lean/Incidence/ColorCharge.lean) |
| Optimal rank bound, single-facet formula and freezing | [ColorLayer.sharpCount, sharpFresh, sharpRule, sharpBarrier](Lean/Incidence/ColorSharp.lean) |
| Select the edited coordinates independently | [ColorLayer.selectRed](Lean/Incidence/ColorSelect.lean) |
| Closed-star transfer, membership and change | [ColorLayer.relabel, shadowGood, starFresh, starReduce, starFlag](Lean/Incidence/ColorLocal.lean) |

[Star and boundary checks](scripts/check_color_star.py) include uniform ranks 2–4 and a feedback circuit. [Independent exhaustive checks](scripts/check_color_layer.py) cover finite families on five vertices for selected profiles. The [rectangle application](docs/COLOR.md#rectangles) also checks every single-birth insertion on a 3×3 matrix with four support requirements.

## Manuscript

The table below follows the manuscript. For the broader research program, use the [topic index](Lean/README.md) to locate the corresponding Lean module and proof note.

Read each statement with its Lean hypotheses. In the undirected results, freezing means equality of threshold memberships for all vertices and all **old** edges. Write C, T, D for the vertex-label count, old-edge-label count and maximal-clique symmetric difference.

| Manuscript result | Formal entry points |
|---|---|
| Frozen upper bound for arbitrary comparable graphs of order at least 9 | [SaturationExact.upper](Lean/Extremal/SaturationExact.lean) |
| Construction, attainment and budget equivalence | [Tight.sharp](Lean/Extremal/Tight.lean), [SaturationExact.saturation](Lean/Extremal/SaturationExact.lean), [Threshold.iff_budget](Lean/Extremal/Threshold.lean) |
| Complement counting bounds | [Atoms.unrestricted](Lean/Extremal/Atoms.lean), [PathBound.lowDegree](Lean/Extremal/PathBound.lean), [Heavy.sideOrClosed](Lean/Extremal/Heavy.lean), [LastCase.cluster](Lean/Extremal/LastCase.lean) |
| One birth restricts levels, D = 1 implies T = 0 | [OneChange.oneLevel and frozen](Lean/Separation/OneChange.lean), [JointThreshold.necessary](Lean/Separation/JointThreshold.lean) |
| C = n or all old edges change under one insertion | [CoreTruss](Lean/Separation/CoreTruss.lean), [ExactChannels](Lean/Separation/ExactChannels.lean) |
| D = 2 with one birth and one loss, or two births | [JointThreshold.quadratic](Lean/Separation/JointThreshold.lean), [DoubleBirth.quadratic](Lean/Separation/TwoNew.lean) |
| Bicore preservation and the square-host bound for closed projections | [BiFreeze.noInsertion](Lean/Bipartite/BiFreeze.lean), [BiFreeze.allBudgets and sharpSquare](Lean/Bipartite/CrownCycle.lean) |
| Seven-layer rigidity and budget translation | [Cohesive.reduction](Lean/Directed/Cohesive.lean), [Cohesive.transfer](Lean/Directed/Transfer.lean) |

The biclique count uses the closed-pair convention, including empty shores. The transfer theorem uses layer capacities. Completing physical host representations and deriving complexity-class claims are separate tasks.

## Additional library results

| Scope | Entry points |
|---|---|
| Recover a loopless graph from all labelled maximal cliques | [CliqueReadout.recover](Lean/Enumeration/CliqueReadout.lean) |
| Symmetric directed lifting | [DirectedFreeze](Lean/Directed/DirectedFreeze.lean) |
| Round-by-round lifting and projection of supported witnesses | [Layers.exactRounds](Lean/Directed/Layers.lean), [Layers.maximal](Lean/Directed/Maximal.lean) |
| Reachability and a bipartite 3-core gadget | [SilentCore.query](Lean/Peeling/SilentCore.lean) |
| Triangle and butterfly projection under realization or layout assumptions | [SilentAnchors.equivalence](Lean/Peeling/SilentAnchors.lean), [SilentBitruss.transfer](Lean/Peeling/SilentBitruss.lean) |
| Finite motif inventories and Boolean circuit readout under wiring assumptions | [TilePeel.query](Lean/Temporal/TilePeel.lean), [TileGeometry.allLabels](Lean/Temporal/TileGeometry.lean), [TileCircuit](Lean/Temporal/TileCircuit.lean) |

The supplemental implications rely on their layout, realization, or wiring premises. The repository does not assert that every motif family satisfies them. Only declarations listed in [Audit.lean](Audit.lean) are included in the explicit per-declaration audit. The build checks all library modules.

## Matrix extensions

[Core to triangle support](docs/MATRIX.md) · [Cone.exact, membership, edit, coreThree](Lean/Peeling/Cone.lean)

[Core to butterfly support and silent negative instances](docs/MATRIX.md) · [ButterflyCone](Lean/Peeling/ButterflyCone.lean) · [SilentCones.query](Lean/Peeling/SilentCones.lean)

[All-level certificate](Lean/Peeling/Capped.lean) · [Physical regression checks](scripts/check_caps.py)

[Profile coordinates, signed matching and intermediate snapshots](Lean/Multipartite/ProfileAxis.lean) · [Matrix and scope](ATLAS.md)

[Physical triangle blocks](Lean/Peeling/TriangleBlock.lean) · [TriangleCap.labels, edit, frozen, backQuery](Lean/Peeling/TriangleCap.lean)

[Physical butterfly blocks](Lean/Peeling/ButterflyBlock.lean) · [ButterflyCap.labels, edit, frozen, backQuery](Lean/Peeling/ButterflyCap.lean)

## Online reductions

The [dynamic extension](docs/ONLINE.md) is separate from the manuscript. The [finite word RAM reduction](docs/WORDRAM.md) starts from a supplied program, heap and layout. Uniform preprocessing, general machine compilation and the asymptotic OMv corollary remain paper arguments.

| Finite statement | Entry points |
|---|---|
| Bilinear query, empty initial switches, and one insertion or idle slot | [Online.query, start, singleStep](Lean/Online/OnlineDAG.lean) |
| Three physical hosts, exact edits, frozen thresholds | [Online.answers, edits, allFrozen](Lean/Online/OnlineHosts.lean) |
| Quadratic list covers for physical vertices and edge records | [HostSize.quadratic](Lean/Online/HostSize.lean) |
| Bounded execution, timeout, and exact memory restoration | [Rollback.accounting, outcome, cutoff](Lean/Online/Rollback.lean) |
| Change flag, negative sequences, and online readout | [Online.flag, silence, transfer](Lean/Online/OnlineReduction.lean) |
| Truss profile for overlapping five-vertex cliques | [TwoBirthHost.labels](Lean/Online/TwoBirthHost.lean) |
| Classification of maximal-clique births and exclusion of losses | [TwoBirthHost.delta, noLoss](Lean/Online/TwoBirthDelta.lean) |
| Constant cores, two births per insertion, physical size and rollback reduction | [TwoBirthHost.four, actual, frozen, flag, sparse, transfer](Lean/Online/TwoBirthOnline.lean) |
| Word instructions, precise cutoff and tagged memory | [exactTime](Lean/Online/WordRAM.lean), [replay, bounded](Lean/Online/WordBanks.lean), [stream, safe](Lean/Online/WordStream.lean) |
| Fixed switch table, four physical layouts, per-call interface | [physical](Lean/Online/WordSchedule.lean), [names, promised](Lean/Online/WordHosts.lean), [Layout.complete, transfer](Lean/Online/WordAPI.lean) |
| Bank addressing, instruction decoding and installation | [disjoint, unpack_pack, installed](Lean/Online/WordSpace.lean) |
| Online answers, traffic, finite speedup and setup bounds | [simulate, prefixBits, reduction, capacity, setup](Lean/Online/WordDriver.lean) |

## Support-two Bitruss maintenance

The [full layer algorithm](docs/BISTREAM.md) assumes at most three births and no losses of closed bicliques at every insertion. The amortized RAM analysis is in the note.

| Finite statement | Entry points |
|---|---|
| Endpoint protection and local decision | [BiStream.localTest, change](Lean/Bipartite/BiStream.lean) |
| Filtering preserves all unsaturated rows, with at most three pivots | [filterStep, threePivots](Lean/Bipartite/BiStreamScan.lean) |
| Capped intersections from a covering family of segments | [later, combine, capped](Lean/Bipartite/BiStreamIndex.lean) |
| Chronological replay and exact pair queries | [replayCorrect, validReplay, lookup](Lean/Bipartite/BiStreamReplay.lean) |
| Persistent weighted counters across epoch boundaries | [correction, insertPrefix, snapshotBudget](Lean/Bipartite/BiPrefix.lean) |
| The new cell, exclusion of propagation and at most one changed old cell | [newCell](Lean/Bipartite/BiLevel.lean) · [outside, locate, oneOld](Lean/Bipartite/BiLocal.lean) |
| Backward argument for late middle cells and bounded scans | [rewind, bornLookup](Lean/Bipartite/BiHistory.lean) · [disjointScans, maintain](Lean/Bipartite/BiTerminal.lean) |
| Arithmetic of the product and reporting bounds | [products, reporting, smaller](Lean/Bipartite/BiStreamCost.lean) |
