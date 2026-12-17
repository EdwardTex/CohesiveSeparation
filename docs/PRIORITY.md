# 逐项核查学术贡献 · Claim-by-claim literature review

[中文首页](../README.zh.md) · [English](../README.md) · [论文索引](REFERENCES.md) · [第三点门槛](FROZEN-PRODUCT.md#result) · [事件三元组](EVENT-PRODUCT.md#result) · [不同大小的禁止集](#masked-pairs) · [混合批次指数](#edit-overlap) · [横截集输出指数](#fiber-rank) · [编辑度指数](#edit-growth) · [滑窗速率](#window-fold) · [区间剥离](#interval-peel) · [支撑二最坏时间](#bitruss-peak) · [独立位与正公式](#cube-depth) · [不限轮数](#chain-depth) · [核变化森林](#core-forest) · [共用记录](#menu-shift) · [限轮查询](#batch-game) · [精确恢复](#exact-probes) · [选层与报警](#probe-cover) · [三份精确计数](#three-profiles) · [有向弧预算](#arc-budget) · [超边交叠与预算](#trace-budget) · [逐位一条记录](#single-input) · [总边数极值](#high-core) · [无符号图与完整标签](#star-pair) · [同图三路实现](#causes) · [四个与五个失效](#fan) · [六阶补全与秩分类](#six) · [五阶三条门槛](#five) · [全程零变化与线性晋升](#quiet) · [单位门槛的秩界](#rank-switch) · [联合剥离](#blend) · [批量更新](#tensor-batch) · [诱导计数与奇偶](#windows) · [固定图激活](#couples) · [共现与计数互换](#sections) · [第三个新解](#fork) · [预处理后的在线代价](#ridge-stream) · [历史编辑与三四门槛](#sparse-stream) · [交集形状](#contact-filters) · [一个解的长度](#facet-rows) · [树上三个读数](#tree-probes) · [混合端口](#mixed-ports) · [正配额类型图](#type-kernel) · [星形关联核](#star-quotas) · [双端整数配额](#port-states) · [双向单位需求](#mutual) · [单向三门槛](#quota-flow) · [并行与在线](#peer-layers) · [总配额](#total-quota) · [重叠与匹配](#cover-family) · [多配额与异或](#role-product) · [重数索引](#index) · [English proof](../THEOREMS.md#event-product)

**2026-12-17 更新至匹配插入和永久三元约束的分界。** 本表记录原文已经证明什么、哪个命题可直接推出、哪个更窄的命题仍值得查。**候选贡献**表示下列来源中尚未定位到同一命题。检索范围有限，不能据此断言全球首创。没有下列逐项记录的旧条目只标明证明来自本仓库，优先权未审。

**Reading the evidence.** Established results and direct consequences are credited below. A candidate is a specific claim for which the sources inspected here did not establish the same statement. This is a scoped literature check. Other entries on the homepages identify where a proof was developed and carry no claim of priority.

<a name="framework"></a>

## 1. 哪些部分已经属于文献？

| 命题 | 核对的原文 | 处理 |
|---|---|---|
| 单调性质反复剥离得到最大核 | Batagelj and Zaveršnik, [Generalized Cores, Thm. 2.1](https://arxiv.org/pdf/cs/0202039#page=2) | 已有。将带键计数写成单调性质后，可直接借用这条原理。 |
| Core、Truss、不同阶团支撑出自共同的包含关系 | Sarıyüce et al., [Nucleus Decompositions, Defs. 3.1–3.2](https://sariyuce.com/papers/tweb17.pdf#page=6) · Burkhardt, Faber and Harris, [Bounds and algorithms for graph trusses, §1](https://arxiv.org/pdf/1806.05523#page=2) | 已有。后者明确给出边作点、三角形作超边的核对应。这里研究成员位，未要求 nucleus 的连通性。 |
| 在边上给一般单调函数、保留时间事件身份 | Oettershagen, Konstantinidis and Italiano, [Def. 1](https://arxiv.org/pdf/2309.11843#page=3) 和 [Def. 3](https://arxiv.org/pdf/2309.11843#page=4) | 已有。他们的时间支撑数可选事件对。同一个第三点可贡献多次。本轮[定理](FROZEN-PRODUCT.md#result)按第三点去重，不能直接写作该论文的模型。 |
| 多类剥离转成二部核维护 | Sun et al., [§3.2](https://www.comp.hkbu.edu.hk/~xinhuang/publications/pdfs/SIGMOD2026-BiCore.pdf#page=6) · [§5.3](https://www.comp.hkbu.edu.hk/~xinhuang/publications/pdfs/SIGMOD2026-BiCore.pdf#page=19) | 已有。包含关系、蝴蝶关联和转换后的维护均有先例。[联合表示](#single-input)另行核算原始输入与同图读数。 |
| 按时间条件过滤三角形，按点三元组计数 | Hu et al., [Defs. 1–4](https://jszy.whu.edu.cn/_resources/group1/M00/00/ED/wKgCBWbG78CABPc0AB2i6f4T6gM524.pdf#page=3) | 已有。该文对聚合边计最小跨度合格的三角形。这里不同类型记录可有不同存活位。 |
| 多层边、分层计算支撑 | Behrouz et al., [FirmTruss, Defs. 1, 5–6](https://www.vldb.org/pvldb/vol16/p505-behrouz.pdf#page=4) | 已有。该文对边模式要求足够多层各自达标。这里一个见证可跨类型，接收位置由整个模式决定。 |
| 多层图上的动态 FirmTruss 维护 | Liu et al., ADMA 2026, [作者机构摘要](https://scholars.hkbu.edu.hk/en/publications/efficient-firmtruss-maintenance-ondynamic-multilayer-graphs/) · [出版记录](https://doi.org/10.1007/978-981-92-7741-4_18) | **只核到摘要。** 插入、删除、维护剥离序与剩余支撑已有研究。尚未核对全文的更新限制与复杂度，保留追查。 |
| 时序边核的流式维护 | Weng et al., [TECM，PVLDB 19(4)](https://desert0616.github.io/pdf/p726-tan.pdf#page=1) | 已有利用时间邻域和局部 H-index 的维护算法，需与[事件核](CORE-CHANNELS.md#time)的更新模型分开。 |
| 对称递归与无向可达性、对数空间的联系 | Egri, Larose and Tesson, [Symmetric Datalog and Constraint Satisfaction Problems in Logspace](https://lics.siglog.org/archive/2007/EgriLaroseTesson-SymmetricDatalogand.html) | 已有方法背景。不能仅凭规则对称就把带禁键、带固定终止键的游走归入该片段。 |

**Scope of the proposed synthesis.** Monotone peeling, clique containment, hypergraph projections, temporal events and symmetric recursion all have predecessors. The claims to compare are which substitutions preserve the counted keys, what one physical edit can realize, and which other outputs can stay fixed.

<a name="paper"></a>

## 2. 原稿的冻结分离

| 原稿命题 | 最近的已核结果 | 判断 |
|---|---|---|
| 单次插边只改变一个极大团，则旧边 Truss 全不变 | Zhou et al., [Efficient Truss Maintenance, Thm. 2(a)](https://arxiv.org/pdf/1402.2807#page=4) · [原稿第 4 节](../paper/main.tex)也注明此关系 | **直接推论。** 若有 $h$ 个共同邻点，唯一新团的两个旧面在无失效时都可扩张。影响区每条旧边的传统 truss 指数至少 $h+2$，超过原文的 $h+1$ 界。$h=0$ 直接成立。项目给出另一份可行集证明与形式化。 |
| 不加冻结限制时的极大团变动、通过新增边定位新生团 | Das, Svendsen and Tirthapura, [Thm. 3](https://arxiv.org/pdf/1601.06311#page=5) 和 [Lemma 1](https://arxiv.org/pdf/1601.06311#page=7) | **已有问题与工具。** 不能把无约束的变动规模和新生团定位算为本项目首创。 |
| $n\ge9$ 时同时冻结全部点核数和旧边支撑层，至少两条插入的精确极值 $5g(n-3)$ | 对照前两项及[原稿第 2–3 节](../paper/main.pdf) | **候选贡献。** 要求两个快照中逐项相等，极值对预算饱和，恰由两条相邻插入达到。未在上述无约束界中找到带这两项限制的上界。 |
| 核数全不变且极大团差恰为二，分别用两生、或一生一失实现二次数量旧边变层 | 对照 Zhou 的层区间与 Das 等的解族变动界 · [项目构造](../paper/main.pdf) | **候选贡献。** 要核对的是四项条件同时成立的构造。单独说一次插边能影响很多边不足以区别已有工作。 |

The one-change implication follows from Zhou et al. The exact extremum under simultaneous label equality and the two constrained quadratic constructions are the narrower manuscript claims still under review.

<a name="online"></a>

## 3. 单步与连续更新的优先权边界

**最接近的复杂度论文。** Couto and Fernandes, *Hardness of Dynamic Core and Truss Decompositions*（[v2，2026-06-23](https://arxiv.org/abs/2509.13584)），核对 [Prop. 4](https://arxiv.org/pdf/2509.13584#page=15)、[Table 1](https://arxiv.org/pdf/2509.13584#page=33) 和 [Thm. 21 及证明](https://arxiv.org/pdf/2509.13584#page=37)。普通 $k$-Truss 的电路归约、动态下界量级、OMv 下增量显式全表维护的非有界性都有先例。他们还使用了输出反馈，使假值阶段只改变常数条边。**反馈技巧和下界指数都不单独主张新颖。** 下表关心的差别包括更新语义、给谁计时、输出要求和同邻承诺。

| 维度 | 最近文献中的问题 | 本项目须额外证明 |
|---|---|---|
| 输入与操作 | 普通图插边或删边，Truss 指数是支撑加二 | 底图从头到尾相同，每步只给已有点对加第二个类型，保留至少 $t$ 个带类型同邻点 |
| 答案与计费 | 指定成员/层号查询、显式维护全部层号等不同任务 | [全局](FROZEN-PRODUCT.md#result)只读一个变化位，只给从未有旧晋升的历史计时。另证隐式成员查询。没有要求负例的所有带类型层号都冻结 |
| 计算来源 | [Henzinger et al., Thm. 2.7](https://arxiv.org/pdf/1511.06773#page=14) 给出 OuMv 条件来源，[Pătraşcu, Thm. 2](https://arxiv.org/pdf/1010.3783#page=3) 给出静态可达性探测界 | 从真实编辑到布尔积的构造、[负例快照](PATH-MATRIX.md#proof)计费。静态探测界与 OMv 假说需分列 |
| 静态关系与动态关系 | Berkholz et al., [Thm. 1.2](https://arxiv.org/pdf/1702.06370#page=2)，Kara et al., [Thms. 1, 3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol328-icdt2025/LIPIcs.ICDT.2025.12/LIPIcs.ICDT.2025.12.pdf#page=2) | $U(i)M(i,j)V(j)$ 是已有的查询形式。需要将其实现成有限接收表的最大自支撑集，并检查所有旧记录在负例前缀的位。普通布尔合取查询的结论不会自动验证这个实现 |

**候选贡献 A，单步。** [部分接收分类](PAIR-CLASSES.md#result)固定支撑二、给一个同邻点和旧位，按严格弧的返回路及共接收者的配对清单给出 L、NL、P 完全性。带终止键的内部压缩与冻结版归约是重点。对称全收或全拒表已有本仓库[前一版判据](TIME-KEYS.md#chain)，不重复计算贡献。

**候选贡献 B，在线。** [全程固定底图的门槛](FROZEN-PRODUCT.md#result)同时量化有限非平凡接收表和固定正配额。与仓库[普通三部矩阵](TWIN-STREAM.md#matrix)相比，拆开行列中心防止替代类型互供，单位配额另按接收清单分类。与[先前的支撑二反馈例](PAIR-CLASSES.md#matrix)相比，新范围包括全部分层表、支撑一和更高阈值。全接收时的投影恒等是例外。**未定位到同条件结论，保留为候选，不能将“未找到”写成“首次”。**

**Search limits.** This comparison covers the dynamic truss papers discussed above. A search for equivalent restrictions under other names remains open. The closest dynamic predecessor already gives circuit reductions, lower bounds and a feedback construction for ordinary trusses. Our candidate is the exact peer threshold for fixed third-vertex quotas over all productive non-universal tables, under a fixed underlying graph, one new type per update and the stated charging rules. The single-update trichotomy is a separate candidate.

<a name="events"></a>

## 4. 事件三元组与全程固定底图

**2026-12-16，选题与证明后复查。** 先核对事件身份，再以实际用到的同窗、允许同时、重数一变二、旧位、同邻和计费限制复查。完整证明见[中文版](EVENT-PRODUCT.md#result)和[英文版](../THEOREMS.md#event-product)。

| 被比较的命题 | 证据和判断 |
|---|---|
| 一条时间边按可用的两条事件计数 | Oettershagen, Konstantinidis and Italiano，[定义 3 及引理 2](https://arxiv.org/pdf/2309.11843#page=4) 已明确定义。一个窗口含全部日期时正是全收表。重数相乘是直接双计数，不主张为新模型。 |
| 维护时间跨度受限的 Truss | Hu 等，[动态索引版定义 3–4](https://arxiv.org/pdf/2606.11582#page=3) 对聚合边按合格点三元组计数。同一窗口中翻倍一对不改变其三角形集合，却能改变事件计数的成员位。两篇工作的“支撑”不能互换。 |
| 单步判定的 P 困难性 | [Couto–Fernandes 命题 4 与图 8](https://arxiv.org/pdf/2509.13584#page=15)及本仓库[三覆盖点](HUBS.md#hard)、[局部事件核](TIME-KEYS.md#link)均为先行工具。该图的双线代表一个子图。单快照困难性直接包含普通图情形。一般插入可新建点对，[事件计数的 L 完全性](TIME-KEYS.md#result)针对全局、带旧位和一个同邻点。 |
| 同一编辑、同一支撑二、同一旧位输入的两种读出 | **候选。** 全收表只给已有对加第二种类型，[全局充要条件](EVENT-PRODUCT.md#local)甚至不需要同邻点，指定晋升[给一位同邻点仍 P 完全](EVENT-PRODUCT.md#parallel)。支撑至少三时，给 $B-1$ 位同邻点和旧位仍可让任一旧晋升读出电路值。 |
| 固定图上的在线门槛 | **候选。** [非全收表](EVENT-PRODUCT.md#transfer)的贡献是对既有宿主证明两种键等效。[全收表](EVENT-PRODUCT.md#result)的支撑二门槛为全局 0、成员 2，支撑至少五时二者同为 $B$。普通增量下界和矩阵查询形式的来源见[前节](#online)。[重数门槛](#index)进一步给出支撑三、四的精确值。 |

**Search scope.** Searches included `temporal truss maintenance event triangle decomposition`, `multigraph truss decomposition parallel edges multiplicity`, `weighted triangle support product`, `P-complete weighted core truss temporal graph` and `truss maintenance twins temporal OMv`. The event definition and multiplicity identity are established or immediate. The candidate statements distinguish a second event on an existing edge, a supplied old level, the promised peers and the charged output. A broader audit of weighted multigraph variants and dynamic recursive queries remains open.

<a name="index"></a>

## 5. 重数门槛与历史信息

**2026-12-16 跟进。** 起点为[事件定义](#events)和[普通 Truss 下界](#online)。考查的编辑把某个已有对的重数加一，达到至少 $q$。所有时间戳可取自同一窗口。按实际证明复查了 `truss weighted edge multiplicity`、`weighted growth potential support`、`temporal truss event support dynamic maintenance`、`truss twin vertices insertion` 和 `truss neighborhood link core`。

| 结论 | 对照与处理 |
|---|---|
| 边权维护、索引筛选可能受影响的边 | Bin Liu, Zhenming Liu and Feiteng Zhang, [Algorithms for the Truss Maintenance Problem on Edge-Weighted Graphs](https://doi.org/10.1142/S0129054123460036)，[可读摘要及首页](https://www.researchgate.net/publication/372783863_Algorithms_for_the_Truss_Maintenance_Problem_on_Edge-Weighted_Graphs)介绍 WGPS、WRPS。**未取得完整正文核对支撑公式和复杂度定理**。不能据此认定与本项目等价或已排除重叠。 |
| 事件支撑、邻域投影、同邻替换 | [事件对定义](https://arxiv.org/pdf/2309.11843#page=4)已有。邻域投影、代表名和复制等沿用仓库的[事件核](TIME-KEYS.md#link)及[连续更新](TWIN-STREAM.md#copy)。单独使用这些工具不列作本轮新贡献。 |
| 动态困难侧 | [普通图电路及反馈下界](https://arxiv.org/pdf/2509.13584#page=37)已有。$q$ 份版本的[开关与私有中心](EVENT-INDEX.md#lower)是对前一批 $q=2$ 构造的参数推广。 |
| 首次相关更新与查询界 | **候选贡献。** [回退证明](EVENT-INDEX.md#trace)把整个阴性历史限制到首次相关更新。[唯一列证明](EVENT-INDEX.md#key)在 $B<2q$ 时排除漏报，在 $B=2q$ 时把可能遗漏的历史归到一个初始签名和一个列名。结合困难侧得到[精确门槛](EVENT-INDEX.md#result)。临界例只排除给定的静态缓存方案。 |

**Scope.** The proposed contribution is the matching threshold with fixed untyped graph, universal full-event support, post-edit multiplicity floor and the two stated charging conventions. The comparison with Liu, Liu and Zhang is preliminary. The mechanism at equality uses one historical bit per requested key. We have no information-theoretic lower bound on auxiliary storage.

<a name="role-product"></a>

## 6. 多配额与异或例外

**2026-12-16，同步核查。** [中文定理](ROLE-PRODUCT.md#result) · [English proof](../THEOREMS.md#role-product)。候选命题固定了接收规则、输入承诺和输出接口，不能从题名相似与否判断首创性。

| 核查环节 | 最近的定义或证明 | 本轮结论 |
|---|---|---|
| 建模，多个正配额 | [Tian 等，定义 1–3](https://www.vldb.org/pvldb/vol16/p2199-tian.pdf#page=3)沿用 D-truss 的环、流两项第三点支撑。[Behrouz 等，定义 5–6](https://www.vldb.org/pvldb/vol16/p505-behrouz.pdf#page=4)的 FirmTruss 检查达标层的数量 | **已有模型。** 不把多配额、层支撑或第三点去重列为新意。无序记录上的位置表不能直接覆盖一切有向规则 |
| 发现异或例外后，反查符号约束 | [Wu 等，CIKM 2020](https://doi.org/10.1145/3340531.3417457)要求平衡支撑有下限、非平衡支撑有上限。核至[摘要](https://papertalk.org/papertalks/23838)与[后续论文的比较](https://sariyuce.com/papers/kais25.pdf#page=7) | 这里两项都是正下限，满足并封闭。符号奇偶编码已知。**候选贡献**是[两类局部开关穷尽到任意有限字母表的异或商](ROLE-PRODUCT.md#xor)及给旧位时的查询分类 |
| 归约，电路与反馈 | [Couto 与 Fernandes 的普通 Truss 归约](https://arxiv.org/pdf/2509.13584#page=15)及[反馈下界](https://arxiv.org/pdf/2509.13584#page=37)，另见[第 3 节的计费来源](#online) | 沿用已知问题和工具。**候选贡献**是[任意互斥配额的严格入口和实体开关](ROLE-PRODUCT.md#switch)，同一底图仅加第二类型，允许各项独立换键，两种[在线读数](ROLE-PRODUCT.md#online)都有匹配门槛 |
| 反查约束语言的分类 | [Allender 等，第 1–2 页](https://people.cs.umass.edu/~immerman/pub/cspJCSS.pdf#page=2)分类布尔约束语言的可满足性。[Hermann 与 Richoux，第 1 页](https://www.lix.polytechnique.fr/~hermann/publications/walcom2009.pdf#page=1)讨论单调约束可满足性 | 本轮异或约束作用于**固定接收表**。变量是存活位，读的是三角形实现的最大不动点在一次编辑前后的差。上述可满足性分类本身没有给出这一读数的归约 |
| 与仓库既有命题比较 | [双角色](TIME-KEYS.md#matrix)允许新点对。[固定底图单配额](PAIR-CLASSES.md#result)没有同时强制两项的约束 | 交换上界和布线思想沿用。新点对没有旧占位类型，不能原样推出本轮单步复杂度。单配额分类也不能逐项合并，因为见证必须在同一可行集内 |

**Search limits.** Existing work covers multiple support thresholds, signed balance and circuit feedback. The claims under review concern the exclusive receiver table, insertion of a second type with every untyped edge fixed, and the distinction between two supplied-bit queries. Searches included `directed cycle flow truss maintenance`, `multilayer truss multiple triangle support`, `signed truss balanced unbalanced both thresholds`, `XOR triangle support P-complete truss` and `dynamic truss multigraph repeated edge insertion OMv`. A matching theorem was not located in the sources above. The additional searches `arc consistency P-complete classification` and `Boolean constraint propagation XOR dynamic incremental` led to the two constraint-language comparisons above. Further checks should cover monotone fixed points under restricted updates, and the full text of the signed paper. Priority remains unconfirmed.

<a name="cover-family"></a>

## 7. 同时接收多项与匹配判据

**2026-12-16。** [中文定理](COVER-FAMILY.md#result) · [English proof](../THEOREMS.md#cover-family)。本轮逐步缩小优先权主张。

| 证明进度 | 已有工作 | 核查结论 |
|---|---|---|
| 把一次旧晋升限制在指定位置 | [Couto 与 Fernandes，命题 4](https://arxiv.org/pdf/2509.13584#page=15)有普通 Truss 电路归约，[定理 21](https://arxiv.org/pdf/2509.13584#page=37)的显式维护下界用假值阶段的常数条变化。仓库[非单位锥图](ROLE-PRODUCT.md#circuit)已能隔离一条探针 | **候选贡献**是[同一严格接线](COVER-FAMILY.md#probe)覆盖所有正配额及无全收配方的重叠表，包含全单位且有任意固定多个同邻点。只约束目标层。原图困难性不直接给带预处理的维护下界 |
| 允许同一三角形给多项 | [广义核](https://arxiv.org/pdf/cs/0202039#page=2)、[单调边支撑](https://arxiv.org/pdf/2309.11843#page=3)、[D-truss 和 FirmTruss 的多条件](#role-product)均有先例 | 取最大不动点、按项计数和同邻交换沿用已知方法。这里固定每个接收者的配方表，同时研究一条记录插入前后旧位之差 |
| 用极大失败集改写条件 | [Ünlüyurt，综述第 191–192 页](https://www.cs.umd.edu/projects/reucaar/surveyeval.pdf#page=4)列出单调布尔函数的极大假点及对偶表示 | 这一步属于标准布尔表示。**候选贡献**是[两开关失效推出跨接收者同一族](COVER-FAMILY.md#exhaust)及其[商图匹配判据](COVER-FAMILY.md#matching)。允许自环，且仅在没有单一成功配方的条件下分类 |
| 常深判据与连续历史 | [仓库的异或判据](ROLE-PRODUCT.md#xor)、[已有查询和计费下界](#online) | 闭邻域取并、路径矩阵、回滚思想沿用。[多项同时接收的常数时间门槛](COVER-FAMILY.md#online)只对统一配额与指定键制给匹配上下界 |

**Search limits.** Searches covered `P-complete truss single change bounded output`, `truss multiple triangle types support constraints`, `coloured truss diverse triangle types`, `generalized cores forbidden matchings Boolean peeling` and `monotone Boolean functions maximal false points`. The sources inspected did not establish the same theorem under the fixed-graph edit, old-bit promise and common quota. Further checks should include database query sensitivity, monotone constraint propagation and work on coloured hypergraph peeling. The [earlier abstract-only checks](#framework) remain partial. Priority is unconfirmed.


<a name="total-quota"></a>

## 8. 总数键能否改变精确复杂度门槛？

**2026-12-16。** [中文定理](TOTAL-QUOTA.md#result) · [English proof](../THEOREMS.md#total-quota)。比较单位是同一输入承诺、同一输出、同一计费下的定理。按证明步骤记录核查结果。

| 阶段 | 已核对的工作 | 对主张的影响 |
|---|---|---|
| 给分项增加总项 | Luo 等的 [SynCore，定义 3.2](https://www.vldb.org/pvldb/vol18/p1412-gao.pdf#page=3)在共同层集要求逐层点度，另要求投影图点度。Behrouz 等的 [FirmTruss](https://www.vldb.org/pvldb/vol16/p505-behrouz.pdf#page=4)要求多层三角支撑 | 总体约束与局部约束并用已有先例。这里逐条记录收支撑，允许同一第三点提供不同类型的事件，底图完全冻结 |
| 改变总项的去重方式 | [Hu 等，定义 1–4](https://jszy.whu.edu.cn/_resources/group1/M00/00/ED/wKgCBWbG78CABPc0AB2i6f4T6gM524.pdf#page=3)按合格的点三元组，[Oettershagen 等](https://arxiv.org/pdf/2309.11843#page=4)保留时间边事件身份。[符号与多配额对照](#role-product) | 两种计数对象都有先例。$T\le K$ 且互斥时的事件侧直接沿用[已有仓库证明](ROLE-PRODUCT.md#result)。**候选贡献**限于相同角色规则下的[第三点构造](TOTAL-QUOTA.md#point)与[非冗余事件构造](TOTAL-QUOTA.md#event)给出不同的精确同邻门槛 |
| 由闭式推广到重叠角色 | [Dickson 引理与有限基](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/LS-arxiv15.pdf#page=5)给向上封闭集的有限表示。[Mazuran 等的 Datalog 扩展](https://web.cs.ucla.edu/~zaniolo/papers/datalogFS.pdf#page=1)已有递归规则中的不同赋值计数。[Threshold Queries in Theory and in the Wild](https://chercheurs.lille.inria.fr/staworko/papers/staworko-vldb22.pdf#page=6)研究按分组保留有界数量的查询答案 | 有限基与阈值截断是既有工具。**候选贡献**是[两份可嵌入条件](TOTAL-QUOTA.md#cap)足以把局部最大重数实现为真实三角图中的并行和在线边界。条件失败时不从截断失败推断困难性 |
| 把替换论证用于 Clique | [Maximal Cliques as a Normal Form in the Algebra of Graphs，定理 3](https://www.mdpi.com/2227-7390/14/18/3352)给出非空模块的极大团代换式 | **直接推论。** 普通图的非邻接同邻点形成独立模块，内部极大团恰为各单点。把该模块从一个代表扩为多份，包含它的解逐份展开，其余不变。[一般可行面](CLONES.md#facets)仍要验证扩张存在新鲜替代。这项对照只涉及极大团的展开，不含层号冻结极值或维护下界 |
| 由局部缺口到在线下界 | [Couto 与 Fernandes，定理 21](https://arxiv.org/pdf/2509.13584#page=37)已有显式维护归约。[路径矩阵与条件下界来源](#online) | 电路、反馈、回滚与外部下界都沿用。新接线需保持每步只添加第二种类型、给足同邻样本、阴性前缀无旧位变化。[具体计费](TOTAL-QUOTA.md#online)与[形式化范围](TOTAL-QUOTA.md#scope) |

**Search limits.** Searches included `multilayer truss multiple thresholds triangle support`, `temporal triangles distinct vertices event instances`, `signed truss balanced unbalanced support constraints`, `multiset cover minimal feasible vectors`, `Dickson lemma finite basis`, `threshold queries count distinct`, `recursive aggregates datalog monotonic count distinct`, `twins truss decomposition` and `modular decomposition maximal clique enumeration`. The sources checked establish related definitions and techniques. The checked sources did not establish the same pair of thresholds for this fixed-graph promise. This leaves priority open, particularly for recursive database aggregates, coloured peeling, sensitivity under vertex duplication and subsequent multilayer maintenance results. The earlier abstract-only checks remain partial.

<a name="peer-layers"></a>

## 9. 给表单步与连续历史能否有两个任意指定的门槛？

**2026-12-16。** [中文定理](PEER-LAYERS.md#result) · [English proof](../THEOREMS.md#peer-layers)。本节比较固定有限接收表、按完整事件计数、一次只在已有点对加第二种类型的模型。

| 推进步骤 | 已核对的结果 | 保留或撤回的主张 |
|---|---|---|
| 去掉对局部判定无影响的配方，展开无环部分 | [极小向量是标准表示](#total-quota)。Bry 等在 [第 8.7 节](https://www.pms.ifi.lmu.de/publikationen/PMS-FB/PMS-FB-2007-7/PMS-FB-2007-7-foundations-query-answering.pdf#page=124)讨论非递归规则按拓扑序求值及 AC⁰ 数据复杂度 | 分层、删源点和固定深度展开都是已有工具。[语义依赖图](PEER-LAYERS.md#graph)用极小向量识别实际需要复制的部分，再界定它所需的同邻数。只把联合界与达到它的构造列为候选 |
| 给表困难性与排除常深 | Couto 与 Fernandes 的 [Truss 电路及反馈](#online)和 [Håstad 的奇偶性下界](https://johanhastad.se/largesmalldepth.pdf#page=2) | P 完全性本身没有给出这里需要的 AC⁰ 下界。[三部接线](PEER-LAYERS.md#parallel)让每一个输入位和正确旧位都是常量或文字，验证投影需要额外检查。奇偶性工具和电路模拟不主张首创 |
| 常深单步仍能编码矩阵查询 | [Berkholz 等，定理 1.2](https://arxiv.org/pdf/1702.06370#page=2)已有动态合取查询困难性。[Kara 等，命题 39 的推导](https://arxiv.org/pdf/2404.16224#page=14)在预处理前编码静态矩阵，另外两关系动态变化 | 固定公式低深度与动态维护困难并存已有先例。这里只复用行、矩阵、列的查询形式。[三层构造](PEER-LAYERS.md#matrix)还保持三部底图、切换对和正确旧位，负例没有旧晋升。多项式预处理下的无条件量级另用[蝴蝶网络快照](PATH-MATRIX.md#proof) |
| 两个任意门槛及其类型数代价 | 本仓库的[单位匹配例外](COVER-FAMILY.md#matching)只区分给表全局与指定，给表指定在门槛以下仍 P 完全。[总数键定理](TOTAL-QUOTA.md#result)比较两个不同计数规则 | **候选贡献**是在**同一张表、同一键制**上同时指定两个给表问题的 AC⁰ 门槛 $p$ 与两个在线接口的常数时间门槛 $q$，任意 $1\le p\le q$ 都可达到，并给出[两项充分界间的紧约束](PEER-LAYERS.md#bound)。构造中总项冗余。没有证明一般规则上的精确分类 |

**Search limits.** Searches covered `nonrecursive Datalog AC0 data complexity`, `dynamic conjunctive queries static relation OMv`, `sensitivity single modification incremental query maintenance`, `unconditional dynamic conjunctive queries cell probe lower bounds`, `parallel core truss maintenance P-complete`, `coloured triangle support graph twins` and `Håstad parity AC0`. Prior work already supplies the query pattern, constant-depth unfolding, circuit lower bound and matrix machinery. The checked sources did not give the two independently prescribed thresholds under this particular typed-star promise. A broader check should include dynamic descriptive complexity, graph substitution and parameterized sensitivity oracles. This is a priority candidate, with no claim that parallel simplicity alongside online hardness is new in general.

<a name="quota-flow"></a>

## 10. 从一张单向需求表求三个门槛

**2026-12-16。** [中文证明](QUOTA-FLOW.md#result) · [English proof](../THEOREMS.md#quota-flow)。操作只放宽一个接收者的局部条件。每个类型对一项固定非负配额，按不同出邻点计。

| 核查阶段 | 最近已核材料 | 判断 |
|---|---|---|
| 定义顶点按类型读取邻居 | [广义核](https://arxiv.org/pdf/cs/0202039#page=2)允许单调局部属性。Cerinšek 与 Batagelj 的[定义 3.1](https://arxiv.org/pdf/1505.01817#page=4)使用两岸各自的点集函数。按层约束也有[多层核](https://iris.unito.it/retrieve/e27ce434-6e2a-2581-e053-d805fe0acbaa/3369872.pdf#page=2) | 将各项是否足额取合取就是单调点属性。模型、线性剥离和多配额本身均不主张首创 |
| 单向弧和强连通分量 | Couto 与 Fernandes 的[命题 5](https://arxiv.org/pdf/2509.13584#page=18)给有向 $(k,\ell)$ 核的电路归约，包括一个阈值为零的情形。仓库[多需求接线](CORE-CHANNELS.md#typed)、[单后继上界](ROOTED.md#reduce)和[分层恢复](PEER-LAYERS.md#graph)也已具备相关工具 | 单类型、单向的门电路已有先例。**候选贡献**是[任意矩阵的五个权重](QUOTA-FLOW.md#result)同时分类原图、给表全局和指定问题，特别是[环外配额仍可控制环内反馈](QUOTA-FLOW.md#circuit)。AC⁰ 排除沿用[奇偶性](#peer-layers) |
| 保持任意历史的成员查询 | 仓库[名字复合](TWIN-STREAM.md#copy)能复制某个固定解，直接复制没有覆盖源类型读取的高配额。[已有矩阵下界来源](#online) | **候选贡献**是[带起始下标的共享子表](QUOTA-FLOW.md#forest)，配合[两步路径下界](QUOTA-FLOW.md#lower)得到正入度类型的最大行权重。全局计负历史，成员计全部历史且查询点可变。这里没有给出固定单探针的同等一般下界 |
| 跨结构编码 | [普通 Bitruss](https://conferences.computer.org/icde/2020/pdfs/ICDE2020-5acyuqhpJ6L9P042wmjY1p/290300a661/290300a661.pdf#page=1)计蝴蝶，[有符号 Bitruss](https://www.vldb.org/pvldb/vol17/p332-chung.pdf#page=2)区分平衡性。仓库已有[锥图归约](CLONES.md#cone) | 用公共点或固定角组织支撑有先例。[这里的转移](QUOTA-FLOW.md#ports)限于单向接收、固定角色和保护边的编码，保留一次激活、所有正确旧位及完整同邻星。[固定秩版本](QUOTA-FLOW.md#rank)为直接推论。不能把这项结果标给普通双向核、普通三角形或蝴蝶分解 |

**Search limits.** Queries included `generalized two-mode cores`, `per type minimum degree multitype k-core`, `colorful core neighbor quotas`, `dynamic directed core P-complete`, `linear Datalog data complexity NL`, `graph twins dynamic vertex activation counts` and `signed bipartite butterfly support`. The inspected papers cover broader local functions or related fixed problems. They did not yield the three cut formulas with this edit, peer and timing convention. Additional priority checks should cover incremental threshold propagation, dynamic set intersection under duplication promises and directed degree-matrix constraints. This is a candidate, with the abstract projection separated from the host constructions.

<a name="mutual"></a>

## 11. 双向单位需求与全类型团之间的判据

**2026-12-16。** [中文证明](MUTUAL.md#result) · [English proof](../THEOREMS.md#mutual)。核查单位是固定连通简单模板、任意大小的值域、一次二元相容对插入。区分存活、全类型团参与、成员位首次变化和整份解的枚举。

| 研究阶段 | 对照原文与重合部分 | 本次判断 |
|---|---|---|
| 确定模型 | Kasif 与 Delcher 的[二元约束网络](https://sites.bu.edu/phenogeno/files/2014/10/local-consistency-ai-journal-1.pdf#page=3)。[公平团剪枝](https://ronghuali.github.io/PaperFiles/Fairness-Aware%20Maximal%20Clique%20in%20Large%20Graphs.pdf#page=2)也用带颜色的核过滤团 | 每类一个变量，数据点是值，相容边是允许的值对。最大支撑集就是弧相容过滤留下的域。模型、剪枝思想和线性剥离均不主张首创 |
| 从局部延伸到全团 | Beeri 等的[无环数据库模式](https://research.ibm.com/publications/on-the-desirability-of-acyclic-database-schemes)给出局部到全局一致性的经典背景。对本模型，把每个二元关系限到两个存活域，其两个投影恰好都是完整存活域 | [树上相等](MUTUAL.md#gap)是经典特例。有环时用等式和一次不等式制造不一致也是基本构造。保留单边修复、冻结和精确新生数的推导，暂不单列首创 |
| 确认并行分界 | Kasif 与 Delcher 的[定理 7.4](https://sites.bu.edu/phenogeno/files/2014/10/local-consistency-ai-journal-1.pdf#page=14)及[表 1、2](https://sites.bu.edu/phenogeno/files/2014/10/local-consistency-ai-journal-1.pdf#page=18)已分别讨论树、简单环、一般网络和固定值域。仓库[完全模板](GAP.md#core)已有三部、四部起的分类 | 已有并行一致性与可达性工具。候选贡献是[对每一张固定模板的接线](MUTUAL.md#gates)，尤其两个环由任意长路径相接时，仍给出一次编辑、给表与原图的区别。固定变量数和固定每个变量的值域大小要分开 |
| 反查在线形状 | Berkholz 等的[布尔查询](https://arxiv.org/pdf/1702.06370#page=7)和[元组测试定义 3.3 与定理 3.4](https://arxiv.org/pdf/1709.10039#page=7)给出分层判据与条件下界。每个类型边一种关系时，布尔全选查询中，两端都另有邻居恰使两变量的原子集相交而互不包含。放开一个叶变量查询也会改变测试判据 | 星和非星的形状、矩阵编码有明确先例。布尔存在与任何成员位晋升要区分，后者在已有解时也可能为真。候选贡献是[对整个保同态判据区间的两个精确同邻门槛](MUTUAL.md#online)，由同一个布局夹住所有判据，配合[已有路径下界](PATH-MATRIX.md#proof)处理预处理后全程阴性和任意历史两种计时 |
| 检验计时反例 | [Insert-Only versus Insert-Delete](https://arxiv.org/pdf/2312.09331#page=2)给出无环全连接查询的插入式摊还上界，[问题设置](https://arxiv.org/pdf/2312.09331#page=6)从空库计时。Fan 等的[增量模拟匹配](https://yecol.github.io/buaa-rcbd/publications/a18-fan.pdf#page=4)讨论按变化规模计的有界性 | 显式给出[从空图线性总量](MUTUAL.md#online)作边界检查。在线下界允许预载公开矩阵，从后续第一步计时，不排除从空图起摊还常数。输出整个匹配、回答一个成员位与常数时间报告全局变化是不同接口 |

**Search limits.** Searches included `arc consistency fixed constraint graph P-complete cycle`, `graph simulation fixed pattern complexity`, `acyclic database schemes consistency`, `colorful core fair clique`, `incremental graph simulation bounded`, `t-hierarchical testing` and `insert-only dynamic query evaluation`. The cited work supplies major ingredients. An exact precedence check remains open for fixed-variable CSP propagation, homomorphism-preserved approximations, and preloaded incremental joins with a duplication promise. No claim of first discovery follows from these searches.

<a name="port-states"></a>

## 12. 两端配额、剩余需求图与固定大小团

**2026-12-16。** [中文证明](PORT-STATES.md#result) · [English proof](../THEOREMS.md#port-states)。核查范围为任意固定反向端口表、每对至多一条记录、最大可行集合中的指定成员，以及一次插入后的全局与指定晋升。类型本身允许重访，只有同一端口内要求不同邻点。

| 核查时点 | 对照文献 | 对候选命题的影响 |
|---|---|---|
| 提出按父边扣减 | Coja-Oghlan 等[引理 3.1](https://arxiv.org/pdf/1503.09030#page=7)在局部有限图上证明普通核的沿边消息极限与核相同。[多类型 Warning Propagation](https://arxiv.org/pdf/2111.15577#page=1)研究更广的随机图模型。Fan 等的[计数图模式](https://homepages.inf.ed.ac.uk/wenfei/papers/sigmod16-QGPR.pdf#page=16)也以模拟关系作候选过滤 | 排除父边、扣掉一份、消息重建和模型中的计数均有先例。把同一思路写成[端口删补引理](PORT-STATES.md#upper)作为基础，不单列首创 |
| 检查同类见证的去重 | [Triple simulation 定义 2](https://arxiv.org/pdf/1804.04260#page=5)要求不同的实际孩子和父点，并取最大匹配关系 | 局部选择不同邻点已有直接先例。该定义还要求每个模式点有像。这里固定每个数据点的类型和端口，允许某些类型完全死亡，读一个数据点或一次晋升。尚需核查哪些固定模式可直接编码任意反向端口配额 |
| 发现纯返回例外 | [并行二部核第 5 节](https://jshun.csail.mit.edu/bicore.pdf#page=9)研究二部核非空判定的 P 完全性。Couto 与 Fernandes [命题 5、6](https://arxiv.org/pdf/2509.13584#page=18)处理方向和二部的动态困难性。仓库已有[低阈值判定](BIPARTITE.md#low)和[高阈值反馈](BIPARTITE.md#core) | 单自反和两岸返回都能沿用已知方法。候选贡献是分量内部按**剩余权重**判分支，再区分只能返回与可转向。线性分量可能在 L 内求解，不能一概用有向路径作下界 |
| 接通混合线路 | [Kasif 与 Delcher 的分类表](https://sites.bu.edu/phenogeno/files/2014/10/local-consistency-ai-journal-1.pdf#page=18)及[单位模板核查](#mutual)。[Lutz 与 Sabellek](https://ijcai.org/proceedings/2017/164)也讨论逻辑查询的分类和线性 Datalog 改写 | 递归查询分类和按环走线本身已有背景。此处保留固定成对记录、反向配额、最大解和旧位条件。候选贡献是[转向处共享、返回处分开](PORT-STATES.md#gates)给任意固定表的四行判据，包括无向类型路径上用返回实现分支的情形 |
| 反查跨结构推论 | [无环数据库模式](https://research.ibm.com/publications/on-the-desirability-of-acyclic-database-schemes)、[已有三角形保护投影](QUOTA-FLOW.md#ports)与[奇偶性下界](https://johanhastad.se/largesmalldepth.pdf#page=2) | [固定大小团表示](PORT-STATES.md#clique)是四分类与位置树展开的推论。原始类型图无环本身不够。二元约束转相容图、常数大小枚举和保护块都不单列首创 |
| 在线条件形成后 | [空库插入模型](https://arxiv.org/pdf/2312.09331#page=6)、[静态蝴蝶网络下界](https://arxiv.org/pdf/1010.3783#page=4)和[已有路径矩阵论证](PATH-MATRIX.md#proof) | 明确区分从空图起算与预处理后计时。[两种开关](PORT-STATES.md#online)是达到最大配额门槛的充分判据。任意混合表的全部正同邻数仍需分类 |

**Search limits.** Searches included `fixed constraint graph arc consistency P-complete`, `multitype k-core warning propagation`, `heterogeneous core vertex thresholds`, `parallel bi-core decomposition`, `graph simulation counting quantifiers`, `graded simulation degree constraints`, `graph pattern matching label repetition constraints` and `linear Datalog trichotomy`. The comparisons establish several overlaps. They do not certify priority for the joint classification. Check further work on graded fixed points with inverse roles, boundedness for counting queries, and non-backtracking walks with multiplicities before a manuscript claim.

<a name="star-quotas"></a>

## 13. 星形关联核和在线半数门槛

**2026-12-16。** [中文证明](STAR-QUOTAS.md#result) · [English proof](../THEOREMS.md#star-quotas)。核查单位为带有名字的可收缩超边、固定正整数分色配额、单关联插入。每步标出插后有至少 $t$ 个同型同邻点的一端，正承诺给出一个代表名。初态允许任意多项式预处理。

| 核查时点 | 最近对照 | 归属与后续问题 |
|---|---|---|
| 确定统一对象 | [超图 $(k,q)$ 核第 2 节与图 1](https://arxiv.org/pdf/2301.06712#page=4)已按顶点度及剩余超边大小剥离。[Bianconi 与 Dorogovtsev](https://arxiv.org/pdf/2307.15346#page=1)区分因子图和完整超边。另有[异质超图核渗流](https://www.sciencedirect.com/science/article/pii/S095183202601447X) | [关联图投影](STAR-QUOTAS.md#projection)沿用已有思想。异质渗流一文仅核到公开摘要片段，仍需检查正文的阈值与更新语义。不能据此断言分色模型首创。 |
| 化简静态与单步依赖 | Couto 与 Fernandes [命题 6](https://arxiv.org/pdf/2509.13584#page=19)、[二部核开关](CORE-CHANNELS.md#ports)、[剩余端口](#port-states) | 静态四行是已有判据的代入。[单步证明](STAR-QUOTAS.md#parallel)的待核增量在于怎样给反馈线路加分色开关，同时保持插后同邻承诺和正确旧位。[满部团枚举](STAR-QUOTAS.md#clique)沿用固定大小见证和无环连接方法。 |
| 推导批量计数 | [动态集合相交](https://arxiv.org/pdf/1407.6755#page=2)涉及增量集合查询与条件下界。[动态聚合查询](https://arxiv.org/pdf/2607.23881#page=1)讨论半环聚合、strong-connex 条件与分层查询 | **候选贡献**是[半数门槛](STAR-QUOTAS.md#half)的上下界配对。死叶的合格邻居少于 $B$ 时，利用 $2t+1\ge B$ 仅读一个邻居表即可恢复批量最大值。[聚合论文第 1.1 节](https://arxiv.org/pdf/2607.23881#page=3)从空库计插入，采用摊还更新与常数延迟枚举。将预装数据视为早期插入会把建库成本摊入序列，不能直接推出预装后第一步起的最坏常数界。仍需核查受限更新下的专门算法。 |
| 反查必要性 | [Pătraşcu 的静态下界](https://arxiv.org/pdf/1010.3783#page=4)与[路径矩阵](PATH-MATRIX.md#proof) | 下界工具已有。[本轮构造](STAR-QUOTAS.md#lower)在 $2(t+1)\le B$ 时容纳两组开关，并在其他分支分离全局与任意成员查询。该结论对整条超边更新或空库起算没有直接保证。 |

**Search limits.** Queries included `k q core incidence hypergraph`, `heterogeneous k-core percolation`, `degree threshold dynamic query aggregation`, `twins core maintenance` and `dynamic set intersection high frequency duplicated rows`. The comparison concerns single-incidence promises on preloaded instances. Related aggregation and restricted-update models still need theorem-level checks. No priority claim follows from the absence of an exact keyword match.


<a name="type-kernel"></a>

## 14. 连通正配额模板的两道精确门槛

**2026-12-16。** [中文定理](TYPE-KERNEL.md#result) · [English proof](../THEOREMS.md#type-kernel)。限定连通简单类型图、至少三类、每条类型边双向正配额、一条数据边插入、插后同型同邻且给一名代表。已知工具与本次新增推理分开列出。

| 核查阶段 | 最接近的结果 | 如何处理 |
|---|---|---|
| 从星推广到一般类型图 | [多层核定义，第 2 页](https://fgullo.github.io/files/papers/CIKM17_MLCores.pdf#page=2)按层使用度向量。[沿边消息引理 3.1](https://arxiv.org/pdf/1503.09030#page=7)已用父点扣减描述核。另见[剩余端口](#port-states) | [删除类型、计算资格和读静态类别](TYPE-KERNEL.md#trim)沿用已有剥离和消息方法。类型依赖可通过分层加补点表示，不能把换一种图表示当作优先权依据。 |
| 反查同邻点与剥离 | Bressan 等 [定义 2.2、2.3](https://arxiv.org/pdf/2611.04900#page=11)对点和超边都使用相同关联邻域，并在[消去过程中合并同邻项](https://arxiv.org/pdf/2611.04900#page=16) | 同邻关系本身有先例。该消去过程会合并名字，本页配额按不同名字计数。例如果有两个同邻对象且需求恰为二，直接合并会丢失一份支撑。仍须区分静态压缩与插后承诺。 |
| 检查常数时间上界 | [动态聚合查询模型](https://arxiv.org/pdf/2607.23881#page=3)计空库更新的摊还时间。[星形半数证明](#star-quotas)只要求在固定死行上恢复短名单 | **候选贡献**为[合法根公式及动态入选](TYPE-KERNEL.md#half)。只对还有孩子的两个方向取较小配额，大的普通叶配额可逐项处理。记录后继序列的进入位置允许事后查询此前未入选的行。计费从预装完成后开始，只对全程无晋升的全局历史要求每步常数时间。 |
| 反查困难侧和反例 | Couto 与 Fernandes [命题 6](https://arxiv.org/pdf/2509.13584#page=19)给二部核动态归约。[Pătraşcu 定理 2](https://arxiv.org/pdf/1010.3783#page=4)和[路径矩阵](PATH-MATRIX.md#proof)提供下界来源 | [四类树障碍](TYPE-KERNEL.md#lower)与[双向线路](TYPE-KERNEL.md#wires)把这些界接到同一参数。候选增量包括一种端点折减何时消失的充要条件，即比较原最大值与单边或星折减后的整表最大值。实图测试排除了允许同邻组后的第一站直接返回的接线。 |
| 复核团枚举优先权 | Bagan、Durand 和 Grandjean [定义与定理 19](https://webusers.imj-prg.fr/~arnaud.durand/papers/BDGlongversion.pdf#page=25)覆盖带不等约束的自由连通无环查询 | [位置团](TYPE-KERNEL.md#clique)按使用编辑边的确切位置集拆分后，每一项都直接适用。线性预处理和常数延迟归已有理论。本项目给出具体的成员等价、拆分和验证。 |

**Search limits.** Searches included `false twins core maintenance`, `twin vertices k-core dynamic graph decomposition`, `dynamic bipartite core maintenance twin neighborhoods`, `fixed pattern core typed degree requirements arc consistency`, `multilayer core heterogeneous network`, `update dependent query maintenance` and `acyclic conjunctive queries inequalities constant delay`. Priority remains open for the joint cut under post-edit neighbourhood equality. The comparison does not exhaust restricted dynamic joins, vertex activation indices or unpublished work. [Formal coverage](TYPE-KERNEL.md#scope)

<a name="mixed-ports"></a>

## 15. 混合端口能否用同一张图分类？

**2026-12-16。** [定理与模型](MIXED-PORTS.md#result) · [English proof](../THEOREMS.md#mixed-ports)。检查对象是固定端口对合、允许零反向配额、插后同型同邻、只给一名代表和预装图。在线全局只计全阴性历史，成员计任意历史。下表按研究中遇到的问题记录。

| 检查点 | 对照原文 | 归属判断 |
|---|---|---|
| 将同型和多重角色改写成简单二部类型 | Bok 等[定义 4、命题 5](https://arxiv.org/pdf/2103.15214#page=7)处理含半边的局部双射覆盖。核的沿边递推与同邻消去见[上一轮](#type-kernel) | 覆盖与按副本匹配是已有工具。[每个子步保留同邻承诺及首次命中](MIXED-PORTS.md#cover)用于把正反两向、两种给表接口一起转移 |
| 单向项混入双向分量 | [多层核](https://fgullo.github.io/files/papers/CIKM17_MLCores.pdf#page=2)和[二部核命题 6](https://arxiv.org/pdf/2509.13584#page=19)分别提供度向量模型和动态困难实例。[Pătraşcu 定理 2](https://arxiv.org/pdf/1010.3783#page=4)给出静态查询下界 | **候选贡献**是[内部单向项连接所有循环和四种接法](MIXED-PORTS.md#switch)，连同[单步的本地与可达门槛](MIXED-PORTS.md#parallel)。尚未找到给出同一组读数的先行定理 |
| 阻止直接外推原成员下界 | [既有二部核算法](BIPARTITE.md#low)在较小配额为一时只用度数。原项目的[单向截断森林](QUOTA-FLOW.md#forest)只处理没有读取者的点 | 当源对没有第三类读者时，旧归约缺列。[较小配额为一时的外出项判据](MIXED-PORTS.md#online)及 $p-1$ 下界列为候选贡献，不能把 $p$ 一律当作门槛 |
| 双二边界 | [Couto 与 Fernandes 引理 22](https://arxiv.org/pdf/2509.13584#page=39)给出了生成森林和非树边端点的充要条件。[Pătraşcu 与 Thorup 定理 1](https://people.csail.mit.edu/mip/papers/unions/unions.pdf#page=2)给出增量连通性的最坏时间下界 | 最小连通子树判据直接引用。无承诺情形用试探和撤销。**候选贡献**是[一个同邻点下固定森林模拟和反向挂环](MIXED-PORTS.md#pair)，含单位外出资格 |
| 树问题的操作是否相同 | [Marked Ancestor Problems](https://tidsskrift.dk/brics/en/article/view/19279)的查询沿祖先方向。[最近有色后代](https://drops.dagstuhl.de/storage/00lipics/lipics-vol054-cpm2016/LIPIcs.CPM.2016.25/LIPIcs.CPM.2016.25.pdf#page=10)还涉及距离和动态着色 | 这里问包含自身的子树是否非空，只加永久标记。不移用这两种操作的下界。保留未决项 |
| 扩大团枚举适用域 | [Bagan、Durand 与 Grandjean 定理 19](https://webusers.imj-prg.fr/~arnaud.durand/papers/BDGlongversion.pdf#page=25)已给出含不等式的查询枚举界 | [按确切使用位置拆分](MIXED-PORTS.md#scope)是应用，常数延迟不报新结果 |

**Search limits.** Public searches included `mixed directed undirected graph k core multiple constraints arc consistency`, `graph covering local bijective semi-edge`, `incremental cycle detection cell probe lower bound`, `incremental marked subtree emptiness` and `dynamic dyadic range emptiness`. The cited results establish specific ingredients. This comparison cannot exclude equivalent formulations in constraint propagation, dynamic query evaluation, or incremental range searching. No first-in-literature claim follows. Recheck the one-peer case against any algorithm with the same preprocessing, worst-case and Boolean interface before upgrading it.

<a name="tree-probes"></a>

## 16. 固定树查询与同图三个读数

**2026-12-16。** [中文命题](TREE-PROBES.md#result) · [English proof](../THEOREMS.md#tree-probes)。本轮将读取地址预定的模型与一般自适应模型分开核对。前者允许更新自适应，查询地址可用公开树和当前操作序号，只问布尔值。

| 研究环节 | 接近的结果 | 归属与适用条件 |
|---|---|---|
| 把子树判空看作一维区间判空 | Mortensen、Pagh 与 Pătraşcu [第 4 个定理](https://people.csail.mit.edu/mip/papers/dyn1d/arxiv.pdf#page=4)给动态一维报告的更新查询权衡，[第 8 节](https://people.csail.mit.edu/mip/papers/dyn1d/arxiv.pdf#page=16)的下界处理大小比较的位探测 | 用 DFS 序化成区间是直接推论。位探测不直接给按字读取、只永久加标的判空下界。[首条路径留下记录、其余只递归一次](TREE-PROBES.md#upper)按查询所读字数给出上界 |
| 确认查询限制 | Brody 与 Larsen [非自适应定义及索引定理 1.1](https://theoryofcomputing.org/articles/v011a019/v011a019.pdf#page=6)允许自适应更新，其索引问题预装任意字符串组，更新选择下标 | 这里预装公开完美二叉树，查询族层叠且历史只增。任意字符串不能当作树的子树族。两者的预装信息也不同 |
| 检查固定树下界中的组合步骤 | [Hegedüs 与 Frankl 定理 1.6](https://arxiv.org/pdf/2307.14704#page=3)叙述已有斜集合对不等式。树上相反方向的祖先问题见[前轮](#mixed-ports) | 直接引用斜交界。**候选贡献**是[从多尺度段写入抽出同一时刻、同一条路径的集合对](TREE-PROBES.md#lower)，连同完美二叉树的固定查询次数紧界。完全自适应的固定树模型仍未决 |
| 将同一个查询放到三种结构上 | [Couto 与 Fernandes 引理 22](https://arxiv.org/pdf/2509.13584#page=39)给出 2-core 森林判据。Das 等[引理 1、2](https://arxiv.org/pdf/1601.06311#page=7)从插边公共邻域恢复新生极大团 | 旧工具可判定核心路径与新生数。[同图三问、局部加两点后冻结全部旧层号](TREE-PROBES.md#graph)列为候选贡献。区别于各建一张图实现同一谓词 |
| 反查一个新生时真正改变的统计量 | Das 等的[增量枚举](https://arxiv.org/pdf/1601.06311#page=7)涉及显式输出。项目已有[全局新生数超预算](TWIN-STREAM.md#birth)和[路径矩阵](PATH-MATRIX.md#proof)，下界来源为[Pătraşcu 定理 2](https://arxiv.org/pdf/1010.3783#page=4) | [任意行成为唯一新生团的观察点集合](TREE-PROBES.md#rows)列为候选贡献。此处查询指定点自初始以来的参与数是否增加，点名可变。未主张输出可常数时间写完，也未把读数下界移到全局计数 |

**Search limits.** Public searches included `incremental marked descendant subtree emptiness`, `nonadaptive queries dynamic prefix emptiness`, `1D dynamic range reporting cell probe lower bound`, `skew Bollobas set pairs` and `maximal clique per-vertex participation count dynamic lower bounds`. This review does not exclude related formulations in dynamic Boolean range queries, laminar set systems, adaptive dictionaries or clique centrality. The scoped candidates above carry no claim of established priority.

<a name="facet-rows"></a>

## 17. 一个新生解的长度与逐点参与数

**2026-12-16。** [命题和模型](FACET-ROWS.md#result) · [English proof](../THEOREMS.md#facet-rows)。以完整点名列表、局部累计差值和一个布尔位分开比对。仅把下表中明确限定的组合结论作为候选。

| 证明环节 | 最接近的先例 | 归属判断 |
|---|---|---|
| 极大团代换和局部统计 | [Maximal Cliques as a Normal Form，定理 3、4 与推论 3](https://www.mdpi.com/2227-7390/14/18/3352)讨论模块代换、分解表达式与顶点插入。引言也明确提出逐点参与次数 | 普通图的独立副本乘积是直接推论。局部统计问题本身已出现。本文允许无界模宽，按单条记录编辑后出现同邻代表，问相对预装态的差值 |
| 从新生找失效 | Das 等[引理 1、2 和定理 4](https://arxiv.org/pdf/1601.06311#page=7)及 [DynamicBC 定理 3](https://arxiv.org/pdf/1707.08272#page=3)处理增量枚举 | 不以变化敏感或删端点本身主张首创。[已有定高索引](LINK-INDEX.md#height)允许无界新生数。这里交换承诺，固定新生预算，允许高度增长。**候选贡献**为[空名字锐界与按点名最坏时间](FACET-ROWS.md#upper)，含失效和超限处理 |
| 逐阶支撑 | [广义核定理 2.1](https://arxiv.org/pdf/cs/0202039#page=2)和 [Nucleus 定义 3.1、3.2](https://sariyuce.com/papers/tweb17.pdf#page=6)给出单调剥离与团包含关系 | 项目已有[普通图一行](TREE-PROBES.md#rows)与[高秩提升](FROZEN-RANK.md#lift)。**候选贡献**为[原秩双缺口构造](FACET-ROWS.md#freeze)，用 $O(n^p)$ 显式规模保留任意矩阵的观察点，单新生零失效并冻结每阶任意统一单调联合规则 |
| 在线与跨模型 | [Henzinger 等定理 2.7](https://arxiv.org/pdf/1511.06773#page=14)给多项式预处理下的 OuMv 后果。[路径关联下界](PATH-MATRIX.md#proof)另有其自身来源 | 归约工具、离线或与求和均沿用已有方法。[指数界](FACET-ROWS.md#cost)是构造的推论，OMv 部分有条件。[逐图型约束](FACET-ROWS.md#models)中将同岸可共存的[失效单射](FACET-ROWS.md#rectangle)视为闭包定义的短推论。两新生下界不含同邻承诺 |

**Search limits.** Searched public sources for `maximal clique participation incremental maintenance OMv`, `dynamic maximal clique enumeration twin vertices modular decomposition`, `incremental maximal bicliques subsumed` and `dynamic hypergraph clique nucleus decomposition`. Checked the substitution, maintenance, peeling and OuMv statements above. Searches may miss work indexed under formal concept updates, dynamic maximal independent sets, link enumeration or implicit output representations. No priority claim follows from missing matches. Recheck these literatures before publication.

<a name="contact-filters"></a>

## 18. 交集形状、扩充规模与可保留的计算

**2026-12-16。** [中文命题](CONTACT-FILTERS.md#result) · [English proof](../THEOREMS.md#contact-filters)。此次分别核对三元组定义、形状计数、重复剥离和冻结归约。论文里的三角形、计数对象和输入规模会直接改变结论。

| 最接近的已有结果 | 本轮使用及归属 |
|---|---|
| Qin 等 [Truss Decomposition in Hypergraphs，定义 1–3](https://www.vldb.org/pvldb/vol18/p2185-qin.pdf#page=3) | 三记录两两相交且无公共点、按伙伴对计支撑和反复剥离均有先例。本文按支撑本身编号。另见[带交集下限的核](https://link.springer.com/article/10.1007/s00778-026-00985-5)，用点度和超边交叠共同限制子图 |
| Lee 等 [h-motifs 的图 2](https://arxiv.org/pdf/2003.01853#page=3)和 [The Fine-Grained Complexity of Counting Hypergraph Motifs，图 2](https://arxiv.org/pdf/2607.05040#page=4) | Venn 区域和按同构分类已有。后一预印本研究区域空非空模式下的静态总数及近线性分界。这里在等秩三元组中按交集**大小**分项，目标是能否用受限扩充让每次更新的旧剥离层号保持不变 |
| 项目已有[两臂扩充](UNIFORM-SEAL.md)、[稠密特例](UNIFORM-SEAL.md#exponential)及[升秩归约](FROZEN-RANK.md#lift) | **候选贡献**为每条辅助记录至多接触一个原点时，[线性点数的必要条件](CONTACT-FILTERS.md#limit)和[两组横截的充分性](CONTACT-FILTERS.md#count)，包括权重 $p+1$ 及共同删除次序。[局部指数](CONTACT-FILTERS.md#rows)是这个规模界和已有矩阵行的推论 |
| [项目已有交集型模拟](UNIFORM.md#intersection)、[旗标开关](TEMPORAL.md#truss)、[矩阵](TWIN-STREAM.md#matrix)及 [Henzinger 等定理 2.7](https://arxiv.org/pdf/1511.06773#page=14) | 把图点换成非空组保留相交关系是直接观察。**候选贡献**为[指定点对的稀疏安装与同色分批](CONTACT-FILTERS.md#sparse)同时保住目标形状计算、其他精确层号及总层号，并给出[条件指数和并行困难性](CONTACT-FILTERS.md#hard)。没有把零失效加强外推到所有形状 |

**Search limits.** Searched public papers for `hypergraph truss hyper-triangle support decomposition`, `weighted h-motifs exact intersection sizes Venn`, `hypergraph decomposition intersection bounds` and `loose triangles hypergraph truss padding`. Checked definitions and the different counting tasks above. Related work on set systems with prescribed intersections, private extensions and degree regularization may use different terminology. The comparison does not certify priority or exclude independent constructions. Recheck dynamic motif maintenance and reductions preserving core profiles before submission.

<a name="sparse-stream"></a>

## 19. 有限编辑历史与二部团的三、四门槛

**2026-12-16。** [中文命题](SPARSE-STREAM.md#result) · [English proof](../THEOREMS.md#sparse-stream)。核查从局部读数、极大解生成、历史长度和条件指数四条线进行。以下“候选贡献”均指有明确限制的命题组合。

| 证明环节 | 最接近的材料 | 本轮判断 |
|---|---|---|
| 先定位新生与失效 | Das 等 [DynamicBC 定理 3、引理 1](https://arxiv.org/pdf/1707.08272#page=3)及[引理 2](https://arxiv.org/pdf/1707.08272#page=4)在新边邻域枚举极大二部团变化。项目已有[闭合公式](BIPARTITE.md#closures)与[停止条件](BISTREAM.md#membership) | 端点邻域局部化、删点和中间矩形对应归为已知或直接推论。本文允许空岸。[令所有非平凡阈值保持不变](SPARSE-STREAM.md#stars)导出每点至多两次编辑，进而能把全程扫描费摊给每个合法前缀 |
| 再反查匹配的指数计数 | [Attribute Selection using Contranominal Scales 引理 1](https://arxiv.org/pdf/2106.10978#page=4)将二部诱导匹配对应到补关系的 contranominal scale。[Null Models for Formal Contexts](https://www.mdpi.com/2078-2489/11/3/135)说明此类概念数呈指数增长。另见项目[两快照编辑度](EDIT-DEGREE.md#charge) | 匹配选点与指数增长是已知工具。**候选贡献**为[回到最早入选编辑](SPARSE-STREAM.md#history)，把每一步预算变成任意当前面内编辑数的界，再用[短掩码及失效修复](SPARSE-STREAM.md#index)替代同邻代表。固定参数多项式预处理是关键 |
| 比对条件指数与代价口径 | [Kara 等命题 4](https://arxiv.org/pdf/1804.02780#page=3)对三角形计数已有更新 $1/2$ 与读出 $1$ 的联合障碍。[Henzinger 等定理 2.7](https://arxiv.org/pdf/1511.06773#page=14)提供矩形 OuMv 工具，[Pătraşcu 定理 2](https://arxiv.org/pdf/1010.3783#page=4)提供网络路径下界 | 指数、轻重分类和回滚不主张首创。[前缀计费](SPARSE-STREAM.md#trade)给出只读时收费与立即报告的不同上界，和[一新生矩形实例](SPARSE-STREAM.md#hosts)合用才得到这里的可行域 |
| 最后检查冻结承诺 | [Couto 与 Fernandes 命题 6](https://arxiv.org/pdf/2509.13584#page=19)以二部核为动态计算目标，项目[两新生行构造](FACET-ROWS.md#rectangle)已给局部增否下界 | **候选贡献**为[正则矩阵与不同观察接口](SPARSE-STREAM.md#hosts)在零失效、核及旧 Bitruss 层号同时冻结时实现三与四两个门槛。[抽样与承诺外处理](SPARSE-STREAM.md#lower)避免额外假设唯一命中。这里只主张条件下界，形式化范围见[审计](SPARSE-STREAM.md#scope) |

**Search limits.** Searched public sources for `dynamic maximal bicliques count per vertex`, `formal concept lattice contranominal scale induced matching`, `dynamic enumeration maximal bicliques single edge insertion`, `unique witness OMv` and `conditional lower bounds maintaining triangle count`. Checked the statements above. Further checks should cover incremental concept lattice algorithms with single-incidence changes, dynamic query evaluation under integrity constraints and unpublished work on bounded-output streams. No absolute priority claim follows.

<a name="ridge-stream"></a>

## 20. 初图、在线长度和余维一面编辑度

**2026-12-16。** [中文命题](RIDGE-STREAM.md#result) · [English proof](../THEOREMS.md#ridge-stream)。核查中发现查询维护文献已有高度相关的插入上界，因而把候选范围收窄到三个独立参数与冻结承诺的组合。

| 推导阶段 | 最近原文或项目证明 | 归属判断 |
|---|---|---|
| 从新生解读一次扩张 | Das 等[引理 1、2](https://arxiv.org/pdf/1601.06311#page=7)说明普通图插边与公共邻域极大团的关系。项目已有[固定预算小表](KNOWN-GAP.md#static)与[单新生行构造](FACET-ROWS.md#freeze) | [唯一新解与层号公式](RIDGE-STREAM.md#read)按直接推论处理。未触点的预存表让增否无需全程编辑度限制。固定长度时增否与精确查询的分离须合用下面的下界 |
| 先查交表、再查多元连接 | [Kopelowitz、Pettie、Porat](https://arxiv.org/pdf/1407.6755#page=6)研究动态集合交。[Atserias、Grohe、Marx 引理 2](https://arxiv.org/pdf/1711.03860#page=6)给出分数边覆盖界 | 轻重分解和连接界已有先例。[混合扫描](RIDGE-STREAM.md#join)把每次扫描投到两张只按在线插入计费的关系。所得上界是该连接界的应用 |
| 反查最接近的动态算法 | Abo Khamis、Kara、Olteanu、Suciu [定理 4.1](https://arxiv.org/pdf/2312.09331#page=9)维护插入型连接及其变化。其[第 18 页末段](https://arxiv.org/pdf/2312.09331#page=18)说明非空初图的计费方式。[Kara 等命题 4](https://arxiv.org/pdf/1804.02780#page=3)给出三角形查询的条件界 | Loomis–Whitney 型查询的满长度 $N^{1/p}$ 平均上界及平方根现象不主张首创。前文把初始元组数计入序列长度。本文分别计初图规模、预处理后的操作预算和同一余维一面的编辑度，不允许另加在线启动费 |
| 审查承诺和长历史 | [Henzinger 等猜想 1.1](https://arxiv.org/pdf/1511.06773#page=3)与[分块和见证归约](https://arxiv.org/pdf/1511.06773#page=15)，项目[单轮抽样](SPARSE-STREAM.md#lower)及[早先的全阶升秩](FROZEN-RANK.md#lift) | **候选贡献**为[复用坐标](RIDGE-STREAM.md#host)与[分层保护](RIDGE-STREAM.md#freeze)在 $O_p(n^2s^{p-2})$ 规模下同时实现唯一新生、零失效和全阶冻结。[按输出行支付未满批次](RIDGE-STREAM.md#lower)将曲线的条件下界延伸至长历史。已有分块、抽样和回滚不单列为贡献。见[迁移范围](RIDGE-STREAM.md#models)与[形式化边界](RIDGE-STREAM.md#scope) |

**Search limits.** Searched public papers for `dynamic set intersection reporting`, `dynamic simplex counting hypergraphs`, `Loomis-Whitney dynamic single tuple update`, `dynamic maximal clique enumeration insertion` and `unique witness OuMv`. Checked the cited full statements including the treatment of nonempty initial relations. Further priority checks should include degree-constrained join evaluation, recent work on online maintenance after preprocessing, and promise versions of dynamic conjunctive queries. A matched exponent is not by itself evidence of priority.

<a name="fork"></a>

## 21. 余维一面编辑度、历史容量及第三个新解

**2026-12-16。** [命题与输入](FORK.md#result) · [English proof](../THEOREMS.md#fork)。本次反查改变了候选范围。单新生有现成的逆向删除表述，普通图的相应历史量级也可由旧定理直接推出。

| 核查步骤 | 已有结果及可直接推出的部分 | 剩余问题 |
|---|---|---|
| [历史容量](FORK.md#capacity) | 倒放单新生历史，每次删掉的记录只属于一个极大团，即 Dochtermann 的 exposed circuit。[定理 3.1](https://arxiv.org/pdf/1812.08128#page=2)给出与线性商的关系。限制到最终面后仍有此性质，因每个局部补全可向全域补全。 | 一般固定 $K$ 容许多个极大补全。这里控制每个余维一面上的编辑数，并用递归种子界住所有历史项。 |
| $p=2,K=1$ | 最终面内的编辑图不含诱导 $2K_2$。否则在两条独立边中先插入一条时，后者两端都能单独加入，却不能共同加入。去掉孤点后至多一个非平凡连通分量。[Chung、Gyárfás、Tuza、Trotter 的极值定理](https://fanchung.ucsd.edu/mypaps/fanpap/106maxedges.pdf#page=1)已给出 $O(d^2)$，且有更好的常数。 | 不主张这一特例的阶或网格例子的首创性。本项目[按点限制度数](SPARSE-STREAM.md#history)也已处理普通图固定 $K$ 的量级。 |
| [分离两个解](FORK.md#seed)和[查漏](FORK.md#search) | [Das 等引理 1、2](https://arxiv.org/pdf/1601.06311#page=7)把图插边的新团定位在公共邻域。本项目已有[区分种子](KNOWN-GAP.md#static)和[按点编辑度构造掩码](SPARSE-STREAM.md#index)。从一对不相容点拆开两解也是直接推论。 | 关键在于无须扫描长解就取得障碍。只存初图前 $C+1$ 个缺项，用容量溢出保证可在常数点内找障碍，再只对小种子所需的编辑建表。 |
| [第三个解](FORK.md#bridge)、[剥离保护](FORK.md#freeze)、[升秩](FORK.md#lift)及[条件代价](FORK.md#cost) | [Henzinger 等定理 2.7](https://arxiv.org/pdf/1511.06773#page=14)提供预处理后在线向量对下界。[二部矩形](SPARSE-STREAM.md#lower)已有抽样隔离和即时计数分界。[任意点计数](FACET-ROWS.md#cost)已有相同指数，但查询点可变。 | 核查组合条件，编辑仅交于固定的 $p-2$ 点，零失效，至多三个新解，所有旧面支撑规则冻结。读数只需第三个新解是否存在，或最后读一次固定点的精确增量。 |

**候选贡献。** 对固定 $K$ 和 $p\ge3$ 在只限余维一面编辑度时的 $O_{p,K}(d^p)$ 历史容量及其在线用途。固定 $d$ 时的双解常数时间标识恢复，以及上述联合承诺下三新生的条件紧指数。已把单新生的逆向解释、普通图已知极值量级、通用种子法、OMv 与抽样工具分开归属。三个以上新解的[未决范围](FORK.md#scope)单列。

**Priority assessment.** Reversing a one-birth history deletes exposed circuits in [Dochtermann's terminology](https://arxiv.org/pdf/1812.08128#page=2). For ordinary graphs and one birth, an induced pair of independent edits inside a final clique would force two completions at the earlier edit. The [extremal bound for graphs without such a pair](https://fanchung.ucsd.edu/mypaps/fanpap/106maxedges.pdf#page=1) already gives the quadratic order. The candidates here concern higher ranks under a ridge bound and the online two-to-three transition under simultaneous restrictions on updates, losses and peeling. The sources reviewed do not establish priority.

**Search limits.** 检索了 exposed circuits、linear quotients 与 codegree、gap-free hypergraphs、bounded induced matching、incremental maximal clique maintenance、OMv 与 maximal cliques 等组合。原文定位见表。尚未穷尽代数中按生成元排序得到的度数界、特殊团族的数据结构、动态诱导四环和最近会议论文的引文网络。未找到覆盖整个命题的文本仍不能确立学术优先权。

<a name="sections"></a>

## 22. 低阶共现、原始支撑和在线极大面读数

**2026-12-16。** [读数与输入](SECTIONS.md#result) · [English proof](../THEOREMS.md#sections)。把“给定共现信息后能否恢复”“能否从编辑历史高效维护这种信息”“支撑剥离之后能否区分”分别核查。

| 检查环节 | 既有依据 | 此处需要额外证明的部分 |
|---|---|---|
| [纯静态重建](SECTIONS.md#rank) | Dourado、Protti、Szwarcfiter [综述第 4.1 节](https://ftp.gwdg.de/pub/EMIS/journals/EJC/Surveys/ds17.pdf#page=15)定义高阶共现与共形性。[Boros 等定理 2.8](https://arxiv.org/pdf/2309.00098#page=9)讨论普通共现图。这里给出从一阶到指定阶的全部点集，保留短面。 | 从至多 $K$ 个极大面选出至多 $K$ 个障碍点是直接推论。单纯形与其边界的低阶一致同样属于基础事实。新增核查的是在[同一初图两段历史](SECTIONS.md#pair)中达到阶数界，并[同时保护各阶剥离](SECTIONS.md#ice)。 |
| [一个整数读数](SECTIONS.md#score) | [Alon 定理 1.2](https://web.math.princeton.edu/~nalon/PDFS/null2.pdf#page=1)的网格非零思想可用于所有差多项式的乘积。Axenovich、Caro、Yuster [研究边和区分标号](https://math.haifa.ac.il/raphy/papers/global-sum-dist.pdf#page=1)，对一条边求点权之和。 | 此处给原图点赋权，每个面取权重之积，再对一行中的面求和。非零原理和逐变量试值不单列贡献。需证明预装图能给出多项式个候选行，以及仅到 $K-1$ 阶时怎样用当前记录补全。 |
| [交叠代价](SECTIONS.md#cells)与[计数互换](SECTIONS.md#switch) | [Das 等引理 1、2](https://arxiv.org/pdf/1601.06311#page=7)给普通图插边的公共邻域定位。项目已有[静态小表](KNOWN-GAP.md#static)、[历史容量](FORK.md#capacity)与[单步扩张读数](RIDGE-STREAM.md#read)。[Henzinger 等定理 2.7](https://arxiv.org/pdf/1511.06773#page=14)是条件下界来源。 | 核查的是按已知解的成员模式选最短乘积，以及在 $K=p+1,d=1$ 时双向转换 $B$ 和 $c_p$ 的加性代价。计数不含剥离，也不要求事先提供全部旧解、全部点参与数或更新后的新解表。 |

**候选贡献。** 在[规定模型](SECTIONS.md#scope)内保留三个组合命题。其一是允许访问当前记录时固定加权和与变长新解标识的等价。其二是交叠敏感的恢复算法和以换点唯一性为关键的未加权计数双向归约。其三是在零失效和全阶冻结下实现静态阶数的两个边界例。高阶共形性和多项式区分工具不作首创主张。

**Priority assessment.** Reconstruction from co-occurrence sections has a substantial literature. The candidates concern the extra online access, exact additive costs and frozen realizations. The two histories prove a limit on pure current sections only. The exponent gap for unrestricted rank three remains open.

**Search limits.** 查过 k-section、k-conformal hypergraphs、bounded facets、reconstruction from skeletons、bounded intersections、sum-distinguishing labelings、polynomial identity testing、dynamic clique counting 与 incremental maximal cliques。尚未系统覆盖单调布尔函数学习、群测试的加权查询模型、数据库聚合编码和所有非英语文献。核查只支持候选标签。

<a name="couples"></a>

## 23. 激活图、承诺查询与固定 OR 表

[命题表](COUPLES.md#result) · [English proof](../THEOREMS.md#couples) · [迁移与审计范围](COUPLES.md#scope)

| 核查对象 | 最接近的基础 | 本次如何划界 |
|---|---|---|
| [固定图](COUPLES.md#graph) | [Füredi 首页](https://users.renyi.hu/~furedi/PUBS3/furedi_153_r-cover-free.pdf#page=1)讨论无覆盖族。[Das 等引理 1、2](https://arxiv.org/pdf/1601.06311#page=7)定位插边新团。 | 两条的并不能覆盖第三条是已有性质。三元线性族满足它是直接推论。结合[本项目历史容量](FORK.md#capacity)后才得到不依赖解长的标识转换。 |
| [遗漏修补](COUPLES.md#repair)、[计数拆分](COUPLES.md#degree)与[匹配条件](COUPLES.md#filter) | [Kopelowitz、Pettie、Porat 首页](https://web.eecs.umich.edu/~pettie/papers/DynamicSetIntersection.pdf#page=1)维护动态集合交报告。[Abboud 等第 1.2.1 节](https://arxiv.org/pdf/2611.39095#page=4)分析有 VC 维限制的 OMv。 | 激活邻域是一个动态集合与固定集合的交。这里查询有命中上限，空矩形仅在两侧各自点不交的元组上受限，$k$ 可增长。条件不等于有界 VC 维。极大匹配覆盖、日志回放各自不主张首创。 |
| [实体宿主](COUPLES.md#host)与[冻结](COUPLES.md#ice) | [Henzinger 等定理 2.7](https://arxiv.org/pdf/1511.06773#page=14)给出 OuMv 下界。项目[已有构造](FORK.md#cost)也用行抽样。 | 条件下界工具、隔离抽样和回滚均已使用。新增约束是把关系实现成跨侧点对的合取，在匹配条件下同时实现命中读数、零失效以及所有阶旧面规则冻结。 |
| [固定 OR 表](COUPLES.md#load)和[同图分离](COUPLES.md#random) | [Csirmaz、Ligeti、Tardos 定理 2](https://www.renyi.hu/~tardos/erdospyber.pdf#page=4)给出局部双团覆盖和分割的一般界。[Brody、Larsen 首页](https://theoryofcomputing.org/articles/v011a019/v011a019.pdf#page=1)研究非自适应动态数据结构。 | 一般 $O(s/\log s)$、按模式分块和覆盖计费属于既有基础。这里要求每条边由点许可矩阵中的 $p^2$ 项同时决定，并要求同一关系可快速在线筛选。固定 OR 表比一般非自适应模型更受限。 |

**候选贡献。** 保留三个窄命题。第一，按距离修补的双向代价和扣除不相交邻居后的精确计数恒等式。第二，带命中上限和匹配条件时的确定性最坏时间及三元冻结子类的条件紧指数。第三，同时给出该匹配条件、点对合取表示、冻结宿主和最坏局部覆盖量级的存在性。未确认全球首创。

**Priority assessment.** The local biclique bound and the cover-free property are established. The candidate separation requires a restricted tuple representation and a faster algorithm on the same instances. The OMv bound is for the promised class, with different witnesses.

**Search limits.** 检索了 dynamic set intersection reporting、incremental maximal clique enumeration、structured OMv、bipartite independence number、local biclique cover、OR circuit lower bounds、non-adaptive dynamic data structures 和 cover-free families。还需追查承诺版邻域报告、半群数据结构、数据库连接的受限输出，以及有禁矩形条件的在线布尔乘法。

<a name="windows"></a>

## 24. 从新生数和奇偶位恢复新解

[候选定理](WINDOWS.md#result) · [七种图的条件](WINDOWS.md#scope) · [English proof](../THEOREMS.md#windows)

| 命题 | 核对过的邻近原文 | 归属与区别 |
|---|---|---|
| [诱导投影](WINDOWS.md#trace)与[计数解码](WINDOWS.md#count) | [Meeks 第 1 节](https://drops.dagstuhl.de/storage/00lipics/lipics-vol063-ipec2016/LIPIcs.IPEC.2016.22/LIPIcs.IPEC.2016.22.pdf#page=1)用判定接口枚举小见证。[Angluin、Chen 第 1 节](https://www.jmlr.org/papers/volume7/angluin06a/angluin06a.pdf#page=1)查询指定点集是否包含隐藏超边。[Naor、Schulman、Srinivasan 第 2 页](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/splitters.pdf#page=2)给出通用集合的标准定义。 | 投影取极大项与点集分离工具是基础。子图新生数没有直接指出哪个原解被保留，还可能因取交而合并。关键是从所有测试超集的答数、整个初图和少量局部记录推回漏解种子。 |
| [支撑奇偶](WINDOWS.md#parity)与[末阶接口](WINDOWS.md#single) | [Bshouty、Mazzawi 第 1 页](https://arxiv.org/pdf/1001.0405#page=1)用加性查询重建有界秩加权超图。[Canteaut 第 10.3.1 节](https://who.paris.inria.fr/Anne.Canteaut/MPRI/rm.pdf#page=9)给出 Reed–Muller 码最小距离。 | 非零低次多项式有常数比例非零点、按条件期望消除随机性都不列为贡献。这里的候选行可稠密，数量受预装图和插入限制控制。固定的同一组子流要处理所有将来触发点，每个实例只能返回一位。 |
| [直接动态下界](WINDOWS.md#cone) | [Hanauer、Henzinger、Hua 摘要与问题定义](https://drops.dagstuhl.de/storage/00lipics/lipics-vol221-sand2022/LIPIcs.SAND.2022.18/LIPIcs.SAND.2022.18.pdf#page=1)讨论四点子图计数及指定边查询。[Henzinger 等定理 2.7](https://arxiv.org/pdf/1511.06773#page=14)给出 OuMv 条件下界。 | 与本项目[单全邻点](FORK.md#freeze)逐项对照。重复加点要保持存活对象的下闭包，才能覆盖任意固定选阶的异或。仅靠原有整数计数下界不能推出奇偶下界。 |
| [静态与并行分离](WINDOWS.md#parallel) | [Goldberg、Roth 第 1 页](https://drops.dagstuhl.de/storage/00lipics/lipics-vol261-icalp2023/LIPIcs.ICALP.2023.68/LIPIcs.ICALP.2023.68.pdf#page=1)研究按模式参数化的模二子图计数。[PARITY 电路下界定理 1.1](https://people.csail.mit.edu/rrw/cs294-2018/ac0-switching-lemma.pdf#page=2)是已知基础。 | 二项式模二与常深电路障碍均已知。这里固定模式大小，考察含指定新记录的面，给出零失效、单新生、全阶旧位冻结且任意非空固定选阶都能携带奇偶的实例。 |

**候选贡献。** 在原秩、原新生上限和原编辑度下，从确定性预选的对数个诱导子流实现计数到标识的归约。另保留同预算的一位支撑归约，以及在线条件下界与显式并行分离的冻结构造。没有把有限检索当作全球首创的证明。

**Priority assessment.** The online claim combines promise preservation, a fixed nonadaptive family of restricted instances, sparse local records and decoding of unbounded faces. The circuit separation fixes the motif sizes and varies the explicit preload. Neither claim follows from comparing exponents alone.

**Search limits.** 检索过 inclusion oracle、randomised enumeration of small witnesses、hidden hypergraph additive queries、edge-detecting queries、universal sets、low-degree Boolean polynomials、dynamic parity subgraph counting、incremental maximal clique maintenance 和 parity of induced subgraphs。下一轮需对照群测试中的放宽答复模型、在线自归约、带建议的枚举复杂度和数据库中受限输出的动态聚合。

<a name="tensor-batch"></a>

## 25. 从极大面到动态乘法表

**候选贡献。** [一般流的最坏更新定理](TENSOR-BATCH.md#result)限定简单均匀超图、预装后逐条插入、固定新生上限和余维一面编辑度、允许失效、确定性多项式预处理。优先权问题是如何把历史极大面的快照编译成适合矩阵乘法的固定行，从而对一般三元输入取得 $O(N^{0.6635})$，并把同一方法延伸到高阶。没有把 $3.957$、张量求导、重轻划分或分批本身归给本项目。

| 证明步骤 | 已有结果与定位 | 本项目的处理 |
|---|---|---|
| [固定行](TENSOR-BATCH.md#boxes)和[解码](TENSOR-BATCH.md#decode) | Das 等[引理 1、2](https://arxiv.org/pdf/1601.06311#page=7)刻画普通图插边时的新解。项目此前的[历史容量](FORK.md#capacity)和[修复](COUPLES.md#repair)已给出小表。 | 点按常数多个集合的成员位分组、有限子集和编码均按常规方法处理。候选增量是利用行产生时的新解，剔除当时已插入的混合记录，使所有未来不相交查询都具有常数个积的精确表示。 |
| [调度](TENSOR-BATCH.md#schedule) | Kara 等[按度分区与辅助视图](https://arxiv.org/pdf/1804.02780#page=3)研究动态三角形计数。 | 这里由面内容量把轻点的初图度换成最长新解的界。重表还必须接收轻点行。延迟一批发布是通用技术。 |
| [三元全表](TENSOR-BATCH.md#product) | Chan、Itakura、Ma、Yu [引理 2.3](https://arxiv.org/pdf/2611.06813#page=3)、[引理 2.4](https://arxiv.org/pdf/2611.06813#page=4)、[定理 2.6 和推论 2.7](https://arxiv.org/pdf/2611.06813#page=5)及[参数](https://arxiv.org/pdf/2611.06813#page=6)给出等差编码、交换和分组乘法。Wang 等[命题 38](https://arxiv.org/pdf/2611.37796#page=38)另给四面体张量的次四次电路界。 | 两个静态问题的原始输入有别。文中给出对偶数组嵌入和两次矩阵乘法，按已有算术方法的推论归类。三元超团猜想不能用作这里的下界。 |
| [三元指数](TENSOR-BATCH.md#triple)和[高阶指数](TENSOR-BATCH.md#higher) | [Baur–Strassen](https://web.vu.lt/mif/s.jukna/tropical/Baur-Strassen.pdf#page=1)给出同时求偏导的方法。[Uznański 定理 1.1](https://arxiv.org/pdf/2610.10494#page=2)给出矩形乘法指数。 | 求导直接展开，矩形界照引。新推导是按本模型的更新预算选取输入规模和块长。[审计边界](TENSOR-BATCH.md#scope)分开列出外部算术依据和 Lean 证明。 |

**Search limits.** 本轮检索 dynamic maximal hypercliques、change-sensitive maximal clique maintenance、incremental hyperclique enumeration、3-wise matrix product、hyperclique tensor contraction、weighted graph tensors、dynamic triangle counting。核对截至 2026-12-17 可访问的上述原文。新算术输入是 2026 年预印本，尚未独立验证其证明。仍需追踪后续修订、批量集合交查询和动态多路连接中的等价表述。未在这些来源中定位到同一动态定理，不能由此断言首创。

<a name="blend"></a>

## 26. 单纯形与交集三角形联合剥离

**候选贡献。** 在同一批无标签的 $p$ 均匀记录上，[两项支撑同时达标](BLEND.md#result)所给出的复杂度跳变、[低秩单层冻结](BLEND.md#unit)，以及较大交集门槛下分别冻结所有旧面支撑和交集层号的加强。多项需求、超图的两种三角形和动态 Truss 本身都有先例。

| 独立核查项 | 最接近的来源 | 归属与差别 |
|---|---|---|
| 联合最大解 | [Azimi-Tafreshi 等首页](https://arxiv.org/pdf/1405.1336#page=1)要求逐类度数。[Oettershagen 等定义 1 与定理 1](https://arxiv.org/pdf/2309.11843#page=3)以单调边性质定义核。[FirmTruss 定义 1、5、6](https://www.vldb.org/pvldb/vol16/p505-behrouz.pdf#page=4)要求跨层支撑。 | 多条件剥离和最大解的存在均属已有方法。用两类见证定义一个布尔测试本身是直接应用。 |
| 两类见证 | [Nucleus 定义 3.1–3.2](https://sariyuce.com/papers/tweb17.pdf#page=6)用团的包含关系。[Qin 等定义 1](https://www.vldb.org/pvldb/vol18/p2185-qin.pdf#page=2)及[定义 2、3](https://www.vldb.org/pvldb/vol18/p2185-qin.pdf#page=3)给出交集三角形和支撑。 | 各自门槛一的局部判据来自单个见证能自支撑。两者共用同一批仍活记录时，必须另证能同时闭合。[单位门槛的替换证明](BLEND.md#unit)使用旧单纯形提供的两个交集伙伴。 |
| 动态双支撑超图 Truss | Wang 等 [Parallel Truss Maintenance Algorithms for Dynamic Hypergraphs，定义 1–2](https://qiangshenghua.github.io/papers/cocoon24full.pdf#page=3)及[定义 3–4](https://qiangshenghua.github.io/papers/cocoon24full.pdf#page=4)区分内、外三角形，并维护两个门槛。 | 该文在点对和顶点上计内外支撑，外支撑条件允许使用两端点。本项目在超边上计全部 $p$ 子记录与三超边无公共点的见证。[点对门](BLEND.md#ports)与[实体接线](BLEND.md#geometry)必须证明无额外支撑。 |
| 读数代价 | 项目已有[长度下界](RIDGE-STREAM.md#lower)、[接触扩充](CONTACT-FILTERS.md#rows)和[第三个新生](FORK.md#cost) | 新成员位的时间曲线是低秩等式与已有长度定理的推论。[第三个新生同时冻结交集](FORK.md#scope)是两种已写构造的直接组合。均不另列首创。 |
| 从已有困难性转移 | [Couto 与 Fernandes 命题 4](https://arxiv.org/pdf/2509.13584#page=15)及[定理 21](https://arxiv.org/pdf/2509.13584#page=37)已有普通 Truss 归约和反馈。项目已有[带键电路](KEYED.md#compiler)、[单点接触冻结](CONTACT-FILTERS.md#count)和[形状模拟](CONTACT-FILTERS.md#sparse)。 | [编译步骤](BLEND.md#compiler)复用前述成果。[备份与点对补偿](BLEND.md#backup)让旧记录单独按单纯形剥离时有支撑，联合剥离时却不能取用备份。[分开冻结](BLEND.md#freeze)对所有统一面谓词和通过判据的交集坐标成立。 |
| 并行与在线 | [奇偶下界](https://johanhastad.se/largesmalldepth.pdf#page=2)和 [Henzinger 等定理 2.7](https://arxiv.org/pdf/1511.06773#page=14) | [复杂度应用](BLEND.md#cost)中使用的下界工具和平方根指数已有先例。候选部分是同一物理插入上实现的限制组合。[验证范围](BLEND.md#scope)区分 Lean、有限检查和手证。 |

**Search limits.** 检索 joint hypergraph truss peeling、hyper-triangle support simplex insertion、coface joist truss、inner outer support dynamic hypergraph truss、FirmTruss、multiplex k-core、P-complete truss maintenance。检查了上述公开原文中被剥离的对象、见证、量词和动态任务。尚需排查其他术语下的耦合超图核、受限局部一致性和多层交集支撑算法。未在上述来源中找到同一结论，不据此宣布全球首创。

<a name="rank-switch"></a>

## 27. 单位门槛下的秩分界和指定目标

**候选贡献。** [结果表](RANK-SWITCH.md#result)区分存在例、指定旧位和任意旧位。首层冻结时的五阶分界与全部面测试冻结时七阶起的指定目标归约是两项不同主张。后者给出充分条件，尚无七阶必要性的证明。

| 复查对象 | 先例与本次增量 |
|---|---|
| 见证定义与联合测试 | [Qin 等定义 1](https://www.vldb.org/pvldb/vol18/p2185-qin.pdf#page=2)给出超边交集三角形。[Wang 等定义 3–4](https://qiangshenghua.github.io/papers/cocoon24full.pdf#page=4)已经研究动态双支撑，但其内外支撑在点对上计算。沿用[上一轮对照](#blend)，两种支撑各自的定义、同时要求多项达标、维护双门槛均不列首创。 |
| 五阶分界 | [旧替换证明](BLEND.md#unit)只排除了三四阶。[五阶例](RANK-SWITCH.md#five)需要同时解决旧单纯形覆盖和交集三角形的共点障碍。六个点恰好能分成三对，重复使用同一补点使该划分仍有公共点。候选命题为单纯形首层不变时首次可能旧晋升的确切阶数。 |
| 反馈与单边编辑 | [Couto 与 Fernandes 命题 4](https://arxiv.org/pdf/2509.13584#page=15)和[定理 21](https://arxiv.org/pdf/2509.13584#page=37)已有 Truss 与逻辑反馈归约。项目已有[点对线](BLEND.md#geometry)和[较高门槛的备份](BLEND.md#backup)。本次[两点相交](RANK-SWITCH.md#switch)、[关闭时的漏点界](RANK-SWITCH.md#off)使门槛降到一，[分阶证书](RANK-SWITCH.md#freeze)保证每个单独面测试不变。 |
| 复杂度与边界 | [Henzinger 等定理 2.7](https://arxiv.org/pdf/1511.06773#page=14)与[奇偶下界](https://johanhastad.se/largesmalldepth.pdf#page=2)提供工具。[归约](RANK-SWITCH.md#cost)增加的限制是同一更新、单位门槛、分开冻结、一次新生且零失效，以及查询指定旧记录。[验证范围](RANK-SWITCH.md#scope)明确端口自身会晋升，无法由此推出全局困难性。 |

**Search limits.** 补查 hypergraph truss hyper-triangle simplex joint peeling、hyperedge intersection support maintenance、multidimensional k-truss AND、multiplex core percolation、interdependent hypergraphs peeling P-complete、dynamic truss OMv。复核上述定义、复杂度命题和仓库已有推论，未定位到同一承诺下的秩界。耦合核、关系一致性、其他名称下的受限更新仍需排查。此处的首创性判断是限域核查结果。

<a name="quiet"></a>

## 28. 单位门槛下从全程零变化到线性晋升

**候选贡献。** [首个成功步定理](QUIET.md#result)将旧表、受限新生面、单独冻结、单位门槛、全程零变化和三种输出放在同一归约中。区分零和线性多条晋升是直接放大推论。只把这些限制同时成立的归约列作候选。

| 已有部分与原文位置 | 需要另证的差别 |
|---|---|
| [Qin 等定义 1](https://www.vldb.org/pvldb/vol18/p2185-qin.pdf#page=2)按超边交集定义三角形。[Wang 等定义 4](https://qiangshenghua.github.io/papers/cocoon24full.pdf#page=4)在顶点对上同时要求内、外支撑。 | [端口](QUIET.md#site)在超边上用单纯形与无公共点三角形，要求两者同时存活。多需求的定义与各个见证均已有来源。 |
| [Couto 与 Fernandes 定理 21 及证明](https://arxiv.org/pdf/2509.13584#page=37)已有普通图全 Truss 层号增量维护的 OMv 非有界性。回接输出使电路值为零时每步只改变常数条边的层号。 | 反馈和全负历史的思路已有先例。[三面端口](QUIET.md#contact)及[直连读取门](QUIET.md#compiler)使整个联合成员集在负例中完全不动。普通图的全层号与这里的超图联合位是不同的维护对象。 |
| 本仓库的[带键系统](KEYED.md#compiler)已有负例冻结，[高门槛联合剥离](BLEND.md#backup)已有全局判定，[单位端口](RANK-SWITCH.md#scope)只传指定目标。 | [分阶冻结](QUIET.md#freeze)配合三点相交同时实现单位门槛和全局读数。七至九阶有有限证书，六阶的全部面承诺无法照搬。[审计界限](QUIET.md#scope) |
| [Henzinger 等定理 2.7](https://arxiv.org/pdf/1511.06773#page=14)与[奇偶下界](https://johanhastad.se/largesmalldepth.pdf#page=2) | [复杂度推论](QUIET.md#cost)继承下界工具。复制根输出、零与线性间隙、旧晋升必用新记录均不另报首创。 |

**Search limits.** 复搜 dynamic hypergraph truss maintenance bounded P-completeness、incremental truss unboundedness OMv、hyper-triangle hyperedge insertion maintenance、peeling support collective changes，并复读上述定义和定理 21 的反馈证明。尚未在这些来源中定位到同一冻结和零变化组合。其他输出敏感动态图下界，以及用不同术语表达的多层超图更新仍需继续核查。

<a name="five"></a>

## 29. 五阶的一步读数和连续维护

**候选贡献。** [五阶定理](FIVE.md#result)的具体增量是单新生单纯形下的[局部判据](FIVE.md#rule)、截断到三的精确读数、指定旧位与全局旧位的常深分离，以及单步旧晋升预算从二升至三时的在线条件下界。全部面支撑测试分别冻结时也实现了五阶首次晋升。

| 对照项 | 已有工作与需另证之处 |
|---|---|
| 交集支撑和双门槛 | [Qin 等定义 1](https://www.vldb.org/pvldb/vol18/p2185-qin.pdf#page=2)使用两两相交且三者无公共点的超边三角形。[Wang 等定义 4](https://qiangshenghua.github.io/papers/cocoon24full.pdf#page=4)在顶点对上计内外支撑。这里沿用既有定义和最大解方法。[旧单纯形替换](FIVE.md#transfer)和[八点有限分类](FIVE.md#trace)给出了特定秩的上界。 |
| 全局与指定 | 项目已有[混合类型图判据](MIXED-PORTS.md#result)和[有向配额分类](QUOTA-FLOW.md)区分两种输出。本轮在无标签均匀超图中实现 AC⁰ 与 P 完全的分离，无需同邻承诺。[两个端口](FIVE.md#blocks)及[面支撑证书](FIVE.md#freeze)同时保持全部单独读数。 |
| 负例上的变化量 | [Couto 与 Fernandes 定理 21](https://arxiv.org/pdf/2509.13584#page=37)的普通图全 Truss 维护已有反馈和常数变化的负例。项目的[高秩端口](QUIET.md#result)负例甚至没有联合变化。这里把计费限制为**进入联合解的旧记录数**，给出二条的局部上界和三条的条件困难性。 |
| 条件工具及复验 | [Henzinger 等定理 2.7](https://arxiv.org/pdf/1511.06773#page=14)与[奇偶下界](https://johanhastad.se/largesmalldepth.pdf#page=2)为[复杂度归约](FIVE.md#cost)所用。送入旧表、计数变化量、复制根输出以及总体与局部的区分本身均不列作首创。[验证边界](FIVE.md#scope) |

**Search limits.** 检索 dynamic k truss P complete membership update old table global local、incremental core truss OMv bounded change detection、hyper-triangle insertion uniform hypergraph peeling AC0、hypergraph truss maintenance unit support。复读上述定义与反馈归约，未在所查来源中定位同一输入承诺下的五阶判据。还需跟踪输出敏感维护和其他约束传播模型中的等价形式。

<a name="six"></a>

## 30. 六阶补全与统一秩分类

**候选贡献。** [分类表](SIX.md#result)中新增的是[九点端口](SIX.md#site)。它同时保持全局晋升的反馈条件与[全部独立面测试](SIX.md#freeze)。三条不属于任何单纯形的记录消去四点层号变化，且不进入联合解。结合[五阶上界](FIVE.md#rule)，六阶成为给正确旧表时全局晋升从一致 AC⁰ 转为 P 完全且排除 AC⁰ 的首个秩。量词限定为一次至多完成一个单纯形、冻结单纯形首层、两项单位需求。加强冻结承诺的实例达到同一界。

**逐项对照。** [STruD 的 joist 支撑](https://gdfm.me/assets/media/2021/02/strud-truss-decomposition-of-simplicial-complexes.pdf#page=2)给出单纯复形上的高阶剥离先例。[Qin 等定义 1](https://www.vldb.org/pvldb/vol18/p2185-qin.pdf#page=2)覆盖交集三角形定义。[Wang 等定义 4](https://qiangshenghua.github.io/papers/cocoon24full.pdf#page=4)在顶点对上区分内部和外部支撑。这些对象和支撑规则与同一批六元记录同时要求两类活见证有区别。[Couto 与 Fernandes 定理 21](https://arxiv.org/pdf/2509.13584#page=37)已用普通图 Truss 的反馈与小变化建立增量下界。本仓库[已有反馈归约](QUIET.md#cost)和 [OuMv 定理 2.7](https://arxiv.org/pdf/1511.06773#page=14)给出[复杂度推论](SIX.md#cost)，不重复主张这些工具的优先权。

**Search limits.** 追加检索 hypergraph truss simplex simultaneous peeling single insertion frozen support、joint peeling support P-complete dynamic OMv、mixed motif core。所查原文未定位到上述同一更新承诺下的秩分类。仍需排查以约束传播和多关系核为名称的等价结果。[核验边界](SIX.md#scope) · [独立复算](../scripts/check_six.py)


<a name="fan"></a>

## 31. 失效预算如何控制五阶联合晋升

**候选贡献。** [分类](FAN.md#result)连接两种输出。一次插入保持旧单纯形参与位且给定旧联合表时，五阶允许任意多个新单纯形。旧极大面失效预算从四到五，问全局晋升或新记录成员由一致 AC⁰ 变为 P 完全且排除 AC⁰。若再冻结第二层，两问在任意失效数下恢复一致 AC⁰。

| 对照来源 | 已有部分及本次需要补证的部分 |
|---|---|
| [Das 等第 4.3 节，普通图极大团增量枚举](https://arxiv.org/pdf/1601.06311#page=9) | 被包含的旧极大团是已有的变化读数。这里由[唯一补点](FAN.md#geometry)反推五个失效及第二层必变，再把失效预算用于另一个判定任务。 |
| [Qin 等定义 1](https://www.vldb.org/pvldb/vol18/p2185-qin.pdf#page=2) · [Wang 等定义 4](https://qiangshenghua.github.io/papers/cocoon24full.pdf#page=4) · [Hypergraph decomposition with intersection bounds](https://link.springer.com/article/10.1007/s00778-026-00985-5) | 分别核对超三角形、顶点对内外支撑、顶点度与超边交集约束。本文要求同一批记录既在完整单纯形中又有交集三角形。没有为交集或多种约束本身主张优先权。 |
| [本仓库单面判据](FIVE.md#rule) | 原证明排除含编辑记录的其他新面。此处[允许这些交集](FAN.md#trace)，证明[任意顺序撤去一个见证](FAN.md#strip)，从而得到[同时标记公式](FAN.md#rule)。 |
| [Couto 与 Fernandes 定理 21](https://arxiv.org/pdf/2509.13584#page=37) · [已有反馈编译](QUIET.md#compiler) | 小变化下的反馈和 OMv 工具已有先例。新增[八点构造](FAN.md#gate)同时限制完成数与失效数。[在线下界](FAN.md#cost)依赖 OMv 假设。 |

**Search limits.** 追加检索 incremental maximal clique subsumed enumeration、dynamic nucleus decomposition multiple cliques edge insertion、hypergraph joint peeling hyper-triangle simplex support、truss boundedness maintenance。所查来源中未定位到这组输入承诺与失效门槛。仍需排查多关系剥离和增量约束传播中的等价表述。仅按正文模型陈述，不将一般的单调性或最大固定点原理列作贡献。


<a name="causes"></a>

## 32. 同一批物理插入能同时实现哪些函数？

**候选贡献。** 最值得复查的是[同图定理](CAUSES.md#shared)。同一张全局平衡符号图上，每位只插一条共中心负边，三个指定读数在每个子集同时给出两个任意单调电路和一个带存在量词的单调函数。另列[七图型分别转移](CAUSES.md#models)和[小批次识别分类](CAUSES.md#result)。后两项有相当部分由已有归约组合而来，逐项保留来源。

| 已有工作 | 与本次结论的关系 |
|---|---|
| [Cheney 等综述，第 9 页](https://homepages.inf.ed.ac.uk/jcheney/publications/provdbsurvey.pdf#page=9) | 数据库溯源已有极小见证族和等价查询下的不变性。这里初图固定，只有可选记录参与极小化。保留全部子批次答案即可保留极小见证的逻辑沿用这一观点。 |
| [Goldsmith 等命题 3](https://downloads.webis.de/publications/papers/goldsmith_2008.pdf#page=5) · [定理 18](https://downloads.webis.de/publications/papers/goldsmith_2008.pdf#page=14) · [定理 19](https://downloads.webis.de/publications/papers/goldsmith_2008.pdf#page=15) | 冲突对加满足赋值的精确计数、单调公式的计数困难和给定列表遗漏问题都已有研究。[剥离的计数和枚举障碍](CAUSES.md#peeling)是实体保持极小集后得到的推论。极小真集、正证书和单调 DNF 的等价不主张首创。 |
| [K-Core Maximization，第 2 页](https://www.ijcai.org/proceedings/2019/0676.pdf#page=2) · [Couto 与 Fernandes，定理 21](https://arxiv.org/pdf/2509.13584#page=37) | 边预算内扩大核、动态维护的反馈困难均有先例。本次固定整个编辑列表，问每个正例是否含有小正例。三路读取须避免选择图的边干扰负度和辐条支撑。 |
| [平衡团定义 1、2](https://lijunchang.github.io/pdf/icde22-msbc-tr.pdf#page=3) · [经典 SAT 到 Clique](https://opendsa.cs.vt.edu/ODSA/StandaloneModules/20221201151101/html/threeSAT_to_clique.html) | 采用平衡符号和总大小，不附加阵营人数下限。文字相容性是标准工具。[单边选择](CAUSES.md#selector)、二部哨兵和同图隔离分别处理重复引用、矩形容量、共享开关。 |
| [并行 NP 查询](https://arxiv.org/pdf/1909.12211#page=7) · [多项式层次](https://theory.cs.princeton.edu/complexity/book.pdf#page=110) | 按准确肯定数消除伪猜测是一般方法。待复核[固定门槛、给正确小表和输入型门槛](CAUSES.md#oracle)对可变目标 Clique 的完整分类，尤其是其他名称下的极小证书大小判定。 |
| [Henzinger 等定理 2.7](https://arxiv.org/pdf/1511.06773#page=14) | 矩阵与向量对、写日志回退是已有工具。[在线推论](CAUSES.md#online)统一按可插记录数计，限制宽度二，允许给全对表并仅要求全假历史速度。[形式化边界](CAUSES.md#scope)另列。 |

**Search limits.** 检索 monotone formula prime implicants size、longest prime implicant、succinct abduction minimal witnesses、k-core maximization edge addition、signed graphs simultaneous k-core truss balanced clique circuit、database provenance minimal witnesses、largest minimal solution abduction 等。上述来源中未定位到相同三路共用星形编辑的表示命题。仍需核查数据库溯源、单调投影、极小解释和受限更新模型中的等价表述。未穷尽会议、学位论文及预印本，不能把未命中作为首创证据。


<a name="star-pair"></a>

## 33. 无符号星形插入与完整旧标签

**候选贡献。** [同步表示](STAR-PAIR.md#result)在同一无向简单图上把两个单调电路的答案同时等同于两张旧标签表的全局变化位，所有旧晋升限制为二到三，另留出可变目标团的验证器。每位两条同中心边在这个要求下最坏最优。进一步考察[八种目标组合](STAR-PAIR.md#patterns)。目前不把单个归约步骤分别列为首创。

| 对照原文 | 继承与增量 |
|---|---|
| [Li 等，核更新定理 1](https://ronghuali.github.io/PaperFiles/Efficient%20Core%20Maintenance%20in%20Large%20Dynamic%20Graphs.pdf#page=3) | 已知插边影响局限于较低端的核层。补出大团时低层不变是直接推论。[单边障碍](STAR-PAIR.md#barrier)用于核算表示所需总边数，另证明不同批次内会触发团的叶点在指定位上可交换。 |
| [Couto 与 Fernandes，定理 20](https://arxiv.org/pdf/2509.13584#page=35) · [定理 21](https://arxiv.org/pdf/2509.13584#page=37) | 原文已有输出反馈和增量 Core、Truss 的困难性。[反馈](STAR-PAIR.md#rings)依此使用。这里还要在同一普通图中排除其他层的晋升，逐条控制[辐条和开关](STAR-PAIR.md#truss)以及[选择边](STAR-PAIR.md#selector)。 |
| [先前的符号图构造](CAUSES.md#shared) · [旧稿](../paper/main.pdf) | 前者读指定点和边，后者研究冻结下的解族变化。本次把是否冻结本身作为两个独立可指定的布尔函数，允许两条边分步插入。 |
| [Goldsmith 等命题 3](https://downloads.webis.de/publications/papers/goldsmith_2008.pdf#page=5) · [The Complexity of Blocking All Solutions，第 7 页](https://arxiv.org/pdf/2502.05348#page=7) | 冲突对是已知方法。已有团阻断问题通过选择待删点排除大团。这里选择插入包，约束是两张层号表各自是否改变，没有删点预算。第二层量词本身不主张首创。 |
| [OuMv 定理 2.7](https://arxiv.org/pdf/1511.06773#page=14) · [此前的小表推论](CAUSES.md#online) | [在线下界](STAR-PAIR.md#online)仍按开关数计。收紧条件为固定五点、每次一条星边、全历史两表冻结。它来自表示构造与已知模拟的组合。[Lean 与实体复算范围](STAR-PAIR.md#scope)单列。 |

**Search limits.** 补查 core number change insertion edge、simultaneous k-core trussness clique prescribed labels、boundedness core maintenance truss、monotone circuit k-core edge insertion、clique interdiction polynomial hierarchy 等。尚未定位到同样的同步全表表示和分包最优性。仍需查图实现问题、带指定修改列表的逻辑归约、数据库视图更新及阻断问题中的同义模型。以上核查不能证明全球首创。


<a name="high-core"></a>

## 34. 三种读数共用输入时的边数

**候选贡献。** [精确总数](HIGH-CORE.md#result)比较同一组函数在星形和任意端点下表示所需的最坏边数，允许核数在任意层改变。每个输入包须非空且互不重叠。下界需要保留所有输入子集。$m\ge14$ 中的有限区间靠计算机检查，未宣称最小起点。

| 对照来源 | 既有部分与本次主张 |
|---|---|
| [Li 与 Yu，预印本定理 3.1](https://arxiv.org/pdf/1207.4567#page=3) · [K-Core Maximization，第 2 页](https://www.ijcai.org/proceedings/2019/0676.pdf#page=2) | 单边更新的层号局部性和给定边预算最大化核规模已有工作。[锁定晋升层](HIGH-CORE.md#align)的顶点版依赖已有现象。此处预算指在全部子集上同时表示指定函数的输入边数。要比较不同极小正例的见证，事件版不能直接假设顶点核数冻结。 |
| [Couto 与 Fernandes，输出反馈](https://arxiv.org/pdf/2509.13584#page=35) · [上一阶段](STAR-PAIR.md#result) | 反馈与分区域保护沿用先前构造。新增[把电路置于高层](HIGH-CORE.md#lift)和[用三个共用点读取四个限制值](HIGH-CORE.md#two)。布尔限制函数本身属于常用方法。 |
| [Golomb 尺与 Sidon 集](https://mathworld.wolfram.com/GolombRuler.html) | 标记差的性质已有研究。这里将其用于[统一选择七个编号](HIGH-CORE.md#family)，以[三个极小正例的合并约束](HIGH-CORE.md#merge)排除任意宿主中过多的单边输入。 |
| [时间局部支撑定义](https://arxiv.org/pdf/2309.11843#page=3) · [静态可达性下界](https://arxiv.org/pdf/1010.3783#page=4) | [同刻事件和在线推论](HIGH-CORE.md#time)沿用已知计数及仓库已有的[路径模拟](PATH-MATRIX.md#result)。重点是两张旧表作为全局读数时的统一证明。[审计边界](HIGH-CORE.md#scope)列出有限证明与 Lean 的划分。 |

**Search limits.** 查询 core number increase edge insertion、k-core manipulation incident edges target vertex、simultaneous representation monotone Boolean functions core truss clique、anchored k-core maximization、Golomb ruler 8 length 34 等。未定位到相同的总边数极值命题。仍需对照单调投影中的变量重用、网络可靠性中的耦合变量、图实现及约束增广问题。未穷尽全文数据库，未命中不能确立首创性。


<a name="single-input"></a>

## 35. 同一宿主上的逐位单条记录表示

**候选贡献。** [联合表示](SINGLE-INPUT.md#result)的量词是对任意两个空输入为假的单调电路和一个存在性验证器，先造一张宿主，再让所有输入子集在同一组星形记录上同时运行。比较指定域内两张完整旧表是否改变及目标团是否存在。$m$ 的数值下界直接来自输入约定。需要查新的是达到它的联合构造。

| 对照来源 | 已知内容、适用差异和待核部分 |
|---|---|
| Sun, Jia, Cheng, Huang, Yu, [A Unified Framework for Dense Subgraph Maintenance over Dynamic Bipartite Graphs](https://doi.org/10.1145/3786618) · [§3.2](https://www.comp.hkbu.edu.hk/~xinhuang/publications/pdfs/SIGMOD2026-BiCore.pdf#page=6) · [§5.3](https://www.comp.hkbu.edu.hk/~xinhuang/publications/pdfs/SIGMOD2026-BiCore.pdf#page=18) | **已核作者全文。** 第 6–7 页归约 Core、Truss、Nucleus、Bitruss。第 18–19 页算法 10–11、引理 3、推论 1–2 给出团包含图、更新过程与配额对应。该构造逐项转换维护问题。这里额外要求两个旧表变化位与团存在位在同一宿主上由同一组输入独立指定。 |
| [Bitruss Maintenance on Dynamic Bipartite Graphs](https://www.mdpi.com/2079-9292/15/22/5300) · [Incremental Maintenance of Maximal Bicliques](https://www.ece.iastate.edu/snt/files/2018/03/bicliques-tmscs18.pdf#page=1) · [仿射平面](https://opikhurko.warwick.ac.uk/AlgMet.pdf#page=49) | 个别维护任务和无四圈几何均已有研究。[单行选择](SINGLE-INPUT.md#selector)压缩了仓库原有多行版本。[输入斜格](SINGLE-INPUT.md#wing)与[配额隔离](SINGLE-INPUT.md#quota)要在同一图上成立。只比较两配额都至少二的表。单位配额障碍是直接推论。 |
| [结构平衡团定义 2](https://lijunchang.github.io/pdf/icde22-msbc-tr.pdf#page=3) · [Kim 等的正负度模型](https://arxiv.org/abs/2203.13712) · [已有指定对象构造](CAUSES.md#shared) | [符号图](SINGLE-INPUT.md#signed)按团总人数，负度用下限。Kim 等限制过多负边，不能直接等同。新比较范围为所有正配额和旧平衡三角支撑。 |
| Oettershagen 等，[定义 2](https://arxiv.org/pdf/2309.11843#page=3) 与 [定义 3](https://arxiv.org/pdf/2309.11843#page=4) · [同刻预算](HIGH-CORE.md#time) | 事件局部计数已有定义。[双日期构造](SINGLE-INPUT.md#time)每对至多一次，比较全半径事件表，团要求固定两日窗内每对出现。不能外推到顺时到达或指定单刻团。 |
| [输出反馈](https://arxiv.org/pdf/2509.13584#page=35) · [静态可达性](https://arxiv.org/pdf/1010.3783#page=4) · [OuMv](https://arxiv.org/pdf/1511.06773#page=14) | [八种判定与即时回答](SINGLE-INPUT.md#patterns)复用已知下界和[仓库归约](STAR-PAIR.md#patterns)，增加的限制是每位只有一条共用记录。没有新的底层通信或 OMv 下界。[形式化及测试边界](SINGLE-INPUT.md#scope) |

**具体差异。** [第 7 页的 Bitruss 转换](https://www.comp.hkbu.edu.hk/~xinhuang/publications/pdfs/SIGMOD2026-BiCore.pdf#page=7)以格和蝴蝶为两岸，配额为 $(k,4)$。补齐 $K_{2,r+1}$ 中唯一缺格会新增 $r$ 只蝴蝶，对应显式关联图中的 $4r$ 条新边。这个计数是定义的直接推论，只说明该转换不保持更新条数。本文的 $m$ 计原始记录，完全允许见证随之大量变化。它也没有给出更快的通用维护索引。

**Search limits.** 查询 “maintenance equivalence bi-core bi-truss k-nucleus”, “signed core positive negative thresholds balanced truss balanced clique”, “temporal graph core truss clique simultaneous maintenance frozen labels”, “biclique non-incidence reduction clique complement”。已核对 Sun 等作者稿对应的转换、引理和更新算法。仍需排查以其他术语表述的同图模拟及电路表示文献。若有相同的单记录联合表示，按直接覆盖或带限制推论重新归类。当前无学术首创性定论。

<a name="trace-budget"></a>

## 36. 已指定与未指定单记录输入的容量

**候选贡献。** [两个量词](TRACE-BUDGET.md#result)分别问给定形状能否通用，以及先给三个函数后最少需要多少条可选记录。拟主张的是超团共现与旧核缺度共同强制每个非空关联模式、该模式条件反向足够，以及由此得到的精确预算区间。单独的集合计数、剥离定义、编码和限制函数恒等式都有既有基础。

| 最近来源 | 与当前命题的关系 |
|---|---|
| Mancastroppa 等，[Hyper-cores，预印本第 2 页](https://arxiv.org/pdf/2301.04235#page=2) · [期刊](https://www.nature.com/articles/s41467-023-41887-2) | 该定义允许缩边并规定最小保留边大小。在 $r$ 均匀输入上把这个下限取 $r$，正是本文的诱导度。核模型沿用已有定义。[层号对齐与替换](TRACE-BUDGET.md#merge)扩展了仓库的[图版本](HIGH-CORE.md#merge)。 |
| Matoušek, [Bounded VC-Dimension Implies a Fractional Helly Theorem，第 2 页](https://link.springer.com/content/pdf/10.1007/s00454-003-2859-z.pdf#page=2) | 对偶打散函数、Venn 区域和等价类计数已有定义。本文仅要求非空下标模式，并且必须在指定根外。[从缺度见证推导这些模式](TRACE-BUDGET.md#cells)是需另查的环节。 |
| [编码教材 `22.4.1，Kautz–Singleton 构造](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/prev-ver/web-coding-book-Oct3-2023.pdf#page=422) · [Inan 等](https://arxiv.org/abs/1808.01457) | 多项式码与覆盖自由性已有。这里用二次多项式的截短求值。[分块测试](TRACE-BUDGET.md#codes)另保证一整块避开事后选择的输入，且本块正、负测试不会误触其他块。 |
| [Couto 与 Fernandes，输出反馈](https://arxiv.org/pdf/2509.13584#page=35) · Sun 等，[团包含图及更新](https://www.comp.hkbu.edu.hk/~xinhuang/publications/pdfs/SIGMOD2026-BiCore.pdf#page=19) | 使用既有反馈方法和仓库环网。[按交叠模式接入限制电路](TRACE-BUDGET.md#layout)、[隔离诱导度层](TRACE-BUDGET.md#degree)需要让所有编辑保持原始秩和共同根。已知维护转换单独不能给出这样的输入预算。 |
| [STruD，定义 3–4](https://www.isi.it/wp-content/uploads/2024/01/strud-truss-decomposition-of-simplicial-complexes_3442381.3450073.pdf) · Qin 等，[超三角形定义 1](https://www.vldb.org/pvldb/vol18/p2185-qin.pdf#page=2) | 单纯复形上的支撑与交集三角形是两类已有见证。[路径接入](TRACE-BUDGET.md#simplex)计算完整单纯形支撑变化，另用[先前保护](UNIFORM-SEAL.md)冻结交集支撑。没有把两种剥离等同。 |
| [静态可达性](https://arxiv.org/pdf/1010.3783#page=4) · [OuMv](https://arxiv.org/pdf/1511.06773#page=14) | [批次与在线推论](TRACE-BUDGET.md#cost)增加固定秩、共根和额外冻结限制，沿用既有模拟。[形式化与复验范围](TRACE-BUDGET.md#scope)列出其余纸面依赖。 |

**Search limits.** 检索 “dual shatter function hypercore k-core edge insertion clique”, “Kautz-Singleton cover-free families k-core graph updates peeling”, “hyperclique simplex support induced hypergraph core sensitivity monotone circuits”, “hypergraph core maintenance induced degree”, “simplicial truss decomposition”。已核相邻工作的定义与构造。检索未排除布尔网络实现、逆核数问题或集合系统文献中不同表述的等价命题。以上均为候选贡献，不作首创断言。

<a name="three-profiles"></a>

## 37. 同一批输入的三份精确计数

**候选贡献。** [定理](THREE-PROFILES.md#result)的限定是同一显式多部宿主、一位一条共享星边、所有子批次、三个独立验证器、两张正配额表分别仅一个旧对象可变，且增量与极大元新生均保计数、原极大元不失效。单独的阈值向量、SAT 计数和保计数的团归约都已有依据。

| 最近来源 | 与当前命题的关系 |
|---|---|
| Galimberti 等，[Multilayer Core Decomposition，§3](https://fgullo.github.io/files/papers/CIKM17_MLCores.pdf#page=3) · Behrouz 等，[FirmTruss，定义 5–6](https://www.vldb.org/pvldb/vol16/p505-behrouz.pdf#page=4) | 多层配额和跨层三角形支撑已有研究。本题按邻居部、第三点部区分各坐标，端点所在部免查。需另证[端点测试](THREE-PROFILES.md#support)。 |
| Sun 等，[§5.3](https://www.comp.hkbu.edu.hk/~xinhuang/publications/pdfs/SIGMOD2026-BiCore.pdf#page=19) · [本仓库单表定理](DIMENSION.md) | 关联图维护已有先例。仓库已有满足赋值与核变化的一一对应，旧 Truss 全域增量为两倍。新构造用[未定码额外坐标](THREE-PROFILES.md#code)避免失效，并用[度隔离](THREE-PROFILES.md#core)让三者共存。 |
| [保计数 CNF](https://cs.stanford.edu/people/trevisan/cs254-12/lecture05.pdf#page=2) · [#CLIQ 的双射构造，第 4 步](https://www.cs.umd.edu/users/gasarch/BLOGPAPERS/sharpclique.pdf) | [首真位置](THREE-PROFILES.md#choices)确保一个团对应一个赋值。只把联合实现列为候选。[计数和批次分类](THREE-PROFILES.md#cost)是推论。[核验范围](THREE-PROFILES.md#scope) |

**Search limits.** Searched for multipartite and multilayer cores, Pareto coreness, colorful trusses, number of cores, parsimonious SAT to clique and simultaneous core/truss maintenance. These sources do not by themselves establish the common-host count identity. A search under database provenance, skyline changes and counting in constraint systems remains useful.

<a name="arc-budget"></a>

## 38. 有向单弧包数量与宿主规模

**候选贡献。** [对数级节约](ARC-BUDGET.md#result)要求一张图对所有批次实现指定函数，允许任意端点的下界与同起点构造相配。这里度量的是物理输入弧数与宿主大小的权衡。没有把运行时间下界、D-core 或 D-truss 的定义列为新发现。

| 最近来源 | 与当前命题的关系 |
|---|---|
| Liao 等，[skyline coreness](https://www.vldb.org/pvldb/vol15/p1546-liao.pdf#page=3) · [Accelerating D-core Maintenance over Dynamic Directed Graphs](https://doi.org/10.1109/ICDE65448.2025.00058) | 不可比的入出度对和动态维护已有研究。这里用[配额反链](ARC-BUDGET.md#degree)分别实现限制电路。反向用[预先固定的测试函数](ARC-BUDGET.md#tests)和[分块合并](ARC-BUDGET.md#merge)限制一对配额能容纳的选择数。 |
| Luo 等，[Efficient Parallel D-core Decomposition at Scale](https://www.vldb.org/pvldb/vol17/p2654-luo.pdf#page=1) | 原问题求给定图的非空核。这里的 $K$ 是对一张宿主的**所有子批次**都能检测旧表变化的最小固定配额集合大小。它没有给出一般并行算法的工作量下界。 |
| Tian 等，[定义 1–3](https://www.vldb.org/pvldb/vol16/p2199-tian.pdf#page=3) · [七点 Paley 锦标赛](https://mathworld.wolfram.com/Tournament.html) | 沿用环流第三点模型和已知小锦标赛。只需直接检查七点图上的计数。[支撑隔离](ARC-BUDGET.md#support)要逐配额保持旧弧状态。 |
| Couto 与 Fernandes，[动态核和支撑](https://arxiv.org/pdf/2509.13584#page=35) · [仓库无向版](TRACE-BUDGET.md#result) | 沿用剥离电路与反馈的思路。无向层号对齐不能直接处理入出度反链。[复杂度转移及验证范围](ARC-BUDGET.md#cost)只适用于所列模型。 |

**Search limits.** Searched for directed skyline coreness, D-core and D-truss maintenance, transitive tournaments, monotone circuit representations and simultaneous clique/core/truss reductions. These checks leave open related lower bounds under other names, particularly monotone projections and encodings of graph queries. No exact leading constant or unconditional priority claim is made.

<a name="probe-cover"></a>

## 39. 覆盖全部批次的最少配额集合

**候选贡献。** [分类表](PROBE-COVER.md#result)固定一张图、初始旧对象和不交输入包。要对每个子批次检测是否有变化。拟主张的范围是单记录与固定多记录的复杂度分界、同一记录控制多路的实体实现、允许一的边界、可变维度的下标编码，以及用核层覆盖大团批次的分离。以下几种原理已有文献基础。

| 已有工作 | 已覆盖的内容及本次处理 |
|---|---|
| Li 等，[Theorem 1](https://ronghuali.github.io/PaperFiles/Efficient%20Core%20Maintenance%20in%20Large%20Dynamic%20Graphs.pdf#page=3) · [Parallel Algorithms for Core Maintenance，Lemmas 1–3](https://arxiv.org/pdf/1612.09368#page=3) · Hua 等，[Lemmas 3–4](https://qiangshenghua.github.io/papers/TBD2024.pdf#page=5)，[式 (3)](https://qiangshenghua.github.io/papers/TBD2024.pdf#page=6) | 单边变层位置及分组后能晋升多高已有结果。尤其 Hua 等按旧核数分组及统计新增 superior edges 给出上界。普通图上的单包区间界按已有思路处理。[第 3 节](PROBE-COVER.md#packets)直接用完整超边重证，并在极小批次逐包取交，导出选层算法与复杂度分界。 |
| Huang 等，[Lemma 3](https://www.comp.hkbu.edu.hk/~xinhuang/publications/pdfs/SIGMOD14.pdf#page=7) · [动态核与支撑中的反馈](https://arxiv.org/pdf/2509.13584#page=35) · [D-core skyline](https://www.vldb.org/pvldb/vol15/p1546-liao.pdf#page=3) · [时间事件核](https://arxiv.org/pdf/2309.11843#page=3) | 单条旧边的增幅、反馈、不可比配额与事件模型已有依据。这里[同时指定多个支撑层的响应](PROBE-COVER.md#support)，用[度数配额](PROBE-COVER.md#pairs)和[私有时间接线](PROBE-COVER.md#time)共用开关，并逐层排除干扰。[单位配额](PROBE-COVER.md#fringe)会使极小批次退化。 |
| Aaronson，[Quantum Certificate Complexity](https://www.scottaaronson.com/papers/certif.pdf) · [非自适应 NP 查询](https://arxiv.org/pdf/1909.12211#page=7) | [全否路径与分数覆盖](PROBE-COVER.md#cover)是证书与查询复杂度论证在隐藏响应上的应用。按最优权重抽样和取半数子集的例子属于通用覆盖论证，新的候选范围只涉及图上实现。查询次数不代表可见编辑的运行时间。并行计数猜测也是标准技术。 |
| Buchfuhrer 与 Umans，[Problem 1.1，回溯 Umans 的 Succinct Set Cover](https://users.cms.caltech.edu/~umans/papers/BU07.pdf#page=1) · [简洁 3SAT，`9.1，Theorem 9.3](https://eccc.weizmann.ac.il/resources/pdf/cohen.pdf#page=75) | 简洁覆盖与按地址读取公式均已有来源。[第 4 节](PROBE-COVER.md#family)给出所需的非空行版本。[下标电路](PROBE-COVER.md#index)、[锥提升](PROBE-COVER.md#cone)及[团报警](PROBE-COVER.md#alarm)要求每一列的语义由图的真实剥离保证。[审计范围](PROBE-COVER.md#scope)划分纸笔与形式化证明。 |

**Search limits.** Searched for dynamic core update bounds, inserted superior edges, batch hypercore maintenance, affected truss levels, monitoring subsets of thresholds, D-core skyline indexes, temporal edge cores, randomized certificates, equivalent subfamilies of monotone circuits and succinct set cover. The direct overlap on ordinary graph promotion intervals is credited above. The sources inspected did not settle the full fixed-probe optimization with graph-realized response columns. Further comparisons to test selection, database view selection and succinct hypergraph transversals remain relevant.

<a name="exact-probes"></a>

## 40. 固定剥离层上的团恢复与轮数

**候选贡献。** [模型与结论](EXACT-PROBES.md#result)固定同一张显式图的真实可查列，输入可取任意子批次。在这种约束下，目标只是一条记录补成团。拟保留的是标量度的“一问或无解”、同图固定与自适应代价的精确平移、各轮总查询数的末轮代价、按输入图型和预算编码区分的复杂度。两列扩展本身是短的布尔论证，优先核查它和图上实现的组合。一般的自适应优势、可辨识矩阵、完全树推进率、电路判定树困难性均已有先例。

| 来源与定位 | 重合点和仍须证明的部分 |
|---|---|
| Miao 等 [`4.2，式 (11)，归于 Hu 和 Cercone](https://iip.tongji.edu.cn/2009INS_MDQ.pdf#page=7) | 用不同决策类行对的差异属性求约简已有明确公式。[异答对覆盖](EXACT-PROBES.md#pair)直接使用它。这里相同行异答即不可解，另证明小预算退化和增加两列后的固定与自适应代价。 |
| Amireddy、Jayasurya 与 Sarma [Theorem 1.1](https://arxiv.org/pdf/2301.00136#page=4) | 可任选单调函数时，非自适应和自适应次数由交替次数及其对数决定。此处目标本身是单调的一位，在该文模型中一次足够。固定图的可用列可能没有这一个函数。故不能声称首次发现单调查询的指数差距。 |
| Gerbner 与 Keszegh [Theorem 3，Corollary 3.1](https://arxiv.org/pdf/1104.5098#page=7) | 完全树上固定每轮宽度、求路径或终点的对数推进率已有证明。[总预算公式](EXACT-PROBES.md#rounds)重证仅取末位的限制版本，采用标准整数平分，再分析恢复独立团开关时的两种末轮费用。 |
| Loff 与 Milovanov [Proposition 7，Theorem 10](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/LIPIcs.STACS.2025.66/LIPIcs.STACS.2025.66.pdf#page=4) · [Succinct Set Cover](https://users.cms.caltech.edu/~umans/papers/BU07.pdf#page=1) · [简洁 3SAT](https://eccc.weizmann.ac.il/resources/pdf/cohen.pdf#page=75) | circuit-DT 的 PSPACE 完全性和简洁输入下界归原文。[复杂度转换](EXACT-PROBES.md#depth)需要让不合法轨道输入只重复合法行，再保持同图代价。 |
| Li 等 [Theorem 1](https://ronghuali.github.io/PaperFiles/Efficient%20Core%20Maintenance%20in%20Large%20Dynamic%20Graphs.pdf#page=3) · Hua 等 [Lemmas 3–4](https://qiangshenghua.github.io/papers/TBD2024.pdf#page=5) · Huang 等 [Lemma 3](https://www.comp.hkbu.edu.hk/~xinhuang/publications/pdfs/SIGMOD14.pdf#page=7) | [标量交换](EXACT-PROBES.md#scalar)使用单记录晋升界，增加相同前缀换末项的不可辨识证明。单边的支撑增幅界不能限制所有响应只在一个层号。沿用[上一阶段的列族](#probe-cover)时另须排除目标团自身泄露答案，分别见[多维度](EXACT-PROBES.md#degree)、[支撑](EXACT-PROBES.md#support)、[多部图](EXACT-PROBES.md#parts)。[审计范围](EXACT-PROBES.md#scope)列出尚未验证的扩展。 |

**Search limits.** Compared decision-relative discernibility, minimum query sets, adaptive versus nonadaptive monotone decision trees, circuit-DT, bounded-round ordered search, path and sink search in complete trees, graph reconstruction from core numbers, edge inference and dynamic core or truss updates. The nearest overlaps above narrow the candidate to a fixed menu of physical peeling tests with a designated bit and a simultaneous clique guarantee. Other formulations under view determinacy, restricted test libraries or adaptive diagnosis could contain the abstract two-column argument. No global priority claim follows from this search.


<a name="batch-game"></a>

## 41. 限轮剥离查询与多项式层级

**候选贡献。** [定理表](BATCH-GAME.md#result)考虑同一宿主全部子批次、可询问的单配额旧对象增长位和最坏路径的总预算。每个固定正轮数下分别恢复一个独立输入位与判断任意达标团。候选范围是这两种目标在相同查询接口中的成对分类、按记录成本计的图上实现及[单记录标量核的无预算界](BATCH-GAME.md#scalar)。轮数能刻画多项式层级已有先例。

| 来源与定位 | 已覆盖的部分和新的证明义务 |
|---|---|
| Abbasi 与 Sheikh，[Complexity of question/answer games](https://doi.org/10.1016/j.tcs.2008.08.034)，摘要、第 1 节及第 5 节 Theorem 12 | 原文在有向无环图上找隐藏路径，各轮有给定可询问节点数，固定 $k$ 轮已有 $\Sigma_{2k-2}^P$ 分类。这里每问只有一位，只恢复一个布尔目标，预算可以跨轮挪用。第 $r$ 轮本身还要决定哪些输入行无法区分。[槽和副本](BATCH-GAME.md#slots)强制在总预算下按轮作出选择。不能主张首次用问答博弈刻画偶数层。 |
| Gerbner 与 Keszegh [树上路径搜索定理 3](https://arxiv.org/pdf/1104.5098#page=7) · Loff 与 Milovanov [电路判定树命题 7 和定理 10](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/LIPIcs.STACS.2025.66/LIPIcs.STACS.2025.66.pdf#page=4) | 前者是已知图族的每轮推进界，后者处理最坏深度。完全自适应 PSPACE 依据[上一阶段](#exact-probes)的深度归约。[量词上界](BATCH-GAME.md#upper)用标准策略展开。末尾的团存在性见证和决定论列需分开处理。 |
| Miao 等 [式 (11)](https://iip.tongji.edu.cn/2009INS_MDQ.pdf#page=7) · Amireddy 等 [Theorem 1.1](https://arxiv.org/pdf/2301.00136#page=4) · [Answering graph pattern queries using views](https://www.pure.ed.ac.uk/ws/portalfiles/portal/17625884/Fan_Wang_ET_AL_2014_Answering_Graph_Pattern_Queries_Using_Views.pdf#page=1) | 异答行必须能区分、任意单调查询和基于模拟的图模式视图回答已有独立文献。这里的列来自一个固定图上的真实剥离。尤其是目标已简化为一个输入位时，[任意掩码的单调扩张](BATCH-GAME.md#rails)仍须保持各轮预算。 |
| [旧标签的支撑增幅](https://www.comp.hkbu.edu.hk/~xinhuang/publications/pdfs/SIGMOD14.pdf#page=7) · [旧核层分组](https://qiangshenghua.github.io/papers/TBD2024.pdf#page=5) · [简洁 3SAT](https://eccc.weizmann.ac.il/resources/pdf/cohen.pdf#page=75) | [支撑](BATCH-GAME.md#support)、[多维度](BATCH-GAME.md#degree)和[指数地址](BATCH-GAME.md#parts)逐项检查大团选择区会否新增层响应。二元预算的放大来自简洁覆盖和上一阶段两列扩展。形式化覆盖与实图测试另列于[审计范围](BATCH-GAME.md#scope)。 |

**Search limits.** Compared bounded-round question/answer games and path search, bounded adaptivity in binary decision trees, succinct decision tables and reducts, sufficient feature subsets, monotone query complexity, graph pattern views and determinacy. The direct overlap with the even levels in the path game is substantial. The sources examined did not establish the paired fixed-menu results for a marker and a global NP target under one total budget. Restricted testing, diagnosis and games on succinct relations merit further review, particularly for the abstract timing argument. This is a candidate attribution only.


<a name="menu-shift"></a>

## 42. 一条记录的查询代价与同一超图上的四路实现

**候选贡献。** [两种共享方法](MENU-SHIFT.md#result)有不同的量词。第一项允许增加独立输入位，在同一张有向图或事件图上对所有轮数同时保持最优查询数加同一显式线性项。第二项固定原输入与包，在一张均匀超图上同时编程核、两类独立支撑及超团，并保留已证范围内的最坏记录预算。四路结论的下界直接继承[三路投影](#trace-budget)，新的证明义务在上界。

| 核对的原文 | 已知内容与此处仍需证明的步骤 |
|---|---|
| Blackburn [Frameproof Codes，定义](https://epubs.siam.org/doi/10.1137/S0895480101384633) · [Stinson 等，摘要与引言](https://www.uni-due.de/imperia/md/content/members/van_tran/stw.pdf#page=1) · [Frameproof codes, separable codes and B₂ codes](https://link.springer.com/article/10.1007/s12095-023-00682-y) | 坐标混合不产生第三个码字是已有性质。把[非空差异可读性](MENU-SHIFT.md#code)视为该定义的等价改写。距离充分条件、纠错码拼接和线性长度均不主张首创。这里还须使[所有检查列](MENU-SHIFT.md#guard)各自只接触一个数据位，任意非法地址也能解码，且每列有只差一位的反例。 |
| [Buhrman 与 de Wolf，证书复杂度](https://homepages.cwi.nl/~rdewolf/publ/qc/dectree.pdf#page=1) · [多轮组合搜索](https://research.chalmers.se/en/publication/511194) · [单调查询决策树](https://eccc.weizmann.ac.il/report/2022/186/) · [Abbasi 与 Sheikh，Theorem 12](https://doi.org/10.1016/j.tcs.2008.08.034) | 通过异答行强制证书、分轮搜索和问答博弈的层级均有先例。[正路径收费](MENU-SHIFT.md#cost)是简单的证书论证。候选限于其与具体列构造、图实现合用后，在固定可查列和最坏总预算下得到的全轮次等式。 |
| [Liao 等，定义 3.1](https://www.vldb.org/pvldb/vol15/p1546-liao.pdf#page=3) · [时序事件核，定义 2](https://arxiv.org/pdf/2309.11843#page=3) | 入出度及两端事件度沿用已有模型。[单记录实现](MENU-SHIFT.md#degree)还要保证团验证器对所有非目标配额无额外泄漏。一般团的限轮完全性是将等式用于[已有表](#batch-game)的推论。 |
| Francis [路径视图可决定性，引言](https://www.pure.ed.ac.uk/ws/portalfiles/portal/26349833/icdt_asy.pdf#page=2) · [核维护，单边更新](https://ronghuali.github.io/PaperFiles/Efficient%20Core%20Maintenance%20in%20Large%20Dynamic%20Graphs.pdf#page=3) | 同观察值应当给出相同标签，这是已有的可决定性要求。等重掩码冲突也是直接论证。新增候选限于[固定预算](MENU-SHIFT.md#weight)的四种单记录实现，对所有配额同时只留一个不同的非常数列，仍保留一般团验证器。 |
| [Qin 等，Definition 1](https://www.vldb.org/pvldb/vol18/p2185-qin.pdf#page=2) · [三重冻结](UNIFORM-SEAL.md) · [三路实现](TRACE-BUDGET.md#simplex) | 两两相交而无三重交的见证已有定义。仓库此前可以冻结这张表。现在按常驻点对共度[逐列补偿](MENU-SHIFT.md#contact)，还须核对别的支撑及核计算无误，得到[同一输入上的四路实现](MENU-SHIFT.md#four)。固定激活次序、联合支撑或只指定一张表均是不同命题。 |

**Search limits.** Searched for frameproof and separable codes, changed-symbol recovery, differences of codewords, fixed versus arbitrary monotone queries, certificate complexity, round-preserving decision tree reductions, directed and temporal core queries, hyper-triangle truss decomposition and simultaneous hypercore, simplex and hyperclique realization. Also checked cardinality thresholds, symmetry of Boolean functions, single-edge core updates and graph view determinacy after deriving the constant-budget restriction. The sources inspected did not establish the combined host guarantees above. Coding, database view determinacy and general reductions between restricted query families remain potential sources of overlap. No priority claim for the individual coding or certificate lemmas. [Verification boundaries](MENU-SHIFT.md#scope)

<a name="core-forest"></a>

## 43. 核变化的森林、限轮恢复和同图三路保持

**候选贡献。** [分类表](CORE-FOREST.md#result)中分别评估三项命题。第一项在每条记录独立可选时刻画整张可达响应表并反向实现。第二项给出从受限查询表到完整独立输入立方体的多一归约，增加一轮后仍保持精确的预算判定，由此得到固定轮数的分类。第三项在一份线性点数、二次边数的宿主上同时保持两张完整层号表的变化、同步剥离投影、逐边编辑和极大团变化的固定份数。

| 已核对的来源 | 归属和新增的证明义务 |
|---|---|
| [Li、Yu、Mao，定理 1](https://ronghuali.github.io/PaperFiles/Efficient%20Core%20Maintenance%20in%20Large%20Dynamic%20Graphs.pdf#page=3) · [Sarıyüce 等，第 3 页](https://www.vldb.org/pvldb/vol6/p433-sariyuce.pdf#page=3) · [Hua 等，引理 3–4](https://qiangshenghua.github.io/papers/TBD2024.pdf#page=5) | 单边插删的局部性和批处理的核数增幅已有界。先前[开关调色](PROBE-COVER.md#packets)处理极小正批次。这里的[不变层分界](CORE-FOREST.md#cuts)对任意批次成立，逐步停在首次变化处证明[所有满足条件的响应都可实现](CORE-FOREST.md#image)。另给[反向星构造和混合反例](CORE-FOREST.md#converse)。 |
| [序理想的并与交，Lemma IV.11](https://www.math.colostate.edu/~hulpke/lectures/m501/notes.pdf#page=59) · Eisel、McMullen、Muth [隐藏理想，Problem 1.1](https://arxiv.org/pdf/2505.07604#page=1) | 序理想的格性质和在已知偏序上询问成员已有明确先例。后者要求识别整个理想并限制肯定回答数。这里的偏序由图诱导，目标为一个布尔谓词。[逐点走向交集](CORE-FOREST.md#probes)和子树计数按标准推论处理。 |
| [Canonne 与 Gur，指针函数](https://drops.dagstuhl.de/storage/00lipics/lipics-vol079-ccc2017/LIPIcs.CCC.2017.27/LIPIcs.CCC.2017.27.pdf#page=7) · [并行查询的 cheat sheet 构造，图 2](https://arxiv.org/pdf/2410.02665#page=9) · [Abbasi 与 Sheikh，问答博弈](https://doi.org/10.1016/j.tcs.2008.08.034) · [Loff 与 Milovanov，定理 10](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/LIPIcs.STACS.2025.66/LIPIcs.STACS.2025.66.pdf#page=4) | 逐轮指针、用地址与数据将部分函数转成全函数、轮数与多项式层级的关系、一般电路判定树的 PSPACE 困难性均有依据。[增加一轮的归约](CORE-FOREST.md#clock)要把任意非独立查询列换成独立变量，保持全域单调及 NP 验证，对每个异答对精确收取一个超预算单位。轮数输入的结论依赖截止轮。[不限轮数的证明](#chain-depth)另用阈值限制。 |
| [K-Core-Truss 的定义](https://link.springer.com/article/10.1007/s41019-018-0068-2) · [Couto 与 Fernandes，命题 4](https://arxiv.org/pdf/2509.13584#page=15) · [仓库原单阈值锥顶构造](MATRIX.md#triangle) | 联合度与支撑指标、动态 Truss 困难性、锥顶投影都已有。候选仅限[新宿主的同时保持](CORE-FOREST.md#lift)，包括其余共存对象全层恒定和极大团的一一列举公式。 |

**Search limits.** Searched for affected shells and attainable changes under batch core insertion or deletion, core maintenance and distributive lattices, hidden ideals and membership search, bounded-round decision tree minimization, adaptivity hierarchies, pointer following and totalization, graph joins, core-to-truss reductions and combined core-truss scores. The sources checked did not establish these combined statements. General work on closure systems and exact reductions between succinct query problems could still overlap. [Formal and experimental boundaries](CORE-FOREST.md#scope)

<a name="chain-depth"></a>

## 44. 单调链函数与不限轮数的团恢复

**候选贡献。** [精确预算](CHAIN-DEPTH.md#result)在两个限制下仍为 PSPACE 完全。目标在独立二值和三值坐标的直积上单调，每问只能读一个坐标的一个阈值。进一步把该问题实现成单记录普通核或完整超边核的团恢复，所有困难实例都能由全表恢复。下面分开记录借用的机制和需要另证的限制。

| 原文 | 已有结论和本次差异 |
|---|---|
| [Loff 与 Milovanov，STACS 2025，定理 10](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/LIPIcs.STACS.2025.66/LIPIcs.STACS.2025.66.pdf#page=4) · [第 3.2 至 3.5 节](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/LIPIcs.STACS.2025.66/LIPIcs.STACS.2025.66.pdf#page=6) | 一般布尔电路的确定性决策树深度判定已是 PSPACE 完全。由先问哪个变量表达存在选择、利用回答表达全称选择、用额外任务惩罚提前查询及量词归约的整体思路均有强先例。本次[两个阈值的选择器](CHAIN-DEPTH.md#gate)保证跨分支单调，且用两个相邻取值保留任一困难后继。[递归编码](CHAIN-DEPTH.md#game)对所有输入单调，仅在语义上要求这一点。 |
| [Wei Zhan，2023 年原答](https://cstheory.stackexchange.com/questions/52546/a-question-about-decision-tree-complexity) · [上述论文引理 15–17](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/LIPIcs.STACS.2025.66/LIPIcs.STACS.2025.66.pdf#page=7) | 有一位取某值时深度不变、取另一值时可以节省查询的现象已有明确构造。论文中引理 15 的四位函数在固定控制位后可因两数据位从不同变相同而下降。本次[单调末端](CHAIN-DEPTH.md#end)只用一位和两个三值坐标。[归纳](CHAIN-DEPTH.md#cost)允许一个未读位选择任意两套后续矩阵，并覆盖抢先读任一阈值。独立与或的深度可加、限制法和多项式空间搜索均按已有工具处理。 |
| [Amireddy、Jayasurya 与 Sarma，单调查询](https://arxiv.org/pdf/2301.00136#page=1) · [Eisel 等，Problem 1.1](https://arxiv.org/pdf/2505.07604#page=1) · [Hellerstein，determination depth](https://arxiv.org/pdf/2603.28031#page=1) | 允许任意单调询问时可直接问单调目标。隐藏理想搜索要识别整个理想并限制肯定回答。关系输出的顺序承诺层数又是另一种成本。这里测试清单固定，目标是一个布尔值，度量是任意顺序下的最坏总查询数。 |
| [Hua 等，单边与批次核更新](https://qiangshenghua.github.io/papers/TBD2024.pdf#page=5) · [已有的后缀补度](PROBE-COVER.md#alarm) · [前一轮的限轮证明](CORE-FOREST.md#clock) | 局部晋升界、单层读出及最后一轮的必要变量均不能单独排除任意询问顺序。这里的[同图实现](CHAIN-DEPTH.md#host)把同坐标的两条独立记录合到同一必选点，在团目标中只使用计数，精确保留询问代价。推广到显式长链和存在证书属于同一补度证明的推论。共存边版本是[同图归约](CORE-FOREST.md#lift)的推论。 |

**Search limits.** Checked circuit decision-tree depth, PSPACE hardness for monotone functions, ternary threshold tests, products of chains, hidden ideals, general monotone queries, online determinations and the cited terminal construction on 2026-12-17. The general hardness proof is a direct methodological predecessor. The sources inspected did not settle the combined monotone product and scalar host restrictions. Equivalent formulations under promises on Boolean pairs, partially ordered tests and optimal identification trees remain possible. [Proof and verification limits](CHAIN-DEPTH.md#scope)


<a name="cube-depth"></a>

## 45. 独立位、正三层公式与预算层级

**候选贡献。** [共同分类](CUBE-DEPTH.md#result)有三项需分别核查。其一是只有正文字的深度三公式在最坏深度判定上仍有 PSPACE 困难性。其二是七位单调末端及其计算最小性。其三是单调 NP 标签、全坐标可读、空输入为负时，固定预算与布尔层级编号的精确关系。各宿主归约及限轮工具分别引用原证明。

| 已核对的先例 | 归属和增量 |
|---|---|
| [Loff 与 Milovanov，定理 10](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/LIPIcs.STACS.2025.66/LIPIcs.STACS.2025.66.pdf#page=4) · [第 3.5 节](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/LIPIcs.STACS.2025.66/LIPIcs.STACS.2025.66.pdf#page=9) · [前一阶段的短链证明](CHAIN-DEPTH.md#game) | 一般电路 PSPACE 困难、成对选择、备用任务和强制查询顺序归入已有思路。短链版本已在本仓库证明。此次[时间布局](WINDOW-FOLD.md#layout) · [长区间](INTERVAL-PEEL.md#events) · [冻结探测](BITRUSS-PEAK.md#host) · [行列限制](CUBE-DEPTH.md#block)覆盖任意首问，把[精确博弈](CUBE-DEPTH.md#game)移到全布尔立方体。[正文字代换](CUBE-DEPTH.md#formula)还需保证否定文字能由单调判断代替，并且嵌套选择能展平。 |
| [Wei Zhan 的原答](https://cstheory.stackexchange.com/questions/52546/a-question-about-decision-tree-complexity) · [Loff 与 Milovanov，引理 15](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/LIPIcs.STACS.2025.66/LIPIcs.STACS.2025.66.pdf#page=7) | 指定位一个取值保持全深度、另一个取值降低深度的现象已有一般布尔函数实例。这里要求整个函数逐坐标单调。[七位实例](CUBE-DEPTH.md#terminal)的最小性只针对该性质，通过六位全枚举核验。变量重排、真值表递归及单调函数的数量均为标准工具。 |
| [Allen 等，Evaluation of Monotone DNF Formulas](https://www.cs.umd.edu/projects/reucaar/monotonednf.pdf#page=1) · [Amireddy 等，单调询问](https://arxiv.org/pdf/2301.00136#page=1) | 前者优化乘积分布上的期望测试成本。后者把单调性放在允许的询问上。此处只问一个坐标、单位代价、最坏路径，目标为正三层公式。尚无二层单调 DNF 的同等推论。 |
| [The Boolean Hierarchy I](https://doi.org/10.1137/0217078) · [BL 与 ODD 的标准归约，第 3 页](https://userpages.cs.umbc.edu/chang/papers/Q32/Q32.pdf#page=3) | 最大真下标、嵌套 NP 条件和可满足式数目奇偶的转换已有。[固定预算证明](CUBE-DEPTH.md#rank)使用正叶最小点可认证、叶质量的二进分母以及少覆盖一个输入的奇数加分，再由整数阈值达到两个端点下的精确编号。对数预算是同一论证的扩展。 |
| [本项目的末轮证明](CORE-FOREST.md#probes) · [轮数转移](CORE-FOREST.md#clock) · [受限列构造](MENU-SHIFT.md#degree) · [地址程序](BATCH-GAME.md#parts) | [限轮结果](CUBE-DEPTH.md#rounds)沿用末轮必要变量和多给一轮的归约。[七类图](CUBE-DEPTH.md#hosts)取恒等列，分别验证宿主的额外配额不会泄露多位信息。它们是统一定理的应用，不能计成十四项互相独立的首创。[承诺识别](CUBE-DEPTH.md#recognition)把单调性的端点测试和标准 SAT–UNSAT 归约用于既有下标程序，作为推论处理。 |

**Search limits.** On 2026-12-17 checked circuit-DT, worst-case evaluation of monotone formulas, positive DNF and bounded depth, query restrictions preserving depth, evasive monotone functions, fixed-budget decision trees, exact junta recognition, Boolean hierarchy parity and SAT lists. No inspected source gave the same restricted depth-three reduction, monotone minimum arity, or the stated budget indices. Work under alternative representations of monotone games, topology of decision trees, difference hierarchies and stochastic evaluation may still overlap. [Machine checks and exclusions](CUBE-DEPTH.md#scope)


<a name="bitruss-peak"></a>

## 46. 支撑二整层的最坏时间与摊还时间

**候选贡献。** [分界表](BITRUSS-PEAK.md#result)把三个输出和两种计时分开。最值得核查的是[同一行有序写入](BITRUSS-PEAK.md#host)时所有旧层号及对角核都冻结，极大矩形每步至多三生、零失效，却有[末次探测条件下界](BITRUSS-PEAK.md#lower)。[成对查询的调度](BITRUSS-PEAK.md#clock)和[两新生上界](BITRUSS-PEAK.md#upper)补齐最坏界另一侧。[核验范围](BITRUSS-PEAK.md#scope)

| 邻近原文 | 已有结果及本次判断 |
|---|---|
| Bai、Zhou、Du、Chen，[Bitruss Maintenance on Dynamic Bipartite Graphs](https://www.mdpi.com/2079-9292/15/22/5300)，摘要与索引、维护代价分析 | 已有动态层级维护、候选扩张与支撑不变量。其代价计入端点度、索引修改、候选与支撑处理。未见由每步新增极大二部团数给出的最坏与摊还指数分离。 |
| Das、Tirthapura，[DynamicBC，定理 3–5](https://arxiv.org/pdf/1707.08272#page=3) | 已有插入后极大二部团的变化敏感枚举。这里的变化规模作为输入承诺，算法并未收到枚举结果，输出为剥离成员位。 |
| Hanauer、Henzinger、Hua，[SAND 2022，定理 26](https://drops.dagstuhl.de/storage/00lipics/lipics-vol221-sand2022/LIPIcs.SAND.2022.18/LIPIcs.SAND.2022.18.pdf#page=14) | 已有部分动态检测四环等模式的 OMv 平方根下界和矩阵图。这里初图已有大量四环。全图存在位恒真，要控制指定新边及两套旧标签。 |
| Assadi、Shah，[定理 1](https://arxiv.org/pdf/2504.10748#page=4) · Hanauer 等，[四点模式的工程算法](https://arxiv.org/abs/2610.29776) | 全动态四环计数已有比 $m^{2/3}$ 更快的最坏更新界。前后差读出新蝴蝶数属于直接应用。稠密图上的全交数表也是基本算法。 |
| Henzinger 等，[定义 2.6 与定理 2.7](https://arxiv.org/pdf/1511.06773#page=14) · [仓库既有隔离](SPARSE-STREAM.md#lower)及[回滚](ONLINE.md#time) | 矩形 OuMv、抽样、回滚都沿用。新增论证把同一前缀的多个互斥末步接到冻结实例，并区分能否复用摊还预算。 |
| 仓库[分段索引](BISTREAM.md#membership)、[正度端点停止](SPARSE-STREAM.md#stars)、[四新生开关](BIPARTITE.md#feedback-read) | 三新生整层摊还界属于前期结果。全核冻结时常数时间和四新生只读新边的下界是这些证明的推论。后台重建也是通用技巧，需单独证明这里的历史重放与读表时限兼容。 |

**Search limits.** 本轮按 Bitruss maintenance、dynamic four-cycle counting、OMv worst-case versus amortized、maximal biclique insertion、dynamic bipartite graph 检索并核对上列原文。未全面排查动态数据库中带承诺的路径查询、动态集合相交和受限更新的去摊还下界。优先复查是否已有等价的限制图编码与两种计时分离。此处保留候选标记，不作全球首创声明。

<a name="window-fold"></a>

## 47. 时序半径、输入速率和滑窗下界

**候选贡献。** [指数表](WINDOW-FOLD.md#result)同时限制事件速率和半径，在单位速率下将保留平方根条件下界所需的半径从本仓库的线性构造降到平方根。具体增量为[保留全部输入端的分层](WINDOW-FOLD.md#layout)、[多槽时钟](WINDOW-FOLD.md#clock)、[Core](WINDOW-FOLD.md#core)与 [Truss](WINDOW-FOLD.md#truss)两方向的全尺度隔离和[按整批计时](WINDOW-FOLD.md#cost)。[静态及小带宽推论](WINDOW-FOLD.md#upper)沿用仓库的边界表与单步归约。[验证范围](WINDOW-FOLD.md#scope)

| 邻近原文 | 已有内容与判断 |
|---|---|
| Oettershagen、Konstantinidis、Italiano，[事件定义与支撑](https://arxiv.org/pdf/2309.11843#page=4) · Weng 等，[TECM 第 3 节](https://desert0616.github.io/pdf/p726-tan.pdf#page=6) | 事件模型及流式边核维护已有直接先例。后者分析候选集合内的近邻访问量。这里即使收费历程上改变的幸存标签为零，也排除特定整批时间。 |
| Couto、Fernandes，[动态 Core 和 Truss 下界](https://arxiv.org/pdf/2509.13584#page=3) · Bilò 等，[引理 6.3](https://arxiv.org/pdf/2611.06387#page=14) | 普通图中已有分解的 OMv 及变化量下界，时序图中已有单源时间路径的 OMv 下界。时间路径要求按时间顺序传播，两端局部支撑的最大不动点可以沿时间双向依赖。 |
| Hu、Zhong、Li，[定义 1–4](https://arxiv.org/pdf/2606.11582#page=3) | 最小时间跨度规则按三点组存在性给聚合边计数。本文的事件 Truss 逐事件、逐三元组计数。两模型的同名层不能直接对应。 |
| Zhou，[式 (2)](https://researchers.ms.unimelb.edu.au/~sanming%40unimelb/PDF/TCS249.pdf#page=3) · [DABA](https://research.ibm.com/publications/in-order-sliding-window-aggregation-in-worst-case-constant-time) | 直径推出带宽的密度下界、结合运算下滑窗聚合的最坏常数时间都有先例。这里的槽容量是前者的直接应用。 |
| Henzinger 等，[定理 2.7](https://arxiv.org/pdf/1511.06773#page=14) · 仓库[原时钟](SLIDE.md#clock)、[矩阵图](ONLINE.md#matrix-input) | OuMv、受控回弧、备用点对和定半径保护已给出。新工作须保证分层后的每条必要接触、失效的保护与同刻批中每条开关都符合真实时刻。 |

**Search limits.** 检索 temporal edge-core maintenance、sliding window temporal truss、OMv temporal reachability、temporal bandwidth、sliding window aggregation。未覆盖所有流式数据库递归查询、批量动态不动点和窗口内带宽归约。没有将一般容量估计、已有门结构或静态填充单列为首创。

<a name="interval-peel"></a>

## 48. 同一键的多段覆盖与全层分解

**候选贡献。** [有序需求定理](INTERVAL-PEEL.md#result)允许同键区间重叠和多对象依赖，用两层[消失一次的计数](INTERVAL-PEEL.md#proof)避免展开。优先核查[事件支撑应用](INTERVAL-PEEL.md#events)中的任意半径近线性边核分解及按楔数计费的 Truss 分解。[形式化与回归](INTERVAL-PEEL.md#scope)

| 邻近原文 | 已有内容与判断 |
|---|---|
| Batagelj、Zaveršnik，[广义核](https://arxiv.org/pdf/cs/0202039#page=2) · [区间加与极值](https://cp-algorithms.com/data_structures/segment_tree.html#adding-on-segments-querying-for-maximum) · [递减区间并](https://www.dflund.se/~jj/Publications/PhD_thesis.pdf#page=46) | 单调剥离、线段树、删除区间时报告覆盖变化均有先例。需比较的组合是多需求所有者、同键重叠、传播失效和全层总成本。 |
| Oettershagen 等，[附录的时间分析](https://arxiv.org/pdf/2309.11843#page=10) · Weng 等，[候选剥离成本](https://desert0616.github.io/pdf/p726-tan.pdf#page=6) | 前者的 Core 分析含最大局部邻接量，后者按候选中实际扫描的邻接计费。这里静态重算一次指定半径所有事件的层号，两个连续时间区间代替逐邻更新。 |
| [跨度约束三角形](https://arxiv.org/pdf/2606.11582#page=3) · [逐事件支撑定义](https://arxiv.org/pdf/2309.11843#page=4) | 区分同一事件内按第三点去重和按整条聚合边去重。前者仍有接收事件的时间约束。扫描到的楔数可能远超合法三角形数，因此没有普遍的速度优势结论。 |

**Search limits.** 检索 temporal edge core decomposition segment tree、temporal truss decomposition wedges、decremental interval union、interval hypergraph peeling。该搜索不排除已有等价的范围更新剥离或数据库聚合算法。全局新颖性待独立复核。

<a name="edit-growth"></a>

## 49. 编辑度、极小横截集与极大超团净差

**候选贡献。** [编辑度指数](EDIT-GROWTH.md#result)把[私有见证最短表消去](EDIT-GROWTH.md#packing)与本项目原有的投影计数结合，给出[预算上界](EDIT-GROWTH.md#upper)。[非空组集保护点](EDIT-GROWTH.md#groups)把单中心归约的最大度降至指定值，保持一项新生和三类冻结，导出局部表规模的无条件例子和[两档 SAT 推论](EDIT-GROWTH.md#transfer)。[形式化范围](EDIT-GROWTH.md#scope)

| 邻近原文 | 已有内容与判断 |
|---|---|
| Joos，[有界最大度图的诱导匹配](https://arxiv.org/pdf/1406.2440#page=1) | 从普通图非孤立顶点数推出诱导匹配已有先例。星状附件使顶点数与极小横截集大小区别很大。这里分子是指定极小横截集大小，允许没有包含关系的不同秩边。 |
| Das、Svendsen、Tirthapura，[算法 4 与引理 4](https://arxiv.org/pdf/1601.06311#page=10) | 从新生团内部删点恢复被包含的旧团已有直接先例。区别在固定秩超图中对局部表作编辑度和净差的联合估计，允许混合增删。 |
| Mary，[块选择归约](https://arxiv.org/pdf/2610.28012#page=4)与[推论 5.3、5.4](https://arxiv.org/pdf/2610.28012#page=7) | 分组表示赋值、极大极小横截集问题及枚举指数下界已有先例。其参数包括秩和已知横截集表长。这里固定秩并改变编辑度，输入仅为两个快照，保护点按缺失中心集合索引。 |
| MIT Hardness Group 等，[SH 与弱 ETH](https://arxiv.org/pdf/2611.02650#page=2) · Kundu 等，[一般 CNF 的两档假设](https://arxiv.org/pdf/2612.03668#page=27) | 固定宽度 ETH 不能担当此处分界的依据。按一般 CNF 的弱 SETH 得到线性指数障碍，按 SH 仅排除指定的幂次节省。仓库[秩四延迟](RANK4.md)已使用一般 CNF。 |

**Search limits.** Searched for induced matching bounds via upper vertex cover, maximum minimal hitting set and upper transversal size in graphs and clutters, batch changes to maximal cliques, bounded-rank dualization, and SAT assumptions after fixed-width ETH. The search did not establish an identical degree bound or grouped frozen update. It does not rule out a related packing lemma under another name. Private edges, SAT blocking, variable grouping, and the timeout reduction are established techniques.

<a name="fiber-rank"></a>

## 50. 有界秩横截集、极大超团与精确输出指数

**候选贡献。** [固定秩的输出指数](FIBER-RANK.md#result)来自[逐块选择未通过的测试](FIBER-RANK.md#local)。每个失败块用一对点和每个碰撞测试的一个反例定位。允许块间选择不同测试后，仍能[从全局过滤的编码集合还原非目标极大面](FIBER-RANK.md#count)。结合[任意宽度 CNF 的指数计算](FIBER-RANK.md#sat)，得到秩三起的 $r-1$ 条件下界，以及[横截集阈值 $k$ 的 $k-2$ 边数指数](FIBER-RANK.md#dual)。[递归上界](FIBER-RANK.md#upper)沿用已有路线。[零失效、三类冻结迁移](FIBER-RANK.md#transfer)复用本仓库附件。[Lean 核验范围](FIBER-RANK.md#scope) · [研究稿](../paper/fiber-rank.pdf)

| 邻近原文 | 归属与区别 |
|---|---|
| Kobayashi、Kurita、Wasa，[第 2.2 节填充](https://arxiv.org/pdf/2610.11473#page=4) | 分块赋值、同块多项式标签和根数界均已有。原填充的每条边选一个全局测试和一组逐块标签。本文允许每块各选一个测试，并从所有块中删去所有被选测试命中的点。 |
| Mary，[定理 4.3](https://arxiv.org/pdf/2610.28012#page=6)和[推论 6.2、6.3 及注 6.4](https://arxiv.org/pdf/2610.28012#page=8) | 在原文的 SETH 前提下，维数 $2t$、$t\ge2$ 排除输出指数小于 $t$，原文明确保留三维问题。本文以一般 CNF 弱 SETH 为假设，维数 $r\ge3$ 排除小于 $r-1$ 的指数。两篇工作的假设不同。 |
| Schirneck，[定理 2](https://arxiv.org/pdf/2603.06402#page=3)与[定理 4](https://arxiv.org/pdf/2603.06402#page=4) · Mary，[引理 5.2](https://arxiv.org/pdf/2610.28012#page=6) | 横截集秩、已知表补全与极大超团枚举的变换已有先例。阈值 $k$ 的边数指数下界靠新编码集合的补集实现。 |
| [Cohen 与 Sagiv](https://arxiv.org/pdf/cs/0410039#page=1) · [Johnson、Yannakakis 与 Papadimitriou](https://doi.org/10.1016/0020-0190(88)90065-8) · [Boros 等](https://doi.org/10.1142/S0129626400000251) | 遗传族局部生成、普通图多项式延迟和有界维度增量算法均有先例。本文用固定外点时的单射逐层计费，不单独主张该上界的首创性。 |
| Kundu 等，[第 4 节](https://arxiv.org/pdf/2612.03668#page=27) · MIT Hardness Group 等，[假设对比](https://arxiv.org/pdf/2611.02650#page=2) | 仅采用任意宽度 CNF 的弱 SETH。固定宽度 ETH 或 SETH 没有用于本定理。 |

**Search limits.** Checked rank and dimension three, minimal transversal enumeration and completion, maximal independent sets, maximum minimal hitting sets, dualization and conditional output exponents. The closest proof located uses a common failed test. I did not identify the separate-test construction or the same exponents in these sources. This does not certify priority. Compare subsequent versions and independent work before publication.

<a name="edit-overlap"></a>

## 51. 两个秩的共有极大面与混合批次输出指数

**候选贡献。** [重叠引理](EDIT-OVERLAP.md#overlap)在高秩侧有界度、低秩侧任意度时给出共有极大面的幂次节省。将该引理用于短外部证据，长证据用一次删点定位到反向直接变化，得到[局部表的线性变化量界](EDIT-OVERLAP.md#charge)。[每个前缀报告全域补全](EDIT-OVERLAP.md#prefix)将总表的界转为[任意输出前缀的累计时间与空间上界](EDIT-OVERLAP.md#result)。[核验边界](EDIT-OVERLAP.md#scope) · [英文稿第 5–7 节](../paper/fiber-rank.pdf)

| 邻近原文 | 已有内容与本项区别 |
|---|---|
| Das、Svendsen、Tirthapura，[第 4.3 节](https://arxiv.org/pdf/1601.06311#page=9) | 先列新生团、再在其内部搜索旧极大团已有直接先例。这里的局部表计数覆盖均匀超图任意混合批次，包含尚未长成整张新生面的真前缀。 |
| Bartier、Defrain、Mc Inerney，[第 3 节有序生成](https://arxiv.org/pdf/2305.06974#page=9)及[退化度与维数参数](https://arxiv.org/pdf/2305.06974#page=1) | 逐点扩张和受限超图上的局部枚举已有先例。这里编辑记录有界度，两个完整快照的禁止集度数都可无界。困难在于排除共有极大面，同时限制每个中间前缀的代价。 |
| Mary，[推论 6.2–6.3 与注 6.4](https://arxiv.org/pdf/2610.28012#page=8) · Kundu 等，[第 4 节的一般 CNF 假设](https://arxiv.org/pdf/2612.03668#page=27) | 静态下界及假设的逐项对照见[上一节](#fiber-rank)。混合批次的条件下界直接继承本项目单次插入结果，本节增量在上界。 |

**怎样判断是否已有等价定理？** 在同一顶点集上取补集，极大独立集一一对应于极小横截集，也对应于每条边写成一个正子句后的极小满足赋值。因此若已有文献在一侧子句长度恰为 $r$、各变量出现次数有界，另一侧子句长度至多 $r-1$、出现次数任意的条件下，证明两式共有极小赋值数至多为第一式极小赋值数的 $O(F^{1-\beta})$，就应撤去重叠引理的候选标签。仅以顶点数为底的界还需要换算到 $F$。同样，若批次算法的代价依赖逐次更新的中间输出，需先证明中间输出能由首尾净差控制。

**2026-12-17 补查。** 检索式包括 `"minimal transversals" "intersection" two hypergraphs common minimal hitting sets counting rank separation` 和 `"minimal models" "bounded occurrence" monotone CNF lower width approximation maximal independent sets overlap`。还需追踪不同宽度公式的极小模型计数工作。

**Search limits.** Checked common maximal independent sets in two hypergraphs, intersections of minimal transversal families, local changes and counting in bounded-degree systems, ordered generation, and maintenance under batches. The reviewed sources did not establish the stated two-rank overlap or the prefix bound in terms of the signed net difference. This assessment does not settle priority for the local repair method or for equivalent counting lemmas in other terminology.

<a name="masked-pairs"></a>

## 52. 从均匀记录到大小不同的禁止集

**候选贡献。** [两参数定理](MASKED-PAIRS.md#result)按极小障碍是否在对侧成为面，以及每个外点牵涉多少被遮住的障碍计费。[预读成员位](MASKED-PAIRS.md#tree)使原重叠树允许大小不同的障碍，导出[前缀时间](MASKED-PAIRS.md#bound)和[并行预算](MASKED-PAIRS.md#parallel)上界。反向用[只补一组匹配](MASKED-PAIRS.md#matching)和[原有标签冻结](MASKED-PAIRS.md#freeze)，得到[对数级与超对数级的条件分界](MASKED-PAIRS.md#threshold)。[形式化边界](MASKED-PAIRS.md#scope) · [稿件第 8–9 节](../paper/fiber-rank.pdf)

| 先例 | 对应范围及归属 |
|---|---|
| Xiao、Yuan、Tan、Ma、Wang，[例 11](https://mashuai-ms.github.io/pubs/icde2022.pdf#page=7)和[算法 4](https://mashuai-ms.github.io/pubs/icde2022.pdf#page=8) | 小边删除后，大边会重新成为极小边，已有明确例子。Delete 读取旧极小击中集表。我们的输入只给两份禁止集表，即使旧解指数多，也仅按端点净差计输出。 |
| Das、Svendsen、Tirthapura，[第 4.3 节](https://arxiv.org/pdf/1601.06311#page=9) | 在普通图上按新生团寻找旧局部极大团已有先例。普通图没有独立的永久三元限制。这里限定更新为匹配，全部子句信息在三元层。 |
| 本项目的[单中心归约](EDIT-DEGREE.md#star)、[重叠树](EDIT-OVERLAP.md#overlap)与[冻结附件](UNIFORM-SEAL.md) | 每组取一个值的编码、局部修改和私有完全块均复用既有工具。新限制是无需高编辑度中心，连图层都可与公式内容无关。上界需要排除不独立的剩余障碍。 |
| Kundu 等，[一般 CNF 弱 SETH](https://arxiv.org/pdf/2612.03668#page=27) | 条件分界使用该假设和显式填充。NP 与 #P 结论不依赖它。 |

**Search limits.** Checked dynamic minimal hitting sets, deletion of hyperedges that expose larger edges, symmetric differences of minimal transversals, incremental maximal cliques, and cliques with forbidden triangles. The inspected sources do not settle priority for the two parameters or the joint frozen restriction. A result charging the size of the previous output would require a separate conversion. Equivalent lower bounds may occur under constrained clique enumeration or changes of minimal models of monotone CNF.

<a name="process"></a>

## 53. 复查记录与下一轮

**本次复查。** [匹配插入](#masked-pairs)核对极小障碍变化、旧解表和冻结限制。[跨秩重叠](#edit-overlap)核对局部枚举、混合批次和条件下界的归属。[逐块选择测试](#fiber-rank)核对共享测试的填充法、三维缺口和对偶变换。[编辑度](#edit-growth)核对诱导匹配、批次枚举、分组归约和 SAT 假设。[速率与半径](#window-fold)核对事件计数、批量计费与时序路径先例。[区间剥离](#interval-peel)核对端点扫描、去重与区间并维护。[支撑二](#bitruss-peak)区分旧边晋升、新边成员和整层维护，核对已有全图四环计数与反馈开关。[独立位](#cube-depth)逐项区分正三层公式、单调末端最小性、预算层级和已有图构造的应用。[单调链](#chain-depth)把量词博弈、存在选择和末端节省查询的先例与单调性、固定阈值和图实现分开。[核变化森林](#core-forest)对照单步敏感性、序理想搜索、指针函数和锥顶归约，另核对单记录条件与截止轮次。[共用记录](#menu-shift)中，坐标混合、证书下界与点对计数沿用已有工具，单独核对全轮次等式和四路组合。[限轮查询](#batch-game)中，问答博弈的偶数层已有前例，候选范围收窄到固定剥离列、总预算和两种目标的分类。[精确恢复](#exact-probes)把任意单调查询的分离和完全树的每轮推进界归入已有工作，单列核查固定图、单比特目标和总预算。[选层与报警](#probe-cover)把普通图按旧层分组的晋升界归还已有文献，保留集合覆盖的图实现及完整超边证明。[多部图](#three-profiles)的核心问题是三项计数能否在同一张图上分别保真。[有向图](#arc-budget)还需跟进按配额选择查询的工作。若发现相同模型的已发表覆盖界，应先比较固定配额、可自适应配额及索引接口，再调整归属。

**与证明同步。** 每条候选结论都记录最近原文的命题位置、已知部分、实际增加的假设与结论，以及仍可能重合的方向。若找到直接覆盖的文献，同步调整首页、定理表和归属。Lean 验证的是给定假设下的推导，文献判断单独记录。本次[失效数核查](#fan)对照极大团增量枚举、交集支撑与反馈下界。[六阶核查](#six)区分独立面支撑与联合读数。[五阶核查](#five)单列旧表、全局位与每步旧晋升预算。[全局晋升核查](#quiet)对照普通图全层号维护中的反馈技巧。[秩界核查](#rank-switch)分列首次晋升和指定目标困难性。[联合剥离核查](#blend)将超图双支撑维护归回已有工作，逐项比较见证、被剥离的对象及冻结承诺。[动态批处理核查](#tensor-batch)将近期预印本的算术界和动态数据结构的贡献分列。[诱导归约核查](#windows)单列通用集合、加性查询和低次布尔多项式的已有结果。[激活图核查](#couples)把一般局部双团覆盖界归回 Erdős–Pyber 定理。[共现重建核查](#sections)把高阶共形性及多项式非零原理归入已知基础。[历史容量核查](#fork)把普通图单新生的极值量级归还既有定理。以[二部团复查](#sparse-stream)为例，动态三角形计数已有相同的条件指数，候选范围据此收窄到双重冻结下两种接口出现门槛的位置和相应的上下界证明。

本轮通过公开网页检索，跟读 arXiv、PVLDB、作者稿和会议原文中的上述定义、命题和证明。主要检索式包括 `"truss" "Couto" "core" maintenance lower bounds`、`"truss" "P-complete"`、`"truss" "graph twins"`、`temporal truss support distinct third vertices`、`FirmTruss multilayer support`、`Efficient FirmTruss Maintenance dynamic multilayer graphs`、`dynamic conjunctive queries static relations OMv`、`maximal cliques maximum change insertion Moon Moser`、`"Two Edges Suffice" maximal cliques truss`。检索时间为上列日期，未对所有会议、非英语全文、引文网络和付费数据库作穷尽检查。Liu 等的 ADMA 2026 工作只核到摘要。Zhang–Yu 的 [SIGMOD 2019 论文记录](https://dbgroup.se.cuhk.edu.hk/node/177)也列为进一步全文复核项。不能用摘要或二手引文判定定理等价。

| 研究阶段 | 同步核查项 | 本轮记录 |
|---|---|---|
| 选定命题 | 找最近原文，写清计数对象、输入承诺、操作和输出，先试能否由已有定理直接推出 | [不同大小的禁止集](#masked-pairs) · [共有极大面](#edit-overlap) · [横截集](#fiber-rank) · [批次净差](#edit-growth) · [时序维护](#window-fold) · [区间更新](#interval-peel) · [动态四环与 Bitruss](#bitruss-peak) · [单调末端与布尔层级](#cube-depth) · [一般电路先例](#chain-depth) · [森林与先例](#core-forest) · [编码与受限查询](#menu-shift) · [固定可查列与任意单调查询](#exact-probes) · [定义与重数](#events) · [多角色模型](#role-product) · [总数与分项](#total-quota) · [并行与在线](#peer-layers) · [单向配额](#quota-flow) · [双向单位](#mutual) · [双端配额](#port-states) · [星形关联核](#star-quotas) · [正配额模板](#type-kernel) · [混合端口](#mixed-ports) · [三个读数](#tree-probes) · [局部参与数](#facet-rows) · [交集形状](#contact-filters) · [局部读数](#sparse-stream) · [在线长度](#ridge-stream) |
| 证明或反例出现 | 按实际有效的假设反查更一般模型。分别核对已知工具、直接推论及真正新增的限制 | [行列限制](CUBE-DEPTH.md#block) · [任意首问](CHAIN-DEPTH.md#cost) · [混合反例](CORE-FOREST.md#converse) · [点对补偿](MENU-SHIFT.md#contact) · [树的末位与团开关](EXACT-PROBES.md#rounds) · [给旧位与不给旧位](EVENT-PRODUCT.md#parallel) · [失效边界](EVENT-PRODUCT.md#grid) · [异或例外](ROLE-PRODUCT.md#xor) · [极小向量的可实现性](TOTAL-QUOTA.md#cap) · [半数上界](STAR-QUOTAS.md#half)与[匹配下界](STAR-QUOTAS.md#lower) · [端站反例](TYPE-KERNEL.md#wires) · [源对](MIXED-PORTS.md#online) · [查询下界](TREE-PROBES.md#lower) · [二部反例](FACET-ROWS.md#rectangle) · [接触限制](CONTACT-FILTERS.md#limit) · [隔离承诺](SPARSE-STREAM.md#lower) · [复用批次](RIDGE-STREAM.md#lower) |
| 阶段汇总 | 同批更新论文链接、候选标签、未查范围、双语导航与形式化边界 | [窗口槽位](WINDOW-FOLD.md#scope) · [区间全层](INTERVAL-PEEL.md#scope) · [末次探测和核边界](BITRUSS-PEAK.md#scope) · [六位枚举](CUBE-DEPTH.md#scope) · [最优深度](CHAIN-DEPTH.md#scope) · [森林与逐轮投影](CORE-FOREST.md#scope) · [四路实现的核验范围](MENU-SHIFT.md#scope) · [精确恢复审计](EXACT-PROBES.md#scope) · [索引](REFERENCES.md) · [事件审计](EVENT-PRODUCT.md#scope) · [多配额审计](ROLE-PRODUCT.md#scope) · [总配额审计](TOTAL-QUOTA.md#scope) · [关联核审计](STAR-QUOTAS.md#scope) · [类型图审计](TYPE-KERNEL.md#scope) · [混合端口审计](MIXED-PORTS.md#scope) · [树上审计](TREE-PROBES.md#scope) · [单新生审计](FACET-ROWS.md#scope) · [交集形状审计](CONTACT-FILTERS.md#scope) · [历史审计](SPARSE-STREAM.md#scope) · [余维一面审计](RIDGE-STREAM.md#scope) |

[导航复验](../scripts/check_guide.py)逐条检查双语首页候选命题是否链接到含外部文献和范围说明的对照节，核对两种语言中候选命题所引对照节的顺序与数量。论文是否直接蕴含命题仍需核对原文。

若已有命题直接覆盖，保留复现和形式化，把首创性表述撤掉。优先追踪单调递归查询、重复层记录和仅插入更新的交叉工作，并把其他尚未分项核对的矩阵命题逐批纳入。
