# 凝聚子图复杂度理论

[English](README.md) · **中文版**　|　[原创研究](#contributions) · [核](#core) · [Truss](#truss) · [团](#clique) · [枚举](#enumeration) · [证明路线](docs/INCIDENCE.md#plan) · [首创性核查](docs/PRIORITY.md) · [论文](#papers) · [复验](#verify)

[六组研究结果复验与评审包](artifacts/README.zh.md) · [English artifacts](artifacts/README.md) · [输入多项式空间枚举与遮蔽代价](docs/RANK-STREAM.md) · [105 节归类](artifacts/RESULTS.md)

## 一张面关联图，三类复杂度

**统一问题。** 一次编辑能改变哪些剥离层号和极大解？这些变化能否互相预测？把[七类输入](docs/KEYED.md#model)编码成一张[带支撑关系的面关联图](docs/INCIDENCE.md#model)。方向、部、时间和符号决定哪些见证有效，计数键决定哪些贡献只能算一次。

```text
原始记录 ──→ 可行面 ──→ 扩张一项 ──→ 无法再扩张的面（极大解）
                │
                └─→ 对象 → 需求 → 计数键 → 见证 → 所有必需对象
                    ↑                              │
                    └──────── 反复剥离 ─────────────┘
```

| 读数 | 对象 | 数什么 |
|---|---|---|
| Core | 顶点 | 存活的关联边或超边 |
| Truss | 边或超边 | 存活的关联三角形或单纯形 |
| 高阶支撑 $(r,s)$ | 大小为 $r$ 的可行集 | 包含它的 $s$ 元可行集，且其中所有 $r$ 元子集都存活 |
| Clique 解族 | 可行集 | 极大解及其新生与失效 |

[原稿的 Core、Truss 冻结分离](paper/main.pdf)从旧标签不变出发，问极大团可以改变多少。[新生门槛定理](#births)反向给出保障旧层号冻结的条件。[带类型冻结定理](#pair-classes)再问，若忽略类型会丢掉多少信息？

**证明路线**　先证明关联图上的一般命题，再构造能实现这些依赖的原始图，最后核算[迁移代价与未决问题](docs/INCIDENCE.md#plan)。

| 复杂度 | 本项目的共同证明 | 迁移时要核对什么 |
|---|---|---|
| 静态 | [显式支撑系统归约到一次 Truss 更新](THEOREMS.md#universal) | 从原始记录生成见证的代价 |
| 动态 | [用同一条路径测试 Core、Truss 和极大团新生](#oracle) | 一步要改几条记录、旧表是否可用、哪些解保持冻结 |
| 并行 | [按依赖分量分类](#rooted)，[从游走到电路](#pair-classes) | 归约的构造深度、初始输入和目标位 |

**哪些结论有望构成原创贡献？** [单调剥离和团包含关系](docs/PRIORITY.md#framework)已有先行工作。[只变一个极大团就冻结旧边 Truss](docs/PRIORITY.md#paper)可从已有插入界推出。双重冻结下的精确极值、[固定底图的在线门槛](docs/PRIORITY.md#online)经首轮对照列为**候选贡献**。[查了什么，还有哪些缺口](docs/PRIORITY.md#process)

### 本项目的主要定理

**[原创定理候选 · 只补一组不相交的边，恰生一解，每个满足赋值失效一解](#masked-pairs)**　在图上叠加永久三元约束，即使[原有核与两种 Truss 层号全程冻结](docs/MASKED-PAIRS.md#freeze)，判断是否有第二项变化仍 NP 完全。[参数分界](docs/MASKED-PAIRS.md#result) · [查新](docs/PRIORITY.md#masked-pairs)

**[原创定理候选 · 混合增删保留单条插入的输出指数](#edit-overlap)**　固定均匀秩 $r\ge3$，每个点参与的编辑数有常数上界时，即使批次任意长，[联合枚举](docs/EDIT-OVERLAP.md#result)前 $k$ 项的累计时间仍为 $\operatorname{poly}(N)(k+1)^{r-1}$。关键是[不同秩的禁止集能共有多少极大面](docs/EDIT-OVERLAP.md#overlap)。[文献对照](docs/PRIORITY.md#edit-overlap)

**[原创定理候选 · 秩三为什么出现累计二次项？](#fiber-rank)**　固定秩 $r\ge3$ 的[累计输出指数为 $r-1$](docs/FIBER-RANK.md#result)，在任意宽度 CNF 弱 SETH 下最优。下界可同时保持[单条插入、零失效与三类层号冻结](docs/FIBER-RANK.md#transfer)。[英文研究稿](paper/fiber-rank.pdf) · [已有下界与首创性核查](docs/PRIORITY.md#fiber-rank)

**[原创定理候选 · 一个新生、零失效，枚举要花多少时间？](#edit-growth)**　固定秩的极大超团[联合枚举](docs/EDIT-GROWTH.md#upper)以输入加输出为底，指数随最大编辑度线性增长。即使三类剥离层号冻结，[仅一项变化的局部表也能达到这个指数阶](docs/EDIT-GROWTH.md#groups)。[已有工作与任意算法的条件下界](docs/PRIORITY.md#edit-growth)

**[原创定理候选 · 时序见证需要多大的半径？](#window-fold)**　每刻一条事件，半径达到 $\sqrt N$ 量级，Core 和 Truss 就都有 [OMv 条件平方根下界](docs/WINDOW-FOLD.md#cost)，即使只在全部幸存标签冻结的历程上计时。[流式维护查新](docs/PRIORITY.md#window-fold)

**[原创定理候选 · 压缩关联图上的全层分解](#interval-peel)**　把接收需求排成区间后，按区间描述长度[近线性时间剥离重叠键](docs/INTERVAL-PEEL.md#proof)。在任一指定半径，$O(N\log N)$ 时间得到[全部事件 Core 层号](docs/INTERVAL-PEEL.md#events)。[算法先例与归属](docs/PRIORITY.md#interval-peel)

**[原创定理候选 · 读新边改变最坏单步分界](#bitruss-peak)**　每步至多三个极大二部团新生且零失效，支撑二整层能以[次平方根摊还时间维护](docs/BISTREAM.md#membership)。即使旧 Bitruss 层号和对角核全部冻结，只读新边也有 [OMv 最坏单步下界](docs/BITRUSS-PEAK.md#lower)。[查新与归属](docs/PRIORITY.md#bitruss-peak)

**[原创定理候选 · 七类图共用一张查询复杂度表](#cube-depth)**　即使每个隐藏开关都能单独读取，而且每个有效查询只读一位，判断能否自适应恢复团存在性仍为 [PSPACE 完全](docs/CUBE-DEPTH.md#game)。固定预算则精确落在[布尔层级](docs/CUBE-DEPTH.md#rank)。[查新与归属](docs/PRIORITY.md#cube-depth)

**[原创定理候选 · 核层至多两两相依时的 PSPACE 完全性](#chain-depth)**　即使响应森林只含孤立层和两层短链，判定能否在预算内自适应查询核层、确定达标团是否存在，仍为 [PSPACE 完全](docs/CHAIN-DEPTH.md#result)。[一般决策树先例和贡献边界](docs/PRIORITY.md#chain-depth)

**[原创定理候选 · 一片森林刻画哪些核层能一起变化](#core-forest)**　每位一条记录，所有可能的变化层集合恰为一片森林的全部序理想。由此得到团恢复的[限轮复杂度分类](docs/CORE-FOREST.md#result)。另有[同图保持两张完整表与极大团的构造](docs/CORE-FOREST.md#lift)。[查新与归属](docs/PRIORITY.md#core-forest)

**[原创定理候选 · 同一超图的四路独立读数](#menu-shift)**　同一批插入可以分别控制核层号变化、单纯形支撑、交集三角形支撑和超团存在性。在[已证紧界范围](docs/MENU-SHIFT.md#four)内，增加第四路无需增加可选记录。[查新与边界](docs/PRIORITY.md#menu-shift)

**[原创定理候选 · 给团恢复限定查询轮数](#batch-game)**　普通图上允许 $r$ 轮 Truss 查询，判定总预算内能否设计方案，恢复指定开关为 $\Sigma_{2r}^P$ 完全，判断一般团存在性为 $\Sigma_{2r+1}^P$ 完全。[已有路径博弈](https://doi.org/10.1016/j.tcs.2008.08.034) · [逐项查新](docs/PRIORITY.md#batch-game)

**[原创定理候选 · 从剥离层精确判断团是否出现](#exact-probes)**　一条隐藏边就能补成五团。在一族普通图上，从 Truss 层判断它是否出现，预选查询恰需 $2^d+1$ 次，自适应恰需 $d+1$ 次。[已有单调查询定理](https://arxiv.org/pdf/2301.00136#page=4) · [查新与归属](docs/PRIORITY.md#exact-probes)

**[原创分类候选 · 预选哪些层才能发现所有变化？](#probe-cover)**　普通图每位插入一条边时，检测核表变化有唯一最小选层方案。若要为所有大团出现报警，选择核层已是 $\Sigma_2^P$ 完全问题。[已有的普通图晋升界](https://qiangshenghua.github.io/papers/TBD2024.pdf#page=5) · [查新](docs/PRIORITY.md#probe-cover)

**[原创定理候选 · 一颗星，三份独立计数](#three-profiles)**　同一批次下，Core 新向量、Truss 新向量和横截团分别精确计数三种证书，旧极大向量全部保留。[查新](docs/PRIORITY.md#three-profiles)

**[原创定理候选 · 方向能节省多少条弧？](#arc-budget)**　宿主规模为多项式时，从每位两弧出发，最坏情形的节约量为对数级。[查新](docs/PRIORITY.md#arc-budget)

**七图型对照。** 对 $m$ 位输入的所有子批次实现指定的三个布尔函数，前两位报告旧成员表有无变化，第三位报告目标团是否存在。表中计可选记录，配额范围和函数类别见各行证明。

| 模型 | 大规模最坏成本 | 决定成本的结构 |
|---|---|---|
| [无向](docs/HIGH-CORE.md#result) | 不限端点 $2m-2$ | [端点交叠](docs/TRACE-BUDGET.md#cells) |
| [有向](docs/ARC-BUDGET.md#result) | 多项式规模下 $2m-\Theta(\log m)$ | [不可比配额](docs/ARC-BUDGET.md#merge) |
| [二部](docs/SINGLE-INPUT.md#quota)、[两个日期](docs/SINGLE-INPUT.md#time)、[平衡符号](docs/SINGLE-INPUT.md#signed) | $m$ | [两张表如何隔离](docs/SINGLE-INPUT.md#result) |
| [多部](docs/THREE-PROFILES.md#result) | 部数可变时 $m$ | [用配额编码赋值](docs/THREE-PROFILES.md#code) |
| [均匀超图](docs/TRACE-BUDGET.md#result) | $2m-1-\lfloor\log_2(r-s)\rfloor$ | [固定秩 $r$、公共点数 $s<r$、单纯形支撑](docs/TRACE-BUDGET.md#simplex) |

**[原创定理候选 · 哪些记录能让 Core、Truss、Clique 共用？](#trace-budget)**　从普通图到均匀超图，可选记录之间的交叠决定哪些输入可以只用一次插入就服务三个查询。[证明归属与查新](docs/PRIORITY.md#trace-budget)

**[原创定理候选 · 每个输入只需一条记录](#single-input)**　在三种模型中，$m$ 条同中心记录就能承载 $m$ 个输入。任意子集同时控制两张旧表是否改变、目标团是否存在。[范围与首创性核查](docs/PRIORITY.md#single-input)

**[原创定理候选 · 三种结构可以共用多少条输入边？](#high-core)**　当 $m\ge14$，允许任意层晋升后，最坏总边数从 $2m$ 降至共中心的 $2m-1$ 或端点不限的 $2m-2$。同一时刻的事件图也达到相同界。[首创性核查](docs/PRIORITY.md#high-core)

**[原创定理候选 · 同一张无向图，两张完整标签表和一个团查询](#star-pair)**　每个输入用两条共中心边，即可分别控制 Core 表是否变化、旧 Truss 表是否变化，以及是否出现大团。若所有旧晋升限定为从 2 到 3，最坏情况下每位必须两条边。[首创性核查](docs/PRIORITY.md#star-pair)

**[原创定理候选 · 同一张图，三个答案可以独立指定](#causes)**　任选一批共中心负边插入。一个点的 Core 成员位、一条边的 Truss 成员位可分别计算任意给定的两个单调电路，同时平衡团存在位可实现任意由验证器给出的单调 NP 判据。[首创性核查](docs/PRIORITY.md#causes)

**[原创定理候选 · 极大面失效数决定联合剥离的难度](#fan)**　五阶一次插入可以完成任意多个单纯形。保持旧单纯形参与位且给旧联合表时，至多四个旧极大面失效，全局晋升判定仍在 AC⁰。允许五个失效就已 P 完全。[首创性核查](docs/PRIORITY.md#fan)

<a name="six"></a>

**[原创定理候选 · 联合剥离的秩分界](docs/SIX.md#result)**　联合解 $J_1$ 中，每条记录都须在存活记录中同时拥有完整单纯形和交集三角形。插入一条记录，冻结旧记录的单纯形参与位。每步至多完成 $C$ 个单纯形、至多失效 $K$ 个旧极大面。表中 $C\ge1$，$K\ge0$，$D$ 计实际晋升的旧记录数。[首创性核查](docs/PRIORITY.md#six)

| 秩 | 静态指定成员 | 给正确旧表，单步并行判定 | 有界点度，自行在线维护 |
|---|---|---|---|
| [2](docs/BLEND.md#result) | AC⁰ | 无旧晋升，新记录成员在 AC⁰ | 全表常数更新 |
| [3–4](docs/BLEND.md#unit) | [P 完全](docs/BLEND.md#cost) | 同二阶 | 全表常数更新 |
| [5](#five)，$C=1$ 或 [$K\le4$](docs/FAN.md#rule) | P 完全 | 全局晋升和新成员在 AC⁰，指定晋升 P 完全 | 每步 $D\le2$ 可常数更新，$D\le3$ 已有 OMv 下界 |
| [5](docs/FAN.md#result)，$C\ge2$ 且 $K\ge5$ | P 完全 | 三问均 P 完全 | 即使全程 $D=0$ 也有 OMv 下界 |
| [6](docs/SIX.md#site) [及以上](#quiet) | P 完全 | 全局晋升、指定晋升和新记录成员均 P 完全 | 即使联合解不动、$D=0$ 也有 OMv 下界 |

[在线条件下界](docs/SIX.md#cost)排除即时回答的摊还 $O(N^{1/2-\epsilon})$ 更新。算法须始终正确，只在表中指定的历史上要求速度。[六阶起的困难实例](docs/SIX.md#freeze)还能冻结各阶独立面测试，只新生一个极大面且无失效。五阶若[再冻结单纯形第二层](docs/FAN.md#geometry)，任意更新预算都恢复五阶第一行的结论。[English proof](THEOREMS.md#six) · [证明范围](docs/SIX.md#scope) · [复验](scripts/check_six.py) · [SixBlocks](Lean/Incidence/SixBlocks.lean) · [SixRanks](Lean/Incidence/SixRanks.lean)

**[原创定理候选 · 知道有变化，比查一条指定记录更容易](#five)**　五阶至多完成一个单纯形且给旧联合表时，全局晋升在 AC⁰，指定晋升 P 完全。有界点度下每步至多两条旧晋升可常数时间维护，三条就有 OMv 条件下界。[首创性核查](docs/PRIORITY.md#five)

**[原创定理候选 · 零变化还是线性多条晋升？](#quiet)**　只新生一个极大面，无失效，各阶面支撑分别冻结。[六阶起](#six)，判别联合解完全不动还是线性多条旧记录晋升，已是 P 困难。[首创性核查](docs/PRIORITY.md#quiet)

**[原创定理候选 · 第一次晋升恰在五阶](#rank-switch)**　两项门槛都为一，冻结每条旧记录是否参与单纯形。三、四阶绝无旧位晋升，五阶已有反例。从[五阶](#five)起，即使各阶面支撑测试分别冻结，指定旧记录晋升仍 P 完全。[首创性核查](docs/PRIORITY.md#rank-switch)

**[原创定理候选 · 两个局部测试合起来能否达到 P 完全？](#blend)**　单纯形和交集三角形各自能支撑自己的记录。要求两者在同一批记录中同时成立，便能编码电路。对三元和四元超图，冻结一位旧信息又能锁住单位门槛的答案。[文献对照](docs/PRIORITY.md#blend)

**[原创定理候选 · 用历史极大面加速更新](#tensor-batch)**　每步新生数、每个点对的插入次数均有常数上限时，三元超图的单步最坏时间从本项目此前的 $O(N^{2/3})$ 降至 $O(N^{0.6635})$，无需匹配条件。四阶以上也有改进。[文献对照与算术依据](docs/PRIORITY.md#tensor-batch)

**[原创定理候选 · 一位支撑能否找回所有新解？](#windows)**　每步新生数和每个余维一面的插入次数有界时，维护对数个诱导子图，每个只返回新生数，或只返回一位原始支撑奇偶，就能恢复所有新解标识。一般三元情形也不需要匹配条件。[文献对照](docs/PRIORITY.md#windows)

**[原创定理候选 · 一张固定图怎样描述超团的动态变化？](#couples)**　三元超图中每对点至多插入一次，先前激活的邻居与新生极大面可以互相恢复。在匹配条件下，至多四个新解时的指数在 OMv 假设下恰为 $1/3$。[文献核查](docs/PRIORITY.md#couples)

**[原创定理候选 · 如何用固定大小的见证数读出极大解数？](#sections)**　三均匀超图中，每步至多四个新解，每对点至多编辑一次。新生极大超团数与包含新三元组的六点超团数可双向归约，额外工作至多线性于最长新解。[文献对照](docs/PRIORITY.md#sections)

**[原创定理候选 · 第三个新解为何让计数变难？](#fork)**　每个余维一面参与的编辑数有固定上限时，两个任意长新解的标识可在常数时间恢复。即使旧面各阶剥离层号都冻结，检测第三个新解仍有 OMv 条件下界。[文献对照与排除项](docs/PRIORITY.md#fork)

**[原创定理候选 · 何时一个新解的平均维护代价最高？](#ridge-stream)**　初图预处理后，不限编辑度时，平均代价在历史长度达到规模平方根时取峰值。给定相应承诺，新生长度、新记录的 Truss 层号和局部精确增量共用一条复杂度曲线。[学术归属](docs/PRIORITY.md#ridge-stream)

**[原创定理候选 · 何时读一个点比报告总数更容易？](#sparse-stream)**　一个面内的历史编辑数控制七种图的索引代价。零失效、两阈值均至少二的二部核与旧 Bitruss 层号冻结时，第三、第四个新生解分别改变两种查询的难度。[学术归属](docs/PRIORITY.md#sparse-stream)

**[原创定理候选 · 哪种交集三角形能保留计算？](#contact-filters)**　每条辅助记录至多接触一个原点时，三个交集大小决定线性点数能否冻结层号。即使总层号冻结，一个形状仍可模拟电路。[学术归属](docs/PRIORITY.md#contact-filters)

**[原创定理候选 · 一个新生团能写入多少信息？](#facet-rows)**　一条记录把任意矩阵行写入一个极大面，各阶旧剥离标签全部不动。检测指定点的参与数有无增加，上界和条件下界的指数相合。[学术归属](docs/PRIORITY.md#facet-rows)

**[原创定理候选 · 同一张普通图上的三个读数](#tree-probes)**　插入一条边，Core、Truss 和局部极大团计数读出同一条祖先路径。进一步可让全部旧层号冻结，用唯一的新生团记录任意集合。[首创性核查](docs/PRIORITY.md#tree-probes)

**[原创定理候选 · 单向与双向配额的统一分类](#mixed-ports)**　同一张图按谁读取谁来分块，同时给出五种并行分类和在线全局门槛。成员查询只剩一处固定树问题待定。[首创性核查](docs/PRIORITY.md#mixed-ports)

**[原创定理候选 · 连通类型图的在线分界](#type-kernel)**　先在类型图上剥离，再从剩余形状判断全局检测何时比任意成员查询需要更少同邻点。覆盖至少三类、双向正配额的任意连通简单模板。[首创性核查](docs/PRIORITY.md#type-kernel)

**[原创定理候选 · 超边关联核的半数门槛](#star-quotas)**　一张带颜色的关联图同时给出两种在线查询的精确门槛。顶点配额为 $(9,1)$、超边每色各需一个点时，全程无晋升时全局检测的常数时间门槛为四个同邻点，任意历史的成员查询门槛为九个。[首创性对照](docs/PRIORITY.md#star-quotas)

**[原创定理候选 · 一条记录的四种复杂度](#port-states)**　记住来路，扣掉父点提供的一份。剩下的需求图同时分类静态成员和一次插入，还能判断何时能精确改写成固定大小的团查询。[既有定理与候选增量](docs/PRIORITY.md#port-states)

**[原创定理候选 · Core、带类型 Truss 和全类型团的共同在线分界](#mutual)**　独立环数区分三种并行复杂度。在线维护只需看两个更小的结构，门槛适用于团参与和存活之间所有保同态的判据。[已有结果与候选增量](docs/PRIORITY.md#mutual)

**[原创定理候选 · 一张类型图读出三道门槛](#quota-flow)**　单向邻居配额下，环上类型、从环可达的类型和入度正的类型分别决定三道精确门槛。[首创性核查和范围](docs/PRIORITY.md#quota-flow)

**[原创定理候选 · 同一张表的两道门槛](#peer-layers)**　任取固定 $1\le p\le q$，能让给旧位的单步 AC⁰ 门槛为 $p$，连续在线的常数时间门槛为 $q$。[先行工作与限制](docs/PRIORITY.md#peer-layers)

**[原创定理候选 · 只换总数的去重键](#total-quota)**　同一张图、相同的分项配额，按第三点或事件计总数，在线门槛之比可达角色数。[逐项核查与限制](docs/PRIORITY.md#total-quota)

**[原创定理候选 · 多项重叠时的匹配判据](#cover-family)**　不给旧位时，只有一条旧记录可能晋升也能编码电路。给旧位时，类型图上的极大失败集决定单位配额的例外。[文献对照与边界](docs/PRIORITY.md#cover-family)

**[原创定理候选 · 多配额下的异或例外](#role-product)**　冻结底图并提供旧位时，同邻不足的单位异或规则允许 AC⁰ 全局判定，指定晋升则 P 完全。[已有结论与新证明的边界](docs/PRIORITY.md#role-product)

**[原创定理候选 · 重复事件的精确门槛](#event-index)**　插后重数至少为 $q$ 时，在 $q<B\le2q$ 整段区间，全局门槛均为 $B-1$。[证明与文献核查](docs/PRIORITY.md#index)

**[原创证明候选 · 同一张事件图上的两种查询](#event-product)**　支撑二且全收时，在线常数时间门槛分别是**全局 0 个、指定成员 2 个同邻点**。[适用条件与先行工作](docs/PRIORITY.md#events)

**[原创证明候选 · 每次更新都冻结无类型图](#frozen-product)**　要求 $B$ 个不同第三点时，所有非平凡规则的常数时间门槛都恰好是 $B$ 个其他同邻点。[定理条件](docs/FROZEN-PRODUCT.md#result) · [先行工作](docs/PRIORITY.md#online)

**[原创证明候选 · 把整张无类型图冻结](#pair-classes)**　只给旧边添一种类型，就能分别编码无向可达性、有向可达性和电路求值。[从一张表读出 L、NL 或 P](docs/PAIR-CLASSES.md#result) · [先行工作](docs/PRIORITY.md#online)

**[项目跨秩定理 · 同一个见证，谁能得到支撑？](#rooted)**　单位支撑下，同样的二色三角形可以给出 AC⁰ 上界、NL 完全或 P 完全。[一个判据覆盖任意固定记录阶与见证大小](docs/ROOTED.md#result)

**[项目分类定理 · 重复记录何时能表达方向？](#time-keys)**　每条记录要求两个不同第三点，给出一个同邻点和旧表。只看对称兼容规则，就能判断全局晋升是 L 完全还是 NL 完全。[从兼容表读出复杂度](docs/TIME-KEYS.md#result)

**[项目统一定理 · 同邻、去重与方向](#tag-channels)**　同样给一个同邻点和旧表，支撑二的全局晋升判定分别在什么条件下是 L、NL 或 P 完全？[带标签的 Core 与 Truss 共用一个投影](docs/TAG-CHANNELS.md#cone)

**[项目统一定理 · 从普通图到任意固定秩超图](#rank-transfer)**　同一次编辑，读剥离成员需要几个同邻点，读极大解新生又需要几个？[一次升秩同时保留两种读数](docs/FROZEN-RANK.md#lift)

**[项目定理 · 七类 Core 的同邻点门槛](#channels)**　为什么同样给 $B-1$ 个同邻点，普通核可以立即判断有无晋升，而有向核仍能表达全局计算？[静态、动态、并行总表](docs/CORE-CHANNELS.md#one)

**[项目统一定理 · 一张路径关联矩阵，三类在线下界](#oracle)**　同一条路径是否断开，可以通过 Core 晋升、Truss 存活或极大团新生超额读出。跨七类图的归约给出无条件摊还 $\Omega(\log N/\log\log N)$ 下界。[模型与参数](docs/PATH-MATRIX.md#result)

**[项目定理 · 冻结所有高阶对象，能替代冻结边吗？](#path)**　只给一个同邻点时，即使顶点与三角形以上各阶的旧读数全部冻结，判断是否新生多个极大团仍有无条件摊还 $\Omega(\log\log N)$ 下界。冻结任一固定 $s\ge3$ 的完整 $(2,s)$ 层号后，这一判断只需最坏 $O(1)$。同样的边界无法直接延伸到[至少三个新生团](#flag)。

[固定见证阶与 OMv](#order) · [全冻结计数](#links) · [在线晋升](#stream) · [完整旧分解](#pins)

**[项目统一定理](#lift)**　普通团、传递锦标赛、均匀超团的首次晋升门槛，都等于一个静态支撑测试的最小代价。[Lean 证明](Lean/Incidence/FaceBudget.lean) · [同一条弧达到三个门槛](#levels) · [如何用旧表恢复新表](#tags)

**三条证明主线。** 支撑变化能传到哪些旧对象？[边界定理](docs/KEYED.md#boundary)缩小需要检查的范围。不失去任何极大面时，至少要新生几个才能改变旧成员位？[阶差定理](docs/GAP.md#result)给出单位需求下的精确分界和达到分界时的判定复杂度。列出这些变化本身要花多少代价？[扩张弧定理](#net-route)沿同一张图追踪极大解。

<a name="contributions"></a>

## 原创研究与证明

**证明顺序**　[七类输入如何编码](docs/KEYED.md#model) → [一次编辑影响哪些对象](docs/KEYED.md#boundary) → [需要多少个新生极大面](#births) → [实现一次晋升](#lift) → [用同一矩阵编码路径](#oracle) → [比较七类核](#channels) → [升秩并保留两种读数](#rank-transfer) → [比较同邻点的标签和角色](#tag-channels) → [按兼容表分类](#time-keys) → [分类接收者依赖](#rooted) → [冻结整个无类型图](#pair-classes) → [全程保持底图不变](#frozen-product) → [逐事件计数](#event-product) → [重数索引](#event-index) → [分类多配额规则](#role-product) → [处理重叠需求](#cover-family) → [比较总数键](#total-quota) → [分开并行与在线门槛](#peer-layers) → [从类型箭头计算三个界](#quota-flow) → [让两端同时获得支撑](#mutual) → [允许非对称整数配额](#port-states) → [求解星形关联模板](#star-quotas) → [分类任意连通正配额模板](#type-kernel) → [合并单向和双向需求](#mixed-ports) → [用三种结构读取同一棵树](#tree-probes) → [冻结高阶对象](#path) → [计数键何时允许查旧表](#tags) → [怎样把局部实例接成计算](docs/RANK-ISOLATION.md#host) → [怎样列出变化](#net-route)。下列结果给出本仓库的推导，文献来源另列在[论文索引](docs/REFERENCES.md)。

**如何读贡献标注。** 项目定理表示证明收录于本仓库。候选贡献附有[逐项文献对照](docs/PRIORITY.md)，其余条目的优先权未逐项审定。各项结果分别标出 Lean 覆盖范围、纸笔归约和条件下界。

**一张图，两条跨图型证明路线。** 在[七种编码](docs/KEYED.md#model)中，从对象出发，沿需求、计数键、见证走到见证所依赖的对象。沿这些关联可以回答两个不同的问题。

- **怎样搬运计算？** 即使有循环依赖和重复见证，[显式单调支撑系统的成员判定](THEOREMS.md#universal)也能归约到四部图的一次 Truss 更新，只新生一个极大团，零失效。固定有界阈值时，规模对显式支撑表线性。从原始记录生成这张表的代价另计。
- **怎样比较输出变化？** 经由共同对象从一个见证走到另一个见证，就得到一次替换。[替换定理](#swaps)在相邻阶上计数这些替换。要迁移复杂度结论，还须在目标图型中[实现见证和一次真实更新](docs/FACE-SWAPS.md#cost)。

[同邻点](#clones) · [首次晋升](#births) · [局部与全图等价](#lift) · [同键替代](#tags) · [跨阶差缩减](#profile) · [三个门槛](#levels) · [替换定理](#swaps) · [冲突宽度](#period) · [增长定理](#growth) · [单点公式](#balance) · [换秩定理](#width) · [集合填充](#packing) · [宽度分界](#jump) · [支撑四分离](#four) · [支撑三定理](#three) · [跨图型分离](#anchor) · [编辑度](#rank-cap) · [净差](#net-route)

<a name="masked-pairs"></a>

### 普通图上叠加一层三元约束，会改变什么？

[模型](docs/MASKED-PAIRS.md#result) · [英文证明](THEOREMS.md#masked-pairs) · [英文稿第 8–9 节](paper/fiber-rank.pdf) · [首创性核查](docs/PRIORITY.md#masked-pairs)

先数在另一侧变为可行的极小障碍。若每点只参加常数条这样的变化，再看每个外点通过更大的约束[牵涉多少条这样的障碍](docs/MASKED-PAIRS.md#tree)。对数级上限可保留[累计输出指数](docs/MASKED-PAIRS.md#bound)和[并行预算界](docs/MASKED-PAIRS.md#parallel)。在一般 CNF 弱 SETH 下，[超对数上限](docs/MASKED-PAIRS.md#threshold)已容纳困难的[匹配插入实例](docs/MASKED-PAIRS.md#matching)。[同一张 208 点图](docs/MASKED-PAIRS.md#freeze)可有一项或四项变化，公式全在静止的三元层里。普通图仍有[多项式延迟](docs/NET-ROUTE.md#result)。

[算法](scripts/masked_pairs.py) · [测试](scripts/check_masked_pairs.py) · [形式化范围](docs/MASKED-PAIRS.md#scope)

[OverlapSelect](Lean/Incidence/OverlapSelect.lean) · [MaskedTree](Lean/Incidence/MaskedTree.lean) · [MaskedPairs](Lean/Incidence/MaskedPairs.lean)

<a name="edit-overlap"></a>

### 两份快照中不变的解会拖慢枚举吗？

[定理](docs/EDIT-OVERLAP.md#result) · [英文证明](THEOREMS.md#edit-overlap) · [英文稿第 5–7 节](paper/fiber-rank.pdf) · [首创性核查](docs/PRIORITY.md#edit-overlap)

有界度 $r$ 均匀超图若有 $F$ 个极大独立集，在更低秩的禁止集下仍然极大的[比例随 $F$ 按幂下降](docs/EDIT-OVERLAP.md#overlap)。由此得到[关于实际变化数线性的局部表界](docs/EDIT-OVERLAP.md#charge)。[逐前缀报告全域补全](docs/EDIT-OVERLAP.md#prefix)使混合批次的额外工作至多为输出数的二次项，空间关于输出数线性，两项都另乘输入多项式。

[算法](scripts/edit_overlap.py) · [测试](scripts/check_edit_overlap.py) · [形式化范围](docs/EDIT-OVERLAP.md#scope)

[OverlapRepair](Lean/Incidence/OverlapRepair.lean) · [OverlapTree](Lean/Incidence/OverlapTree.lean) · [OverlapSelect](Lean/Incidence/OverlapSelect.lean) · [OverlapCharge](Lean/Incidence/OverlapCharge.lean) · [OverlapPrefix](Lean/Incidence/OverlapPrefix.lean)

<a name="fiber-rank"></a>

### 为什么从秩三开始，逐项延迟变得困难？

[定理](docs/FIBER-RANK.md#result) · [英文证明](THEOREMS.md#fiber-rank) · [PDF](paper/fiber-rank.pdf) · [首创性核查](docs/PRIORITY.md#fiber-rank)

固定 $r\ge3$，枚举前 $k$ 个极小横截集或极大超团的[累计时间](docs/FIBER-RANK.md#upper)为 $\operatorname{poly}(N)(k+1)^{r-1}$。允许[每个块各选一个未通过的测试](docs/FIBER-RANK.md#local)，可以[限制全部非目标极大面数](docs/FIBER-RANK.md#count)。在[任意宽度 CNF 弱 SETH](docs/FIBER-RANK.md#sat)下，即使只求总时间，输出指数也不能降低。秩三由此条件排除多项式延迟，包括[单次冻结更新](docs/FIBER-RANK.md#transfer)。

[已知表与大横截集](docs/FIBER-RANK.md#dual) · [算法](scripts/fiber_rank.py) · [测试](scripts/check_fiber_rank.py) · [Lean 局部性](Lean/Incidence/FiberRank.lean) · [整数插值](Lean/Incidence/FiberTags.lean) · [计数](Lean/Incidence/FiberCount.lean) · [核验范围](docs/FIBER-RANK.md#scope)

<a name="edit-growth"></a>

### 编辑集中在一个点上，代价会增加多少？

[定理](docs/EDIT-GROWTH.md#result) · [英文证明](THEOREMS.md#edit-growth) · [文献对照](docs/PRIORITY.md#edit-growth)

$\Delta$ 表示单点参加的最大编辑条数，$D$ 合计新生与失效。固定均匀秩 $r\ge3$，两份快照输入长度为 $N$，[打包私有见证](docs/EDIT-GROWTH.md#packing)给出 $(N+D+2)^{O_r(1+\Delta)}$ 总时间。[多中心插入](docs/EDIT-GROWTH.md#groups)可在 $D=1$ 时产生 $N^{\Omega_r(\Delta)}$ 个局部候选。

对**任意**确定性算法，[一般 CNF 的弱 SETH](docs/EDIT-GROWTH.md#transfer)排除在 $f(\Delta)N^{o(\Delta)}$ 时间判断 $D>1$。在这个假设下，只要允许的编辑度上限单调无界，就没有输出多项式总时间算法。仅采用 SH 时，对数幂上限下仍有较弱的排除结论。

[Lean 打包](Lean/Incidence/EditPacking.lean) · [Lean 归约](Lean/Incidence/EditGroups.lean) · [算法](scripts/rank_cap.py) · [测试](scripts/check_edit_growth.py) · [核验范围](docs/EDIT-GROWTH.md#scope)

<a name="window-fold"></a>

### 一个时刻可以到达多少事件？

[速率定理](docs/WINDOW-FOLD.md#result) · [英文证明](THEOREMS.md#window-fold) · [文献对照](docs/PRIORITY.md#window-fold)

窗内共 $N$ 条事件，每次同时到达和过期各 $R$ 条。只问在指定半径 $D$、固定第 $k\ge2$ 层是否有幸存事件的成员位改变。聚合极大团始终固定。[同一矩阵布局](docs/WINDOW-FOLD.md#layout)可让 [Core](docs/WINDOW-FOLD.md#core) 或 [Truss](docs/WINDOW-FOLD.md#truss) 单独承载计算，另一族全部冻结。

| 参数范围 | 每次整窗滑动一格的代价 |
|---|---|
| $R,D$ 均固定 | [最坏常数时间](docs/WINDOW-FOLD.md#upper) |
| $R=1$，$D=\Theta(N^\delta)$ | [OMv](docs/WINDOW-FOLD.md#cost) 排除 $O(N^{\min(\delta,1/2)-\epsilon})$ |
| $R=\Theta(N^\rho)$，$D$ 取充分大的常数 | [OMv](docs/WINDOW-FOLD.md#cost) 排除 $O(N^{\min(2\rho,1)-\epsilon})$ |

表中增长指数取不超过一的正有理数。见[联合下界](docs/WINDOW-FOLD.md#cost)、[时钟](docs/WINDOW-FOLD.md#clock)、[生成器](scripts/window_fold.py)、[物理测试](scripts/check_window_fold.py)与[证明边界](docs/WINDOW-FOLD.md#scope)。

[WindowFold](Lean/Incidence/WindowFold.lean) · [WindowBands](Lean/Incidence/WindowBands.lean) · [WindowVolume](Lean/Incidence/WindowVolume.lean) · [WindowTicks](Lean/Incidence/WindowTicks.lean)

<a name="interval-peel"></a>

### 什么时候可以跳过显式展开见证？

[区间定理](docs/INTERVAL-PEEL.md#result) · [英文证明](THEOREMS.md#interval-peel) · [文献对照](docs/PRIORITY.md#interval-peel)

一个见证可向连续多项需求提供同一个键。[两层区间计数](docs/INTERVAL-PEEL.md#proof)处理同键重叠与对象依赖，描述长度为 $L$ 时，全部标量层号用 $O(L\log(2+L))$ 时间和线性空间求得。在[时序事件](docs/INTERVAL-PEEL.md#events)上，Core 的描述长度为 $O(N)$，Truss 为 $O(N+P)$，$P$ 计实际扫描的全部近邻事件对。上述实例族中速率达到 $\sqrt N$ 时，指定半径的 Core 重算匹配下界指数。

[算法](scripts/interval_peel.py) · [测试](scripts/check_interval_peel.py) · [Lean](Lean/Incidence/IntervalPeel.lean) · [核验范围](docs/INTERVAL-PEEL.md#scope)

<a name="bitruss-peak"></a>

### 哪一条边必须立即给出答案？

[分界表](docs/BITRUSS-PEAK.md#result) · [英文证明](THEOREMS.md#bitruss-peak) · [文献对照](docs/PRIORITY.md#bitruss-peak)

二部图逐边插入，零失效。表中数字表示每步允许多少个新生极大二部团时，OMv 首次排除 $O(N^{1/2-\epsilon})$ 更新时间。$N$ 界住点数与最终边数之和。算法只收到编辑位置。

| 蝴蝶支撑二 | 最坏单步 | 摊还 |
|---|---:|---:|
| 报告有无旧边晋升 | [4](docs/BIPARTITE.md#switch) | [4](docs/BIPARTITE.md#switch) |
| 读新边，或维护整层并支持常数时间读取 | **[3](docs/BITRUSS-PEAK.md#lower)** | [4](docs/BIPARTITE.md#feedback-read) |

三新生时，[延迟重放](docs/BITRUSS-PEAK.md#clock)仍可在最坏 $O(N^{35/72}\log N)$ 时间定位旧边晋升。下界利用同一写入前缀可接[许多不同的最后一步](docs/BITRUSS-PEAK.md#host)。如果冻结双阈值均至少为二的全部二部核，每个点至多编辑两次，整层恢复为[最坏常数时间](docs/BITRUSS-PEAK.md#upper)。

[核验范围](docs/BITRUSS-PEAK.md#scope) · [实体图回归](scripts/check_bitruss_peak.py) · [PeakBox](Lean/Incidence/PeakBox.lean) · [PeakProbe](Lean/Incidence/PeakProbe.lean) · [PeakFreeze](Lean/Incidence/PeakFreeze.lean) · [PeakQuota](Lean/Incidence/PeakQuota.lean) · [PeakClock](Lean/Incidence/PeakClock.lean)

<a name="cube-depth"></a>

### 如果每次询问剥离配额只读一位，问题有多难？

[定理](docs/CUBE-DEPTH.md#result) · [英文证明](THEOREMS.md#cube-depth) · [文献对照](docs/PRIORITY.md#cube-depth)

[七类图的宿主](docs/CUBE-DEPTH.md#hosts)均可令每个开关只插入一条记录，任一有效 Core 或 Truss 查询只读一位，每位都有对应配额。初始无达标团，插入批次隐藏，团门槛随输入给出。问题是能否设计精确策略，在每条路径上至多问 $k$ 次就判断达标团是否存在。

| 预算与查询轮数 | 完全复杂度类 |
|---|---|
| 固定 $k$，任意正轮数上限 | [$\mathrm{coBH}_{2^{k+1}-1}$](docs/CUBE-DEPTH.md#rank) |
| 固定 $k\ge1$，另保证全开有团 | [$\mathrm{BH}_{2^{k+1}-2}$](docs/CUBE-DEPTH.md#rank) |
| 输入 $k\le\lfloor\log_2 N\rfloor$，编码长 $N$ | [$\Theta_2^P$](docs/CUBE-DEPTH.md#rank) |
| 输入预算，一轮 | [$\Pi_2^P$](docs/CUBE-DEPTH.md#rounds) |
| 输入预算，固定 $r\ge2$ 轮 | [$\Sigma_{2r-1}^P$](docs/CUBE-DEPTH.md#rounds) |
| 输入预算，轮数随输入或不限轮 | [PSPACE](docs/CUBE-DEPTH.md#game) |

**困难性从哪里来？** [七位单调函数](docs/CUBE-DEPTH.md#terminal)在特定限制下可以省一问。[行列构造](docs/CUBE-DEPTH.md#block)使任意首问后仍能保留一个困难分支。把含 $n$ 对量词的公式化为[只含正文字的三层公式](docs/CUBE-DEPTH.md#formula)，真时最优深度为 $15n+6$，假时为 $15n+7$。量词博弈思路来自[一般电路归约](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/LIPIcs.STACS.2025.66/LIPIcs.STACS.2025.66.pdf#page=9)。

[如何识别独立位承诺](docs/CUBE-DEPTH.md#recognition) · [验证范围](docs/CUBE-DEPTH.md#scope) · [六位全枚举](scripts/check_cube_depth.py) · [预算复算](scripts/check_cube_rank.py) · [布尔层级](https://userpages.cs.umbc.edu/chang/papers/Q32/Q32.pdf#page=3)

Lean 4　[CubeSix](Lean/Incidence/CubeSix.lean) · [CubeTerminal](Lean/Incidence/CubeTerminal.lean) · [CubeBlock](Lean/Incidence/CubeBlock.lean) · [CubeFocus](Lean/Incidence/CubeFocus.lean) · [CubeChoice](Lean/Incidence/CubeChoice.lean) · [CubeGame](Lean/Incidence/CubeGame.lean) · [CubeFormula](Lean/Incidence/CubeFormula.lean) · [CubeRank](Lean/Incidence/CubeRank.lean)

<a name="chain-depth"></a>

### 下一问该选哪个核层？

[精确分类](docs/CHAIN-DEPTH.md#result) · [英文证明](THEOREMS.md#chain-depth) · [文献对照](docs/PRIORITY.md#chain-depth)

每个隐藏开关只控制一条记录，整批同向插入或删除。一次问一个核层是否有点改变，目标是判断更新后是否存在达标团。团大小和查询预算随输入给出。**即使看完全表一定能判断，判定预算是否足够仍是 PSPACE 完全问题。** 普通图和每个固定秩 $s\ge2$ 的完整超边核均成立。

两个开关共用中心，两层只可能回答 $00,10,11$。利用这组[阈值](docs/CHAIN-DEPTH.md#gate)和[末端的一问之差](docs/CHAIN-DEPTH.md#end)，把含 $n$ 对量词的[公式](docs/CHAIN-DEPTH.md#game)化成查询问题。[最优深度](docs/CHAIN-DEPTH.md#cost)在公式为真时恰为 $5n+3$，为假时恰为 $5n+4$。[同图构造](docs/CHAIN-DEPTH.md#host)还允许混问 Core 和 Truss，两表只比较共存对象时，最优预算不变。

[一般电路的先行工作](docs/PRIORITY.md#chain-depth)已使用成对变量表达选择，并用备用任务限制提前查询。本次候选贡献限于单调目标、固定阈值查询和单记录图实现的组合。

[形式化范围](docs/CHAIN-DEPTH.md#scope) · [最优树复算](scripts/check_chain_depth.py) · [完整宿主复算](scripts/check_chain_hosts.py) · [一般电路的先行证明](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/LIPIcs.STACS.2025.66/LIPIcs.STACS.2025.66.pdf#page=7)

Lean 4　[ChainDepth](Lean/Incidence/ChainDepth.lean) · [ChainGuard](Lean/Incidence/ChainGuard.lean) · [ChainChoice](Lean/Incidence/ChainChoice.lean) · [ChainModel](Lean/Incidence/ChainModel.lean) · [ChainGame](Lean/Incidence/ChainGame.lean)

<a name="core-forest"></a>

### 哪些剥离层可以一起变化？

[定理表](docs/CORE-FOREST.md#result) · [英文证明](THEOREMS.md#core-forest) · [文献对照](docs/PRIORITY.md#core-forest)

每位一条记录，批次只插入或只删除。[不变的层](docs/CORE-FOREST.md#cuts)把变化分隔开。在[核层森林](docs/CORE-FOREST.md#image)中，一层变化则其后代都要变化，所有满足此条件的集合都能实现。[任意森林的构造和三点混合反例](docs/CORE-FOREST.md#converse)

| 恢复一般团的轮数 | 标量 Core | 普通 Truss |
|---|---|---|
| 1 | $\Pi_2^P$ · [最后一轮](docs/CORE-FOREST.md#probes) | $\Sigma_3^P$ · [证明](docs/BATCH-GAME.md#result) |
| 固定 $r\ge2$ | $\Sigma_{2r-1}^P$ · [轮次转移](docs/CORE-FOREST.md#clock) | $\Sigma_{2r+1}^P$ · [证明](docs/BATCH-GAME.md#result) |
| 轮数上限随输入给出 | PSPACE · [变轮数](docs/CORE-FOREST.md#result) | PSPACE · [证明](docs/BATCH-GAME.md#result) |
| 不限轮数 | PSPACE · [短链](docs/CHAIN-DEPTH.md#cost) | PSPACE · [证明](docs/BATCH-GAME.md#result) |

各格为隐藏插入批次、预算随输入给出时的完全问题。[末轮唯一最小清单](docs/CORE-FOREST.md#probes) · [增加一轮的归约](docs/CORE-FOREST.md#clock) · [Truss 证明](docs/BATCH-GAME.md#result)。

[同图归约](docs/CORE-FOREST.md#lift)　在 $19n$ 个点上，原核数同时成为一条辐条的支撑层号和一个点平移后的核数。每个原极大团有 $n^2+1$ 份扩展，每条编辑仍只改一条边，常驻边数为二次量级。

[形式化范围](docs/CORE-FOREST.md#scope) · [森林复算](scripts/check_core_forest.py) · [轮次复算](scripts/check_forest_clock.py) · [全层与极大团复算](scripts/check_forest_lift.py) · [已有批次上界](https://qiangshenghua.github.io/papers/TBD2024.pdf#page=5)

Lean 4 · [CoreForest](Lean/Incidence/CoreForest.lean) · [ForestLoss](Lean/Incidence/ForestLoss.lean) · [ForestProbes](Lean/Incidence/ForestProbes.lean) · [ForestClock](Lean/Incidence/ForestClock.lean) · [ForestLift](Lean/Incidence/ForestLift.lean)

<a name="menu-shift"></a>

### 一条输入记录能同时支持几种读数？

[定理表](docs/MENU-SHIFT.md#result) · [英文证明](THEOREMS.md#menu-shift) · [文献对照](docs/PRIORITY.md#menu-shift)

| 宿主 | 保持什么 | 如何实现 |
|---|---|---|
| 固定秩 $s\ge3$ 的均匀超图 | 原输入、原可选记录 | [补偿常驻点对共度](docs/MENU-SHIFT.md#contact)，可独立指定[两套支撑列、核变化位和超团验证器](docs/MENU-SHIFT.md#four) |
| 有向图或时序图 | 每位一条记录，任意轮数 $r\ge1$ | 增加辅助位。行号长 $t$ 时，各轮最优查询次数[精确增加同一个 $g=O(t)$](docs/MENU-SHIFT.md#cost)，[每个配额至多接触一个团输入](docs/MENU-SHIFT.md#degree) |

**[一问或无解](docs/MENU-SHIFT.md#weight)。** 普通、完整超边、有向和事件核，即使全表只有一种非常数回答，任意固定正常数预算下，判定能否恢复一般团存在性仍为 $\Pi_2^P$ 完全。

后者使用[已有的防诬陷码](https://epubs.siam.org/doi/10.1137/S0895480101384633)来[解码差异](docs/MENU-SHIFT.md#code)并[处理全部掩码](docs/MENU-SHIFT.md#guard)。前者采用[超图三角形定义](https://www.vldb.org/pvldb/vol18/p2185-qin.pdf#page=2)，两套支撑独立剥离。[形式化范围](docs/MENU-SHIFT.md#scope) · [掩码复算](scripts/check_menu_shift.py) · [宿主复算](scripts/check_menu_hosts.py)

Lean 4 · [MenuShift](Lean/Incidence/MenuShift.lean) · [MenuCode](Lean/Incidence/MenuCode.lean) · [MenuGuard](Lean/Incidence/MenuGuard.lean) · [MenuContact](Lean/Incidence/MenuContact.lean) · [MenuWeight](Lean/Incidence/MenuWeight.lean)

<a name="batch-game"></a>

### 从指定开关到任意达标团，复杂度会怎样变化？

**[原创分类候选](docs/BATCH-GAME.md#result)**　隐藏批次插入后，每次只问一个配额上是否有旧对象新入层。每轮同时提交，判定最坏路径的**总查询次数**能否控制在给定预算内。一般团的大小随输入给出。[英文证明](THEOREMS.md#batch-game) · [查新与归属](docs/PRIORITY.md#batch-game)

| 轮数 | 指定开关 | 一般团 | 证明 |
|---|---|---|---|
| 1 | $\Sigma_2^P$ | $\Sigma_3^P$ | [量词上界](docs/BATCH-GAME.md#upper) |
| 2 | $\Sigma_4^P$ | $\Sigma_5^P$ | [强制查询顺序](docs/BATCH-GAME.md#slots) |
| 固定 $r\ge1$ | $\Sigma_{2r}^P$ | $\Sigma_{2r+1}^P$ | [任意子批次](docs/BATCH-GAME.md#rails) |
| 不限 | PSPACE | PSPACE | [深度](docs/EXACT-PROBES.md#depth) |

各格表示完全问题，适用范围见[图型与包长表](docs/BATCH-GAME.md#result)。普通图 [Truss](docs/BATCH-GAME.md#support) 每位只用一条边。另见[双配额与时间](docs/BATCH-GAME.md#degree)、[可变部数的一元预算](docs/BATCH-GAME.md#parts)。普通图单记录 Core 即使[不限预算](docs/BATCH-GAME.md#scalar)，恢复一般团存在性也为 $\Pi_2^P$ 完全。给定预算时见[限轮](#core-forest)与[不限轮](#chain-depth)分类。

[形式化边界](docs/BATCH-GAME.md#scope) · [策略搜索](scripts/check_batch_game.py) · [19 部实体图](scripts/check_batch_parts.py) · [偶数层的已有工作](https://doi.org/10.1016/j.tcs.2008.08.034)

Lean 4 · [BatchSlots](Lean/Incidence/BatchSlots.lean) · [BatchTiming](Lean/Incidence/BatchTiming.lean) · [BatchGame](Lean/Incidence/BatchGame.lean) · [BatchRails](Lean/Incidence/BatchRails.lean) · [BatchVisible](Lean/Incidence/BatchVisible.lean)

<a name="exact-probes"></a>

### 剥离层能否精确告诉我们团已出现？

**[原创分类候选](docs/EXACT-PROBES.md#result)**　隐藏批次中的一条可选记录能补成指定团。每次只能问某一配额上是否有旧对象新入层。可问哪些问题由图决定，所有批次都必须答对。[英文证明](THEOREMS.md#exact-probes) · [逐项查新](docs/PRIORITY.md#exact-probes)

| 问题 | 结论 | 证明 |
|---|---|---|
| 普通图要问几次？ | 每位一条边时，Core 一问或无解。Truss 可达固定 $2^d+1$ 次、自适应 $d+1$ 次。 | [标量交换](docs/EXACT-PROBES.md#scalar) · [两列扩展](docs/EXACT-PROBES.md#pair) |
| 给定预算，能否设计方案？ | 可实现任意列族的固定维度模型，预选为 $\Sigma_2^P$ 完全，自适应深度为 PSPACE 完全。 | [深度归约](docs/EXACT-PROBES.md#depth) · [度数](docs/EXACT-PROBES.md#degree) · [支撑](docs/EXACT-PROBES.md#support) |
| 若部数可变？ | 二元预算下两者均 NEXP 完全。 | [配额寻址](docs/EXACT-PROBES.md#parts) |
| 并行分几轮有何差别？ | $d=4$ 时，允许一至五轮的最少总查询数依次为 **17、8、7、6、5**。 | [精确轮数公式](docs/EXACT-PROBES.md#rounds) · [已有树搜索界](https://arxiv.org/pdf/1104.5098#page=7) |

[形式化范围与开放问题](docs/EXACT-PROBES.md#scope) · [穷举复算](scripts/check_exact_probes.py) · [实体图](scripts/check_probe_channels.py) · [电路判定树原文](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/LIPIcs.STACS.2025.66/LIPIcs.STACS.2025.66.pdf#page=4)

Lean 4 · [ExactMarker](Lean/Incidence/ExactMarker.lean) · [ExactTree](Lean/Incidence/ExactTree.lean) · [ExactScalar](Lean/Incidence/ExactScalar.lean) · [ExactRails](Lean/Incidence/ExactRails.lean) · [ExactRounds](Lean/Incidence/ExactRounds.lean)

<a name="probe-cover"></a>

### 预选哪些层才能检测任意批次？

**[跨七种图型的原创分类候选](docs/PROBE-COVER.md#result)**　每次检查一组配额，询问是否有旧对象相对初图新入层。预先选至多 $k$ 组，要求任何批次的非空变化都能被发现。[查新与归属](docs/PRIORITY.md#probe-cover) · [英文证明](THEOREMS.md#probe-cover)

| 模型 | 选层问题的复杂度 | 证明 |
|---|---|---|
| 普通图与均匀超图的标量核 | 单记录包 P 完全，固定包长上限 ≥2 为 $\Theta_2^P$ 完全，不限包长为 $\Sigma_2^P$ 完全 | [层数界](docs/PROBE-COVER.md#packets) · [团报警](docs/PROBE-COVER.md#alarm) |
| 有向、符号、两岸门槛至少二的二部、固定多部 Core、事件 Core | 每位一条记录已 $\Sigma_2^P$ 完全 | [双配额](docs/PROBE-COVER.md#pairs) · [时间](docs/PROBE-COVER.md#time) |
| 固定维数 Truss，三部正配额除外 | $\Sigma_2^P$ 完全 | [共用开关](docs/PROBE-COVER.md#support) · [锥提升](docs/PROBE-COVER.md#cone) |
| 两岸允许一的二部 Core、三部 Truss | NP 完全 | [小配额的作用](docs/PROBE-COVER.md#fringe) |
| 部数可变，两张表分别成立 | 一元 $k$ 为 $\Sigma_2^P$ 完全，二元 $k$ 为 NEXP 完全 | [下标编码](docs/PROBE-COVER.md#index) |

[隐藏批次可需 $m/2+1$ 次确定性检查，随机抽两次已足够](docs/PROBE-COVER.md#cover) · [覆盖矩阵](docs/PROBE-COVER.md#family) · [形式化边界](docs/PROBE-COVER.md#scope) · [实体构造](scripts/probe_program.py) · [小图复算](scripts/check_probe_cover.py) · [跨图复算](scripts/check_probe_channels.py)

Lean 4 · [ProbePalette](Lean/Incidence/ProbePalette.lean) · [ProbeCover](Lean/Incidence/ProbeCover.lean) · [ProbeCost](Lean/Incidence/ProbeCost.lean) · [ProbeIndex](Lean/Incidence/ProbeIndex.lean)

<a name="three-profiles"></a>

### 同一张多部图上的三份精确计数

**[原创定理候选](docs/THREE-PROFILES.md#result)**　部数可变、配额为正时，每位一条星边即可分别计数三个验证器接受的 $(Y,w)$，其中 $Y\subseteq X$，初始计数均为零。最多一个旧点和一条旧边的标签增长，每个增量都是新的极大向量。[归属与查新边界](docs/PRIORITY.md#three-profiles)

[唯一横截团](docs/THREE-PROFILES.md#choices) · [赋值编码](docs/THREE-PROFILES.md#code) · [度隔离](docs/THREE-PROFILES.md#core) · [端点测试](docs/THREE-PROFILES.md#support) · [保计数 #P 界、批次模式与在线代价](docs/THREE-PROFILES.md#cost) · [英文证明](THEOREMS.md#three-profiles) · [证据范围](docs/THREE-PROFILES.md#scope) · [实体构造](scripts/three_profiles.py) · [测试](scripts/check_three_profiles.py)

相关论文 · [Multilayer cores](https://fgullo.github.io/files/papers/CIKM17_MLCores.pdf#page=3) · [FirmTruss](https://www.vldb.org/pvldb/vol16/p505-behrouz.pdf#page=4) · [Sun et al.](https://www.comp.hkbu.edu.hk/~xinhuang/publications/pdfs/SIGMOD2026-BiCore.pdf#page=19)

Lean 4 · [QuotaBirth](Lean/Incidence/QuotaBirth.lean) · [QuotaOrder](Lean/Incidence/QuotaOrder.lean)

<a name="arc-budget"></a>

### 有向图节省输入弧要付出多少宿主空间？

**[原创定理候选](docs/ARC-BUDGET.md#result)**　从 $2m$ 节省 $q$ 条弧，宿主规模取描述长度和 $2^q$ 的多项式即可。存在多项式规模函数，即使不限端点也需要 $2^{\Omega(q)}$ 个点。分别适用于互逆弧团和无反向弧对输入上的传递锦标赛。精确常数仍开放。[查新](docs/PRIORITY.md#arc-budget)

[固定测试电路](docs/ARC-BUDGET.md#tests) · [见证计数](docs/ARC-BUDGET.md#merge) · [环流支撑](docs/ARC-BUDGET.md#support) · [入出度配额](docs/ARC-BUDGET.md#degree) · [复杂度与证明范围](docs/ARC-BUDGET.md#cost) · [英文证明](THEOREMS.md#arc-budget) · [部件测试](scripts/check_arc_budget.py)

相关论文 · [D-core maintenance](https://doi.org/10.1109/ICDE65448.2025.00058) · [Parallel D-core](https://www.vldb.org/pvldb/vol17/p2654-luo.pdf#page=1) · [D-truss](https://www.vldb.org/pvldb/vol16/p2199-tian.pdf#page=3)

Lean 4 · [ArcMerge](Lean/Incidence/ArcMerge.lean) · [ArcChunk](Lean/Incidence/ArcChunk.lean) · [ArcOffset](Lean/Incidence/ArcOffset.lean)

<a name="trace-budget"></a>

### 记录之间的交叠决定共用成本

**[原创定理候选](docs/TRACE-BUDGET.md#result)**　固定秩 $r\ge2$，所有可选记录必须包含指定的 $s<r$ 个公共点。给定两个空输入取假的任意单调电路和一个存在性验证器，用同一张图在所有输入子集上分别读出旧诱导核数是否改变、旧单纯形支撑层号是否改变、目标团是否存在。[首创性核查](docs/PRIORITY.md#trace-budget)

**事先指定记录。** 当 $m\ge2q+1$ 时，前 $q$ 个输入能各用指定的一条记录，当且仅当每个非空下标集合都能找到一个公共点以外的点，恰好属于这些下标对应的记录。[合并见证](docs/TRACE-BUDGET.md#merge) · [必要性](docs/TRACE-BUDGET.md#cells) · [充分性](docs/TRACE-BUDGET.md#layout)

**允许自由选包。** 令 $d=r-s$，$b=1+\lfloor\log_2 d\rfloor$。当 $m\ge(2b+4)^3$ 时，最坏最小总数恰为 $2m-b$ 条可选记录。$d\le2$ 时从 $m\ge14$ 已成立。中间规模的一般情形仍开放。[先于宿主固定的测试电路](docs/TRACE-BUDGET.md#codes)

| 每条记录的自由点数 | 1 | 2 或 3 | 4 至 7 | 8 至 15 |
|---|---|---|---|---|
| [大规模精确总数](docs/TRACE-BUDGET.md#result) | $2m-1$ | $2m-2$ | $2m-3$ | $2m-4$ |

[核层隔离](docs/TRACE-BUDGET.md#degree) · [单纯形计算与交集层号冻结](docs/TRACE-BUDGET.md#simplex) · [批次与在线界](docs/TRACE-BUDGET.md#cost) · [英文证明](THEOREMS.md#trace-budget) · [验证边界](docs/TRACE-BUDGET.md#scope) · [实体构造](scripts/trace_budget.py) · [复算](scripts/check_trace_budget.py)

Lean 4 · [TraceUnion](Lean/Incidence/TraceUnion.lean) · [TraceCell](Lean/Incidence/TraceCell.lean) · [TraceCount](Lean/Incidence/TraceCount.lean) · [TraceTest](Lean/Incidence/TraceTest.lean) · [TraceGate](Lean/Incidence/TraceGate.lean)

<a name="single-input"></a>

### 一条记录同时控制三种结构

**[原创表示定理候选](docs/SINGLE-INPUT.md#result)**　任选两个空输入取假的单调电路和一个存在性验证器。每行只造一张图，任取同一组 $m$ 条星形记录的子集。两个电路分别决定对应旧表是否有任何变化，验证器决定目标团是否存在。输入包非空且两两不交，故 $m$ 已最优。[首创性核查](docs/PRIORITY.md#single-input)

| 宿主与证明 | Core 表 | Truss 表 | Clique 查询 |
|---|---|---|---|
| [平衡符号图](docs/SINGLE-INPUT.md#signed) | 正负度下限 $a,b\ge1$ | 平衡三角形 | 总大小，无阵营配额 |
| [两个时间戳](docs/SINGLE-INPUT.md#time) | 所有半径的旧事件 | 所有半径的旧事件 | 固定两日窗内每对出现过 |
| [二部图](docs/SINGLE-INPUT.md#quota) | 两岸配额均 $\ge2$ | [蝴蝶](docs/SINGLE-INPUT.md#wing) | [有序二部团](docs/SINGLE-INPUT.md#selector) |

二部核若计入单岸配额为一的坐标，每次插入都会被察觉。时序构造允许补录早期事件。[Sun 等](https://doi.org/10.1145/3786618)已把多种剥离任务归约到二部核。其[格与蝴蝶的关联图](https://www.comp.hkbu.edu.hk/~xinhuang/publications/pdfs/SIGMOD2026-BiCore.pdf#page=7)一次可新增多条关联边。这里计三个查询共用的原始记录。

[英文证明](THEOREMS.md#single-input) · [批次与在线界](docs/SINGLE-INPUT.md#patterns) · [形式化范围](docs/SINGLE-INPUT.md#scope) · [符号与时序](scripts/single_input.py) · [复算](scripts/check_single_input.py) · [二部图](scripts/one_cell.py) · [复算](scripts/check_one_cell.py)

Lean 4 · [SoloQuota](Lean/Incidence/SoloQuota.lean) · [SoloWindow](Lean/Incidence/SoloWindow.lean) · [SoloBoard](Lean/Incidence/SoloBoard.lean)

<a name="high-core"></a>

### 三种结构共用输入边

**[原创定理候选](docs/HIGH-CORE.md#result)**　把可选边分给 $m\ge14$ 个输入，每条只归一个输入，同一宿主要对每个子集都正确。用两个初态为假的单调电路分别指定两张完整旧表是否改变，用一个单调 NP 验证器指定团存在位。只统计可选边。[首创性核查](docs/PRIORITY.md#high-core)

| 最坏总数的精确界 | 共中心 | 任意端点 |
|---|---|---|
| [只准核数从 2 升至 3](docs/STAR-PAIR.md#barrier) | $2m$ | $2m$ |
| [核数晋升层不限](docs/HIGH-CORE.md#lift) | $2m-1$ | [$2m-2$](docs/HIGH-CORE.md#two) |
| [同一时刻，比较初始事件](docs/HIGH-CORE.md#time) | $2m-1$ | $2m-2$ |

把核计算放到高层后，一条输入边可以服务全部三个查询。[对齐晋升层](docs/HIGH-CORE.md#align)和[合并见证](docs/HIGH-CORE.md#merge)限制了这种共用能出现多少次。[下界构造](docs/HIGH-CORE.md#family)在 14 至 68 采用有限验证，从 69 起使用统一证明。

[英文证明](THEOREMS.md#high-core) · [形式化范围](docs/HIGH-CORE.md#scope) · [实体构造](scripts/high_core.py) · [复验](scripts/check_high_core.py)

Lean 4 · [StarLevel](Lean/Incidence/StarLevel.lean) · [StarSplice](Lean/Incidence/StarSplice.lean) · [StarFork](Lean/Incidence/StarFork.lean) · [StarObserved](Lean/Incidence/StarObserved.lean) · [StarShare](Lean/Incidence/StarShare.lean)

<a name="star-pair"></a>

### 选一批插入，能得到哪种组合？

**[原创定理候选](docs/STAR-PAIR.md#result)**　两张完整旧表的变化位可由两个初态为假的单调电路分别指定。同时，团存在位可实现一个单调 NP 判据。[单边障碍](docs/STAR-PAIR.md#barrier)说明了这里与下文符号图定理的假设差别。[首创性核查](docs/PRIORITY.md#star-pair)

初图没有目标团。每包两条共中心边，任选若干包插入。三位依次表示 Core 表相对初态有变化、旧 Truss 表相对初态有变化、当前存在目标团。非常量项给出完全性类别。

| 指定的三位 | 固定五点 | 输入型目标 $k\ge5$ |
|---|---|---|
| [000](docs/STAR-PAIR.md#patterns) | 恒真 | 恒真 |
| [001 或 111](docs/STAR-PAIR.md#patterns) | P | NP |
| [011 或 101](docs/STAR-PAIR.md#patterns) | NP | NP |
| [010、100 或 110](docs/STAR-PAIR.md#patterns) | NP | $\Sigma_2^P$ |

[在线维护](docs/STAR-PAIR.md#online)中，即使每位只插一条边且两表全程冻结，判断五点团是否存在仍有按可选边数计的 OMv 条件下界。

[英文证明](THEOREMS.md#star-pair) · [Core 反馈](docs/STAR-PAIR.md#rings) · [Truss 支撑](docs/STAR-PAIR.md#truss) · [团的标签保护](docs/STAR-PAIR.md#selector) · [形式化范围](docs/STAR-PAIR.md#scope) · [构造](scripts/star_pair.py) · [复算](scripts/check_star_pair.py)

Lean 4 · [StarBarrier](Lean/Incidence/StarBarrier.lean) · [StarFeedback](Lean/Incidence/StarFeedback.lean) · [StarSwitch](Lean/Incidence/StarSwitch.lean) · [StarPattern](Lean/Incidence/StarPattern.lean)

<a name="causes"></a>

### 从单次变化到同一批编辑的每个子集

**[原创表示定理候选](docs/CAUSES.md#shared)**　在同一张全局平衡符号图上，取正度至少一、负度至少三，平衡三角支撑三，团总大小目标 $k\ge7$。让三个开关各控制一个读数，八个子集就能得到八种答案组合。独立性限于这三个指定输出。[首创性核查](docs/PRIORITY.md#causes)

**多少条编辑缺一不可？** 记极小正例的最大大小为 $d$。给定宿主和编辑列表，判断 $d\le b$。[七种图型](docs/CAUSES.md#models)共用下面的[复杂度分类](docs/CAUSES.md#result)，各格均为对应类的完全问题。

| 查询 | $b=1$ | 固定 $b\ge2$ | 输入型 $b$ |
|---|---|---|---|
| [Core 或 Truss 成员位](docs/CAUSES.md#peeling) | P | coNP | coNP |
| [可变大小 Clique 存在位](docs/CAUSES.md#oracle) | $\Theta_2^P$ | $\Theta_2^P$ | $\Pi_2^P$ |

若给全部正确小批次答案，第二行在固定 $b$ 时为 coNP 完全。用这张表做[在线维护](docs/CAUSES.md#online)，承诺 $d\le1$ 时每次常数时间。放宽到 $d\le2$，OMv 排除按可选记录数 $m$ 计的摊还 $O(m^{1-\epsilon})$，即使只要求全假历史快。固定大小的团另有 AC⁰ 识别上界。

[英文证明](THEOREMS.md#causes) · [单边选择](docs/CAUSES.md#selector) · [形式化范围](docs/CAUSES.md#scope) · [实体构造](scripts/causes.py) · [同图复验](scripts/check_causes.py) · [跨图复验](scripts/check_cause_models.py)

Lean 4 · [CauseTable](Lean/Incidence/CauseTable.lean) · [CauseKeyed](Lean/Incidence/CauseKeyed.lean) · [CauseOracle](Lean/Incidence/CauseOracle.lean) · [CauseHub](Lean/Incidence/CauseHub.lean) · [CauseClique](Lean/Incidence/CauseClique.lean)

<a name="fan"></a>

### 一次插入，同时完成任意多个单纯形

**[原创门槛候选](docs/FAN.md#result)**　联合解 $J_1$，冻结旧单纯形参与位，给正确旧联合表。记失效的旧极大面数为 $\ell$，旧记录晋升数为 $D$。[首创性核查](docs/PRIORITY.md#fan)

| 秩 | 全局晋升判定或新记录成员判定 |
|---|---|
| 2–4 | [任意失效预算均在 AC⁰](docs/BLEND.md#unit) |
| 5 | [$\ell\le4$ 时在 AC⁰](docs/FAN.md#rule)，[$\ell=5$ 已 P 完全](docs/FAN.md#gate)。[再冻结第二层](docs/FAN.md#geometry)则任意失效预算均在 AC⁰ |
| 6 及以上 | [零失效已 P 完全](#six) |

五阶有界点度下，局部判据适用时每步 $D\le2$ 可常数时间更新全表。允许五个失效时，即使只在联合解不动、$D=0$ 的历史上要求速度，OMv 也[排除](docs/FAN.md#cost)即时回答的摊还 $O(N^{1/2-\epsilon})$ 更新。

[English proof](THEOREMS.md#fan) · [逐个撤去见证](docs/FAN.md#strip) · [转移证书](docs/FAN.md#trace) · [判定与构造](scripts/fan.py) · [复验](scripts/check_fan.py)

Lean 4 · [FanStrip](Lean/Incidence/FanStrip.lean) · [FanPrune](Lean/Incidence/FanPrune.lean) · [FanRead](Lean/Incidence/FanRead.lean) · [FanLoss](Lean/Incidence/FanLoss.lean) · [FanGate](Lean/Incidence/FanGate.lean)

<a name="five"></a>

### 五阶的一次插入，三个不同的问题

**[原创定理候选](docs/FIVE.md#result)**　联合解 $J_1$ 的两项门槛均为一。冻结旧单纯形参与位，至多完成一个单纯形。记 $D$ 为进入联合解的旧记录数。[困难实例](docs/FIVE.md#blocks)还可[分别冻结各阶面支撑](docs/FIVE.md#freeze)。[文献核查](docs/PRIORITY.md#five)

| 输入 | 计算难度 |
|---|---|
| 给正确旧表 | [全局晋升、新记录成员和 $\min(D,3)$](docs/FIVE.md#rule) 在一致 AC⁰。指定晋升和 $D\ge4$ 均 [P 完全](docs/FIVE.md#cost) |
| [不给旧表](docs/FIVE.md#cost) | 全局晋升和新记录成员均 P 完全 |
| [有界点度，在线自行维护](docs/FIVE.md#cost) | 每步 $D\le2$ 时最坏常数时间更新全表。即使只在每步 $D\le3$ 的历史上要求速度，OMv 也排除全局即时回答的摊还 $O(N^{1/2-\epsilon})$ 更新 |

[English proof](THEOREMS.md#five) · [旧面替换](docs/FIVE.md#transfer) · [八点分类](docs/FIVE.md#trace) · [核验范围](docs/FIVE.md#scope) · [构造](scripts/five.py) · [分类证书](scripts/five_certificate.py) · [复验](scripts/check_five.py)

Lean 4 · [FiveRead](Lean/Incidence/FiveRead.lean) · [FivePrune](Lean/Incidence/FivePrune.lean) · [FiveTrace](Lean/Incidence/FiveTrace.lean) · [FiveCap](Lean/Incidence/FiveCap.lean) · [FiveBlocks](Lean/Incidence/FiveBlocks.lean)

<a name="quiet"></a>

### 从指定记录到整个联合解

**[原创定理候选](docs/QUIET.md#result)**　把[七类显式支撑表](docs/QUIET.md#compiler)编译到同一种有界点度均匀超图，联合剥离 $J_1$ 的两项门槛均为一。每步只新生一个极大面，零失效。答案一直为假时，**新记录也不进联合解**。第一次成功时，线性多条旧记录同时晋升。[文献核查](docs/PRIORITY.md#quiet)

| 同时保持的条件 | 结果 |
|---|---|
| $p\ge6$，分别冻结单纯形层号、交集层号、顶点核数 | [三个单纯形](docs/QUIET.md#site)必须[有读取门才能存活](docs/QUIET.md#contact)。给旧表后，任一旧位晋升、指定晋升、新记录成员均 P 完全 |
| $p\ge7$，另有[各阶面支撑测试全部冻结](docs/QUIET.md#freeze) | 上述困难性仍成立，静态指定成员 P 完全，零与线性间隙也排除 AC⁰ |

[在线下界](docs/QUIET.md#cost)　即使只在联合解从未改变的历史上要求速度，OMv 也排除上述任一即时答案的摊还 $O(N^{1/2-\epsilon})$ 更新。

[中文证明](docs/QUIET.md#result) · [English proof](THEOREMS.md#quiet) · [核验边界](docs/QUIET.md#scope) · [构造](scripts/quiet.py) · [复验](scripts/check_quiet.py)

Lean 4 · [QuietJoin](Lean/Incidence/QuietJoin.lean) · [QuietCut](Lean/Incidence/QuietCut.lean) · [QuietFlow](Lean/Incidence/QuietFlow.lean) · [QuietHit](Lean/Incidence/QuietHit.lean) · [QuietFreeze](Lean/Incidence/QuietFreeze.lean)

<a name="rank-switch"></a>

### 冻结单纯形参与位后，旧记录何时首次晋升？

**[原创定理候选](docs/RANK-SWITCH.md#result)**　在 $p$ 均匀超图上，$J_1$ 要求同一批存活记录中每条都在一个完整单纯形和一个交集三角形内。下列构造均有界点度，恰好新生一个极大面，无失效。[文献核查](docs/PRIORITY.md#rank-switch)

| 冻结哪些旧读数 | 联合解还能发生什么 |
|---|---|
| 只冻单纯形参与位 | [四阶及以下无晋升](docs/BLEND.md#unit)，[五阶首次出现](docs/RANK-SWITCH.md#five) |
| 分别冻结单纯形层号、交集层号、顶点核数 | $p\ge6$ 时[一个输入](docs/RANK-SWITCH.md#switch)能传到[指定旧记录](docs/RANK-SWITCH.md#off)，即使给出旧表，晋升判定仍 P 完全 |
| 再冻结[各阶全部统一单调面测试](docs/RANK-SWITCH.md#freeze) | 六阶有晋升。$p\ge7$ 时保留上述指定目标困难性 |

[静态、并行、在线](docs/RANK-SWITCH.md#cost)　在两个困难范围内，静态成员 P 完全，单步也不能用 AC⁰ 求解。OMv 下不能兼得摊还 $O(N^{1/2-\epsilon})$ 更新和最后一次 $O(N^{1-\epsilon})$ 的固定目标查询。[两点端口](docs/RANK-SWITCH.md#scope)自身会晋升。[三面端口](#quiet)给出了全局下界。

[中文证明](docs/RANK-SWITCH.md#result) · [English proof](THEOREMS.md#rank-switch) · [构造](scripts/rank_switch.py) · [复验](scripts/check_rank_switch.py)

Lean 4 · [RelayJoin](Lean/Incidence/RelayJoin.lean) · [RelayBudget](Lean/Incidence/RelayBudget.lean) · [RelaySwitch](Lean/Incidence/RelaySwitch.lean) · [RelayFreeze](Lean/Incidence/RelayFreeze.lean)

<a name="blend"></a>

### 在同一批存活记录上合并两类支撑

**[原创定理候选](docs/BLEND.md#result)**　在简单 $p$ 均匀超图中，$J_T$ 保留最大的记录集，要求每条记录至少参加一个完整单纯形和 $T$ 个交集三角形。两项单独取门槛一均在 AC⁰ 中，$p=2$ 时两项相同。[优先权核查](docs/PRIORITY.md#blend)

| 输入条件 | 结论 |
|---|---|
| $p\ge3$，固定 $T\ge1$ | [静态成员与单步晋升](docs/BLEND.md#cost)即使点度有界也 P 完全。OMv 下排除摊还 $O(N^{1/2-\epsilon})$ 的全局更新 |
| $p=3,4$，$T=1$，冻结旧记录是否属于单纯形这一位 | [无旧记录晋升](docs/BLEND.md#unit)。只有新记录可能进入，恰好取决于它是否属于某个单纯形。[新位代价](docs/RIDGE-STREAM.md#lower)仍可达到条件平方根界 |
| $p\ge3$，充分大的固定 $T$ | 全部面支撑规则与交集层号[分别冻结](docs/BLEND.md#freeze)，且[单新生、零失效](docs/BLEND.md#backup)时仍有上述困难性 |

[七类显式编码](docs/KEYED.md#model) → [共享输入开关](docs/BLEND.md#compiler) → [两项需求](docs/BLEND.md#ports) → [无标签超图](docs/BLEND.md#geometry)

[English proof](THEOREMS.md#blend) · [核验范围与开放问题](docs/BLEND.md#scope) · [构造](scripts/blend.py) · [复验](scripts/check_blend.py)

Lean 4 · [BlendUnit](Lean/Incidence/BlendUnit.lean) · [BlendCover](Lean/Incidence/BlendCover.lean) · [BlendPairs](Lean/Incidence/BlendPairs.lean) · [BlendFlow](Lean/Incidence/BlendFlow.lean) · [BlendFeedback](Lean/Incidence/BlendFeedback.lean) · [BlendScale](Lean/Incidence/BlendScale.lean) · [BlendFreeze](Lean/Incidence/BlendFreeze.lean)

<a name="tensor-batch"></a>

### 过去的极大面怎样加快未来插入？

**[原创定理候选](docs/TENSOR-BATCH.md#result)**　简单 $p$ 均匀超图中，固定秩 $p\ge3$、每步新生上限 $K$ 和每个 $p-1$ 点集的在线插入上限 $d$。允许失效。$N$ 界住点数加最终记录数。用多项式预处理和空间，确定性地报告全部新生极大面及任一固定阶原始支撑。[优先权核查](docs/PRIORITY.md#tensor-batch)

| 秩 | 单步最坏时间与未闭合区间 |
|---|---|
| [三元](docs/TENSOR-BATCH.md#triple) | $O(N^{0.6635})$。当 $K=4$ 时，报告、判第四个新生和求六点支撑奇偶的 [OMv 条件指数区间](docs/WINDOWS.md#single)为 $[1/3,0.6635]$ |
| [四阶以上](docs/TENSOR-BATCH.md#higher) | $O(N^{5p/(5p+8)})$，四阶可取 $O(N^{1/\sqrt{2}+\epsilon})$。新生预算较小时另见[直接查找](docs/FORK.md#search) |

**证明主线**　每步新解确定[常数个笛卡尔积](docs/TENSOR-BATCH.md#boxes)，描述该记录与未来记录的兼容性。用[加权和找回邻居](docs/TENSOR-BATCH.md#decode)，再[按批更新查询表](docs/TENSOR-BATCH.md#schedule)。[算术步骤](docs/TENSOR-BATCH.md#product)采用 [Chan 等](https://arxiv.org/pdf/2611.06813#page=5)和 [Uznański](https://arxiv.org/pdf/2610.10494#page=2) 的预印本结果。

[English proof](THEOREMS.md#tensor-batch) · [形式化范围与开放问题](docs/TENSOR-BATCH.md#scope) · [参考实现](scripts/tensor_batch.py) · [复验](scripts/check_tensor_batch.py)

Lean 4 · [BatchBox](Lean/Incidence/BatchBox.lean) · [BatchWeight](Lean/Incidence/BatchWeight.lean) · [BatchTriangle](Lean/Incidence/BatchTriangle.lean) · [BatchProduct](Lean/Incidence/BatchProduct.lean) · [BatchCost](Lean/Incidence/BatchCost.lean)

<a name="windows"></a>

### 计数、报告与一位支撑

**[原创定理候选](docs/WINDOWS.md#result)**　固定记录阶 $p$、每步新生上限 $K\ge3$ 和每个 $p-1$ 点集的插入上限 $d$。令 $L=\min(p,K-1)$，$c_i$ 表示剥离前含新记录的 $p+i$ 点面数。[优先权核查](docs/PRIORITY.md#windows)

| 输入与输出 | 结论 |
|---|---|
| [新生数](docs/WINDOWS.md#count)或[一位奇偶](docs/WINDOWS.md#parity) $\left(\sum_{i=2}^L c_i\right)\bmod 2$ | 用 $O(\log(2N))$ 个[诱导实例](docs/WINDOWS.md#trace)恢复全部新解标识，保留 $p,K,d$，允许失效和旧层号变化 |
| [只读末阶或最后一个阈值](docs/WINDOWS.md#single) | 三元 $K=4$ 时，六点面数奇偶、判断第四个新解、报告所有新解在 OMv 下多项式指数相同。额外扫描 $O(1+h)$，$h$ 为最长新解长度 |
| [冻结下界](docs/WINDOWS.md#cone) | $K=3,d=1$ 时，只要固定选阶含至少一个二阶或更高阶，原始支撑异或的指数在 OMv 下恰为 $1/p$ |
| [显式并行输入](docs/WINDOWS.md#parallel) | 新生解特征向量在 AC⁰ 中。支撑奇偶即使只有一个新解且旧位冻结也不在 AC⁰ 中 |

[英文证明](THEOREMS.md#windows) · [七类图适用条件](docs/WINDOWS.md#scope) · [解码器](scripts/window_index.py) · [复验](scripts/check_windows.py)

Lean 4 · [WindowTrace](Lean/Incidence/WindowTrace.lean) · [WindowDecode](Lean/Incidence/WindowDecode.lean) · [WindowParity](Lean/Incidence/WindowParity.lean) · [WindowCone](Lean/Incidence/WindowCone.lean) · [WindowBits](Lean/Incidence/WindowBits.lean)

<a name="couples"></a>

### 用一张固定图维护极大超团

**[原创定理候选](docs/COUPLES.md#result)**　把每条允许插入的记录当作顶点。两条记录的并中若其余必需记录都已预装，就在两点之间连边。固定记录阶 $p$、每步新生上限 $K$ 和每个 $p-1$ 点集参与插入的上限 $d$。[优先权核查](docs/PRIORITY.md#couples)

| 读取内容 | 代价或限制 |
|---|---|
| [先前激活的邻居](docs/COUPLES.md#graph) | $p=3,d=1$ 时与新解标识常数额外时间互换，显式前缀的邻居位在 AC⁰ 中 |
| [不相交邻居](docs/COUPLES.md#repair)与[它们的个数](docs/COUPLES.md#degree) | 名单与标识互换，度数与 $c_p$ 互换，额外代价均为 $O(1+\min(m,h^{p-2}))$ |
| [满足匹配条件](docs/COUPLES.md#filter) | $p=3,K=4,d=1$ 时最坏每步 $O(N^{1/3}\log N)$。OMv 下即使只计数，[冻结实例](docs/COUPLES.md#ice)也要求指数至少 $1/3$ |
| [固定 OR 汇总表](docs/COUPLES.md#load) | 该子类中有[另一批实例](docs/COUPLES.md#random)需要 $\Theta(N^{2/3}/\log N)$ 次桶访问。这个无条件界仅限该模型 |

$m$ 为此前编辑数，$h$ 是最长新解长度，$N$ 界住点数加最终记录数。一般三元情形指数仍未决。[英文证明](THEOREMS.md#couples) · [实体构造](docs/COUPLES.md#host) · [迁移范围](docs/COUPLES.md#scope) · [索引](scripts/couple_index.py) · [宿主](scripts/couple_host.py) · [复验](scripts/check_couples.py)

Lean 4 · [CoupleGraph](Lean/Incidence/CoupleGraph.lean) · [CoupleDecode](Lean/Incidence/CoupleDecode.lean) · [CoupleRepair](Lean/Incidence/CoupleRepair.lean) · [CoupleTrace](Lean/Incidence/CoupleTrace.lean) · [CoupleBatch](Lean/Incidence/CoupleBatch.lean) · [CoupleHost](Lean/Incidence/CoupleHost.lean) · [CoupleIce](Lean/Incidence/CoupleIce.lean) · [CoupleLoad](Lean/Incidence/CoupleLoad.lean)

<a name="sections"></a>

### 从原始支撑读出极大解

**[原创定理候选](docs/SECTIONS.md#result)**　每步插入一个 $p$ 点集 $E$，新生极大面数 $B\le K$，$c_i$ 统计剥离前含 $E$ 的所有 $p+i$ 点面。固定 $p\ge2,K\ge3$。在线算法还固定每个 $p-1$ 点集的插入次数上限 $d$。[文献对照与排除项](docs/PRIORITY.md#sections)

| 可用信息 | 能读出什么 |
|---|---|
| [只给本次各阶扩张点集](docs/SECTIONS.md#rank) | AC⁰ 重建在最坏情形恰需 $\min(p,K)$ 阶，即使[零失效](docs/SECTIONS.md#pair)且[旧面各阶冻结](docs/SECTIONS.md#ice) |
| [一个加权扩张和](docs/SECTIONS.md#score)及当前记录访问 | 多项式预处理后，累计到 $\min(p,K-1)$ 阶即可常数额外时间恢复所有新解标识 |
| [未加权计数](docs/SECTIONS.md#switch) | $K=p+1,d=1$ 时，$B$ 与 $c_p$ 可以互换，每步额外 $O(1+\min(m,h^{p-2}))$ |

$m$ 表示已有插入数，$h$ 为本步最长新解。[交叠敏感的界](docs/SECTIONS.md#cells)给出链接宽度二时的条件紧指数。一般三阶情形仍未决。[英文证明](THEOREMS.md#sections) · [适用范围](docs/SECTIONS.md#scope) · [索引](scripts/section_index.py) · [构造](scripts/section_host.py) · [复验](scripts/check_sections.py)

Lean 4 · [SectionRead](Lean/Incidence/SectionRead.lean) · [SectionRank](Lean/Incidence/SectionRank.lean) · [SectionCode](Lean/Incidence/SectionCode.lean) · [SectionCell](Lean/Incidence/SectionCell.lean) · [SectionSwitch](Lean/Incidence/SectionSwitch.lean) · [SectionBoundary](Lean/Incidence/SectionBoundary.lean) · [SectionIce](Lean/Incidence/SectionIce.lean)

<a name="fork"></a>

### 两个新解和第三个新解之间的分界

**[原创定理候选](docs/FORK.md#result)**　每步插入一条 $p$ 元记录，$p\ge2$。固定记录秩 $p$、每步新生上限 $K$、每个 $p-1$ 点集参与的编辑上限 $d$。初图任意。[文献对照](docs/PRIORITY.md#fork)

| 问题 | 多项式预处理后的结论 |
|---|---|
| [一个面里有多少历史？](docs/FORK.md#capacity) | 至多 $O_{p,K}(d^p)$ 条编辑。即使每步唯一新生，$d$ 的指数也不能降低 |
| [两个标识能读出什么？](docs/FORK.md#seed) | $K\le2$ 时，最坏 $O(1)$ 恢复两个解的标识、长度和交集大小。列出点名另计 |
| [第三个新解有多难？](docs/FORK.md#search) | $K=3$ 时最坏 $O(1+\min(m,h))$，$m$ 为此前操作数，$h$ 为本步最长新解。只报 $B>2$ 时，[OMv 也排除](docs/FORK.md#cost)摊还 $O(N^{1/p-\epsilon})$ |

[矩阵图](docs/FORK.md#bridge)满足 $d=1$ 且零失效。[全阶保护](docs/FORK.md#freeze)和[升至任意秩](docs/FORK.md#lift)让每一阶使用共同单调扩张规则的旧面成员位全部冻结。$N$ 界住点数与记录数之和。[英文证明](THEOREMS.md#fork) · [七种模型、并行电路与缺口](docs/FORK.md#scope) · [索引](scripts/fork_index.py) · [构造](scripts/fork_host.py) · [复验](scripts/check_fork.py)

Lean 4 · [ForkCover](Lean/Incidence/ForkCover.lean) · [ForkBound](Lean/Incidence/ForkBound.lean) · [ForkSeed](Lean/Incidence/ForkSeed.lean) · [ForkMask](Lean/Incidence/ForkMask.lean) · [ForkBridge](Lean/Incidence/ForkBridge.lean) · [ForkLayer](Lean/Incidence/ForkLayer.lean) · [ForkCone](Lean/Incidence/ForkCone.lean)

<a name="ridge-stream"></a>

### 只新生一个极大面，三种读数分别要花多少时间？

**[复杂度分类候选](docs/RIDGE-STREAM.md#result)**　固定 $p\ge2$，每步插入一条秩 $p$ 记录，只新生一个大小至多 $p+1$ 的极大面，零失效。下界还[冻结所有旧面支撑层](docs/RIDGE-STREAM.md#freeze)。$N$ 界住点数与记录数之和，$m\le N$ 是初图多项式预处理后的操作预算，$d$ 限制任意固定 $p-1$ 个点共用的插入次数。令 [文献对照](docs/PRIORITY.md#ridge-stream)

$$
z=\min\{m,d,(N^{p-1}/m^{p-2})^{1/p}\}.
$$

| [读取什么](docs/RIDGE-STREAM.md#read) | 从第一次在线操作计费 |
|---|---|
| [新生长度或新记录的单纯形 Truss 层号](docs/RIDGE-STREAM.md#join) | 总时间 $O_p(mz)$，无需长度上限 |
| [任意点参与数的精确增量](docs/RIDGE-STREAM.md#host) | 总时间 $O_p(mz)$，$d=m$ 时还可去掉长度上限 |
| [该点参与数是否增加](docs/RIDGE-STREAM.md#read) | 给定长度上限时，每次操作最坏常数时间 |

参数按固定多项式尺度增长时，[OMv 猜想排除](docs/RIDGE-STREAM.md#lower)前两行的 $O(mz/N^\epsilon)$ 总时间。取 $p=3,d=m$，平均代价在 $m=\sqrt N$ 时达到 $N^{1/2}$，在 $m=N$ 时降到 $N^{1/3}$，按多项式指数计。[各图型限制](docs/RIDGE-STREAM.md#models) · [English proof](THEOREMS.md#ridge-stream) · [学术归属](docs/PRIORITY.md#ridge-stream) · [审计范围](docs/RIDGE-STREAM.md#scope)

Lean 4 · [RidgeRead](Lean/Incidence/RidgeRead.lean) · [RidgeJoin](Lean/Incidence/RidgeJoin.lean) · [RidgeLevel](Lean/Incidence/RidgeLevel.lean) · [RidgeMatrix](Lean/Incidence/RidgeMatrix.lean) · [RidgeCost](Lean/Incidence/RidgeCost.lean) · [RidgeWindow](Lean/Incidence/RidgeWindow.lean) · [索引与构造](scripts/ridge_index.py) · [复验](scripts/check_ridge_index.py)

<a name="sparse-stream"></a>

### 从一个新生极大面，能追溯多少历史编辑？

**[七类图共用一个历史界](docs/SPARSE-STREAM.md#history)**　每步插入一条秩 $p$ 记录，每点累计至多 $\Delta$ 次编辑，每步至多 $K$ 个新生解。一个当前面至多含有 $(p\Delta)^2(1+\lfloor\log_p K\rfloor)$ 条历史编辑。固定参数时，六类稠密面模型用[预处理索引](docs/SPARSE-STREAM.md#index)就能按新生解总长度加一的线性时间报告变化，无需提供同邻代表。

**[二部图的例外](docs/SPARSE-STREAM.md#result)**　按允许空岸的极大矩形计数。每步零失效 $L=0$，两阈值均至少二的二部核成员位冻结，由此[推出 $\Delta\le2$](docs/SPARSE-STREAM.md#stars)。下界还[冻结所有旧 Bitruss 层号](docs/SPARSE-STREAM.md#hosts)。用 $B$ 记单步新生数，$U,Q$ 分别为摊还更新与最坏查询时间。局部查询只问相对初图的增量，写入时无需报告。

| 接口 | [算法上界](docs/SPARSE-STREAM.md#trade) | [OMv 下的限制](docs/SPARSE-STREAM.md#lower) |
|---|---|---|
| [立即报告新生数](docs/SPARSE-STREAM.md#stars) | $K\le2$ 时常数，否则 $O(\sqrt N)$ | $K=3$ 时只判 $B>2$ 已排除 $O(N^{1/2-\epsilon})$ |
| [局部增否，或 $K\le3$ 时精确增量](docs/SPARSE-STREAM.md#trade) | $U=O(\lceil N/t\rceil),Q=O(t)$，覆盖 $1\le t\le N$ | 指数满足 $u+q\ge1$ |
| [$K\ge4$ 时精确增量](docs/SPARSE-STREAM.md#hosts) | 同式取到 $t=\lceil\sqrt N\rceil$，另有 $(1,N)$ | 另须 $u\ge1/2$ 或 $q\ge1$，这一条只需最后读一次固定点 |

$N$ 计点与记录。$u,q$ 为多项式预处理后 $U,Q$ 的多项式指数。[English proof](THEOREMS.md#sparse-stream) · [学术归属](docs/PRIORITY.md#sparse-stream) · [审计范围](docs/SPARSE-STREAM.md#scope)

Lean 4 · [SparseHistory](Lean/Incidence/SparseHistory.lean) · [SparseMask](Lean/Incidence/SparseMask.lean) · [SparseStars](Lean/Incidence/SparseStars.lean) · [SparseMiddle](Lean/Incidence/SparseMiddle.lean) · [SparseIce](Lean/Incidence/SparseIce.lean) · [SparseMatrix](Lean/Incidence/SparseMatrix.lean) · [SparseBudget](Lean/Incidence/SparseBudget.lean) · [索引](scripts/sparse_stream.py) · [构造](scripts/sparse_hosts.py) · [复验](scripts/check_sparse_stream.py)

<a name="contact-filters"></a>

### 总层号能隐藏一个困难的子问题吗？

取三条两两相交、三者无共点的超边。把三对交集大小排序为 $(a,b,c)$，选定若干形状，按它们的支撑反复剥离。每条辅助记录至多接触一个原点。

**[充要判据](docs/CONTACT-FILTERS.md#result)**　用总共 $O_p(n)$ 个点预装固定扩充，让任意插入历史中所有旧层号不动，当且仅当所选形状中至少有一个 $a+b+c$ 最小者满足 $a=b=1$。[必要性](docs/CONTACT-FILTERS.md#limit)从一条记录开始。[同一个构造](docs/CONTACT-FILTERS.md#build)给所有通过判据的选择提供[共同删除次序](docs/CONTACT-FILTERS.md#count)。

| 统计哪些形状？ | 结论 |
|---|---|
| [全部形状](docs/CONTACT-FILTERS.md#rows) | 即使交集型 Truss 与所有面支撑阶同时冻结，局部极大解计数仍保持 $N^{1/p}$ 的条件紧指数。 |
| [秩四只数 $(1,2,2)$](docs/CONTACT-FILTERS.md#sparse) | 仅这一项就能模拟普通图 Truss 剥离，同时冻结其余各形状层号与总层号。 |
| [任一 $b\ge2$ 的精确形状](docs/CONTACT-FILTERS.md#hard) | 固定支撑至少二时，静态成员与单步晋升均 P 完全。OMv 猜想排除全局晋升位摊还 $O(N^{1/2-\epsilon})$ 更新。 |

[English proof](THEOREMS.md#contact-filters) · [学术归属](docs/PRIORITY.md#contact-filters) · [审计范围](docs/CONTACT-FILTERS.md#scope)

Lean 4 · [ContactTest](Lean/Incidence/ContactTest.lean) · [ContactGeometry](Lean/Incidence/ContactGeometry.lean) · [ContactScale](Lean/Incidence/ContactScale.lean) · [ContactBudget](Lean/Incidence/ContactBudget.lean) · [ContactPeel](Lean/Incidence/ContactPeel.lean) · [ContactLift](Lean/Incidence/ContactLift.lean) · [ContactPacking](Lean/Incidence/ContactPacking.lean) · [计数](scripts/contact_filters.py) · [复验](scripts/check_contact_filters.py)

<a name="facet-rows"></a>

### 一个新生极大解能编码什么？

每次插入都让全局计数加一。哪些点多参与了一个解？即使 Core、Truss 以及所有更高阶的旧标签全部冻结，答案也可以是布尔矩阵中任意一行。[证明](docs/FACET-ROWS.md#freeze)在每行留下两个缺口，对任意固定记录秩 $p\ge2$ 成立。

| 任务 | 结论 |
|---|---|
| [静态与并行](docs/FACET-ROWS.md#upper) | 显式关系表上，固定新生预算，单步恢复完整变化列表或报告超限在 AC⁰。 |
| [在线报告](docs/FACET-ROWS.md#upper) | 给一个插后同邻代表，每步至多 $K$ 个新生。列出全部新生和失效的时间与实际写出的点名数成正比，解长可以增长。 |
| [任意点在线查询](docs/FACET-ROWS.md#cost) | 更新 $O_{p,K}(N^{1/p})$，常数时间读净增。即使单新生零失效，OMv 猜想也排除更新与查询之和摊还 $O(N^{1/p-\epsilon})$。 |
| [二部团例外](docs/FACET-ROWS.md#rectangle) | 同岸同邻迫使每个新生对应一个不同的失效解。去掉同邻承诺，两新生足以实现下界，冻结全部 Bitruss 层和双配额均至少二的所有核。 |

$N$ 计点和记录。固定 $p,K$ 时索引用多项式预处理。[七种模型](docs/FACET-ROWS.md#models) · [中文证明](docs/FACET-ROWS.md#result) · [English proof](THEOREMS.md#facet-rows) · [学术归属](docs/PRIORITY.md#facet-rows) · [审计范围](docs/FACET-ROWS.md#scope)

Lean 4 · [FacetDebt](Lean/Incidence/FacetDebt.lean) · [FacetGate](Lean/Incidence/FacetGate.lean) · [FacetBlocks](Lean/Incidence/FacetBlocks.lean) · [FacetFreeze](Lean/Incidence/FacetFreeze.lean) · [FacetPeer](Lean/Incidence/FacetPeer.lean) · [索引](scripts/facet_rows.py) · [复验](scripts/check_facet_rows.py)

<a name="tree-probes"></a>

### Core、Truss 和 Clique 什么时候回答同一个问题？

预装一棵高度为 $L-3$ 的有根树。每次标记一个点，在普通图上只插一条边，插后有一个同邻点。$v$ 或它的后代中是否已有标记？[同一张图上的三问](docs/TREE-PROBES.md#graph)给出完全相同的答案。

| 结构 | 在 $v$ 处读什么 |
|---|---|
| [Core](docs/TREE-PROBES.md#graph) | $v$ 是否在 $(L+3)$-core 中？ |
| [Truss](docs/TREE-PROBES.md#graph) | 边 $zv$ 是否在三角形支撑二的层？ |
| [Clique](docs/TREE-PROBES.md#graph) | $o_v$ 参与的极大团数是否比预装时多？ |

每步恰好新生两个极大团，无失效。每组再加两点就能冻结所有旧层号，仍保留团计数的读数。[另一构造](docs/TREE-PROBES.md#rows)甚至只用一个新生团记录公开矩阵的任意一行。全图总数每次加一，但查询任意点的参与数有无增加，即使允许自适应读取，更新与查询之和仍有摊还 $\Omega(\log N/\log\log N)$ 障碍。

**如果查询必须在读取前选好全部地址呢？** 完美二叉树上，固定查询为 $q$ 次非自适应探测，最优更新代价是 $\Theta_q(H^{1/q})$，其中 $H=\log N/\log\log N$。[上界](docs/TREE-PROBES.md#upper)记录每块首次进入的路径，[下界](docs/TREE-PROBES.md#lower)允许更新自适应和公开时钟。两项之和最优为 $\Theta(\log\log N)$。普通 2-core 和二部 $(2,2)$-core 的最坏常数成员门槛在这个模型下恰为两个同邻点。一个同邻点的**自适应**情形仍未决。

[模型](docs/TREE-PROBES.md#result) · [English proof](THEOREMS.md#tree-probes) · [学术归属](docs/PRIORITY.md#tree-probes) · [审计范围](docs/TREE-PROBES.md#scope)

Lean 4 · [ProbeRanks](Lean/Incidence/ProbeRanks.lean) · [ProbeCount](Lean/Incidence/ProbeCount.lean) · [ProbeBlocks](Lean/Incidence/ProbeBlocks.lean) · [ProbeFaces](Lean/Incidence/ProbeFaces.lean) · [ProbeRows](Lean/Incidence/ProbeRows.lean) · [索引](scripts/tree_probes.py) · [实图](scripts/three_readouts.py) · [复验](scripts/check_tree_probes.py)

<a name="mixed-ports"></a>

### 一次插入的困难性由哪些分量决定？

用[成对端口](docs/MIXED-PORTS.md#cover)表示一条记录的两端，反向要求可以为零。$a\to b$ 表示 $a$ 需要活的 $b$ 邻点。对每个强连通分量 $S$ [求静态类别和全局门槛](docs/MIXED-PORTS.md#blocks) $(K_S,g_S)$。$w_S$ 是它发出的最大配额，含外出项。$d_S$ 是从它可达的所有分量中的最大配额，含自身。源对指恰有两种类型且无外来箭头的分量。

| 问题 | 取下列分量中最难的 $K_S$ |
|---|---|
| [静态成员](docs/MIXED-PORTS.md#result) | 全部 |
| [原图全局晋升](docs/MIXED-PORTS.md#parallel) | 非源对或 $t<w_S$ |
| [原图指定晋升](docs/MIXED-PORTS.md#parallel) | 非源对或 $t<d_S$ |
| [给旧位全局晋升](docs/MIXED-PORTS.md#switch) | $t<g_S$ |
| [给旧位指定晋升](docs/MIXED-PORTS.md#parallel) | $t<d_S$ |

按 AC⁰、L、NL、P 排序，空取 AC⁰。插入后标记端有至少 $t$ 个其他同型点与它有完全相同的带标签邻域，正数时给一个代表名。**例子。** 两类各要对方两份，其中一类还要第三类一份，第三类要第四类五份。两个同邻点时，检测有无晋升在 AC⁰，问指定点是否晋升仍 L 完全，给旧位也一样。

预处理后，[全阴性历史的全局检测](docs/MIXED-PORTS.md#blocks)最坏常数时间恰当 $t\ge\max_S g_S$。[任意历史成员查询](docs/MIXED-PORTS.md#online)另有公式。**自适应读取仍未决。** 配额 $(2,2)$、外出项至多一的源对在一个同邻点时，与[固定树上永久加标和子树判空](docs/MIXED-PORTS.md#pair)双向等价。[生成森林判据](https://arxiv.org/pdf/2509.13584#page=39)已有证明。

[带角色 Truss 与团枚举](docs/MIXED-PORTS.md#scope) · [English proof](THEOREMS.md#mixed-ports) · [学术归属](docs/PRIORITY.md#mixed-ports)

Lean 4 · [MixedCover](Lean/Incidence/MixedCover.lean) · [MixedBlock](Lean/Incidence/MixedBlock.lean) · [MixedReach](Lean/Incidence/MixedReach.lean) · [MixedHull](Lean/Incidence/MixedHull.lean) · [分类器](scripts/mixed_ports.py) · [开关](scripts/mixed_wires.py) · [树索引](scripts/two_core_stream.py) · [复验](scripts/check_mixed_ports.py)

<a name="type-kernel"></a>

### 一张关联图能统一到什么程度？

固定至少三类的连通简单类型图。每个活的 $a$ 点对每个邻型 $b$ 都需要 $k_{ab}>0$ 个活邻点。反复删去剩余行和小于二的类型，记剩余为 $C$。下表中“紧”指每个剩余行和均为二。$M$ 为原表最大值。在剩余单边或星中，把度一端点向唯一剩余邻型的配额各减一，再取**整张表**的最大值 $D$。

| 剩余类型图 | 静态成员 | 全局 $g$ | 成员 |
|---|---|---|---|
| [空](docs/TYPE-KERNEL.md#half) | AC⁰ | $\min_r g_r$ | $M$ |
| [单边](docs/TYPE-KERNEL.md#upper) | 紧时 L 完全，否则 P 完全 | $D$ | $M$ |
| [至少两条边的星](docs/TYPE-KERNEL.md#wires) | 紧时 NL 完全，否则 P 完全 | $D$ | $M$ |
| [其余非空情形](docs/TYPE-KERNEL.md#trim) | 紧时 NL 完全，否则 P 完全 | $M$ | $M$ |

删空时[枚举合法根](docs/TYPE-KERNEL.md#result)，合并根以下的最大配额、半数门槛和两个非叶孩子的竞争。在线两列指达到常数时间所需的最少其他同型同邻点数。插一条边，标记任一端，按插后邻域计，正承诺给一个代表名。预处理后，[全局检测与成员查询](docs/TYPE-KERNEL.md#lower)分别计全程无晋升和任意历史。原图单步沿用静态列。给正确旧位后，两问分别在各自门槛进入 AC⁰，低于门槛时保留静态分类。

**四类例子。** 在 $A-B-C-D$ 上，$B$ 需要六个 $A$ 和三个 $C$，其余配额均为一。静态成员在 AC⁰，全局检测一个同邻点就够，任意成员查询需要六个。给 $A$ 再接一个双向配额均为一的叶型，全局门槛升到三，其他两项不变。[计算过程](docs/TYPE-KERNEL.md#result)

[一张团图与无重复新生枚举](docs/TYPE-KERNEL.md#clique) · [English proof](THEOREMS.md#type-kernel) · [学术归属](docs/PRIORITY.md#type-kernel) · [验证范围](docs/TYPE-KERNEL.md#scope)

[Lean 投影](Lean/Incidence/KernelPeel.lean) · [根判据](Lean/Incidence/KernelCut.lean) · [入选名单](Lean/Incidence/KernelEntry.lean) · [双向门](Lean/Incidence/KernelGate.lean) · [分类器](scripts/type_kernel.py) · [实图接线](scripts/kernel_wires.py) · [复验](scripts/check_type_kernel.py)

<a name="star-quotas"></a>

### 为什么静态判定在 AC⁰，在线却有两道门槛？

有名字的超边每色至少保留 $a_i$ 个点，颜色 $i$ 的点至少属于 $b_i$ 条存活超边。每步插入一条关联。[类型图是星形](docs/STAR-QUOTAS.md#result)，至少两种颜色。写 $H=\{i:b_i\ge2\}$，$A=\max a_i$，$B=\max b_i$，$c=\max_{i\notin H}a_i$，空集取零。

| 模板 | 静态成员 | 全局 $g$ | 成员 $m$ |
|---|---|---|---|
| $H=\varnothing$ | [AC⁰](docs/STAR-QUOTAS.md#projection) | $0$ | $A$ |
| $H=\{h\},a_h=1$ | [AC⁰](docs/STAR-QUOTAS.md#half) | $\max(c,\lfloor B/2\rfloor)$ | $\max(A,B)$ |
| $H=\{h\},a_h\ge2$ | [$(a_h,B)=(2,2)$ 为 L 完全，其余 P 完全](docs/STAR-QUOTAS.md#parallel) | $\max(c,a_h-1,B-1)$ | $\max(A,B)$ |
| $\lvert H\rvert\ge2$ | [恰有两个重色且均为 $(1,2)$ 时 NL 完全，其余 P 完全](docs/STAR-QUOTAS.md#parallel) | $\max(A,B-1)$ | $\max(A,B)$ |

每次标记插入关联的一端，统计插后与它同型且邻域相同的其他点。两列给出保证常数时间所需的最少同邻点数，门槛为正时须给出一个代表名。预处理后，[全局晋升](docs/STAR-QUOTAS.md#upper)计全程阴性历史，[成员查询](docs/STAR-QUOTAS.md#lower)计全部历史。前两行还能[在同一张图上读满部团参与并常数延迟枚举新生团](docs/STAR-QUOTAS.md#clique)。[English proof](THEOREMS.md#star-quotas) · [学术归属](docs/PRIORITY.md#star-quotas)

[Lean 投影](Lean/Incidence/StarLayers.lean) · [单步](Lean/Incidence/StarEdit.lean) · [半数门槛](Lean/Incidence/StarCache.lean) · [名单](Lean/Incidence/StarTrace.lean) · [索引](scripts/star_quotas.py) · [复验](scripts/check_star_quotas.py) · [范围](docs/STAR-QUOTAS.md#scope)

<a name="port-states"></a>

### 一张剩余需求图，四种复杂度

一条记录两端分别用端口 $i$ 和 $\bar i$，各端口按不同存活邻点计数。经 $i$ 到达时，$\bar i$ 这一项可以先算上父点的一份。把[剩余配额画成端口间的带权箭头](docs/PORT-STATES.md#result)。向其他端口前进叫转向。只在有环强连通分量内部计算名额，从上往下取第一条适用行。

| 复杂度 | 静态成员、插一条记录后全局或指定晋升的判据 |
|---|---|
| P 完全 | [某个状态需要至少两个内部名额](docs/PORT-STATES.md#gates) |
| NL 完全 | [分量内部有转向](docs/PORT-STATES.md#upper) |
| L 完全 | [仍有环，环内只能返回](docs/PORT-STATES.md#upper) |
| AC⁰ | [无环，恰好可以改写成固定大小的团查询](docs/PORT-STATES.md#clique) |

同一条[三类型路径](docs/PORT-STATES.md#example)只提高一项配额，就能依次出现 AC⁰、NL 完全和 P 完全。单步允许给正确旧位，不要求同邻点。[在线界](docs/PORT-STATES.md#online)区分从空图起算和预处理后计时。[带类型的三角形、蝴蝶与超边](docs/PORT-STATES.md#transfer) · [English proof](THEOREMS.md#port-states) · [首创性核查](docs/PRIORITY.md#port-states)

[Lean 消息](Lean/Incidence/PortMessages.lean) · [深度](Lean/Incidence/PortDepth.lean) · [分量](Lean/Incidence/PortShape.lean) · [位置树](Lean/Incidence/PortWitness.lean) · [分类器](scripts/port_states.py) · [复验](scripts/check_port_states.py) · [范围](docs/PORT-STATES.md#scope)

<a name="mutual"></a>

### 一条边同时支撑两端，哪些环决定复杂度？

固定一张连通简单类型图。每个点对每种所需类型各要一个存活邻点。把没有要求的异类型对全部补成相容边。在同一张图上读 [Core 存活、带类型三角形的辐条存活](docs/MUTUAL.md#result)和全类型团参与。树上三者相等。有环时，所有存活位不变，一条插边仍能让 $h$ 类的全类型团[从零增长到 $n^{h-2}$ 量级](docs/MUTUAL.md#gap)。

| 类型图 | 并行存活判定 | 在线全局门槛 | 在线成员门槛 |
|---|---|---|---|
| 单点或单边 | [AC⁰](docs/MUTUAL.md#walk) | 0 | 0 |
| 至少两片叶的星 | [AC⁰](docs/MUTUAL.md#walk) | 0 | 1 |
| 其余树 | [AC⁰](docs/MUTUAL.md#walk) | 1 | 1 |
| 独立环数为一 | [NL 完全](docs/MUTUAL.md#gates) | 1 | 1 |
| 独立环数至少二 | [P 完全](docs/MUTUAL.md#gates) | 1 | 1 |

并行列覆盖静态存活和原图两种晋升，固定模板的全类型团参与始终在 AC⁰。门槛是**达到常数时间所需的最少同邻点数**。只数插后与标记端点同型且开邻域完全相同的其他点，承诺至少一个时给一个代表名。[在线证明](docs/MUTUAL.md#online)从预处理后第一步计时，全局计全程阴性历史，成员计所有历史。[中文证明](docs/MUTUAL.md#result) · [English proof](THEOREMS.md#mutual) · [首创性核查](docs/PRIORITY.md#mutual)

例如，模板由两个共顶点的三角形组成。只接受能沿需求边走到左三角形的存活点，就得到[严格介于团参与和存活之间的判据](docs/MUTUAL.md#result)，表中在线两列仍适用。

[Lean 消息与树](Lean/Incidence/MutualSupport.lean) · [复制](Lean/Incidence/MutualEdit.lean) · [冻结反例](Lean/Incidence/MutualGap.lean) · [矩阵](Lean/Incidence/MutualMatrix.lean) · [算法](scripts/mutual_support.py) · [测试](scripts/check_mutual_support.py) · [验证范围](docs/MUTUAL.md#scope)

<a name="quota-flow"></a>

### 不同任务分别需要多少个同邻点？

若类型 $a$ 要求至少 $k_{ab}>0$ 个存活的 $b$ 类出邻点，就画 $a\to b$。只有弧尾收到支撑。插一条弧后，数与标记端点同类型、入邻域和出邻域都相同的其他点。下表每行取对应类型发出的**最大配额**，包括指向集合外的箭头。

| 精确门槛 | 要检查的类型 | 任务 |
|---|---|---|
| $g$ | 在有向环上 | [给旧位的全局晋升在 AC⁰](docs/QUOTA-FLOW.md#upper)，[全程阴性时常数时间报告全局变化](docs/QUOTA-FLOW.md#online) |
| $d$ | 从有向环可达 | [给旧位的指定晋升在 AC⁰](docs/QUOTA-FLOW.md#circuit) |
| $m$ | 入度正 | [任意历史上常数时间更新与查询成员](docs/QUOTA-FLOW.md#forest) |

任意正整数 $g\le d\le m$ 都能用[六个类型](docs/QUOTA-FLOW.md#example)实现。低于门槛时，[分支判据区分 NL 完全和 P 完全](docs/QUOTA-FLOW.md#result)，[两种矩阵归约](docs/QUOTA-FLOW.md#lower)给出无条件在线下界。[英文证明](THEOREMS.md#quota-flow)

[单向 Core、带标记的三角形与蝴蝶](docs/QUOTA-FLOW.md#ports)在指定编码下共享这张分类表。无类型底图与极大解族保持冻结。[先行工作与限制](docs/PRIORITY.md#quota-flow)

[Lean 路径](Lean/Incidence/QuotaCuts.lean) · [单步](Lean/Incidence/QuotaUpdate.lean) · [森林](Lean/Incidence/QuotaForest.lean) · [门](Lean/Incidence/QuotaGate.lean) · [投影](Lean/Incidence/QuotaPorts.lean) · [算法](scripts/quota_flow.py) · [测试](scripts/check_quota_flow.py) · [形式化范围](docs/QUOTA-FLOW.md#scope)

<a name="peer-layers"></a>

### 一次更新可以常深求解，连续更新仍会很难吗？

**会。** 取 $p=1,q=5$，给出一个其他同邻点就能并行恢复所有新成员位。即使给出四个，在线成员查询和更新仍无法同时保证常数时间。同邻指插后带类型星相同。编辑只给已有点对加第二种类型，无类型底图冻结。

[为每组 $1\le p\le q$ 构造一张固定事件计数表](docs/PEER-LAYERS.md#family) · [定理全文](docs/PEER-LAYERS.md#result) · [英文证明](THEOREMS.md#peer-layers)

| 其他同邻点数 | 给旧位的全局及指定晋升 | 在线全局及成员 | 证明 |
|---|---|---|---|
| $t<p$ | P 完全，不在 AC⁰ | $\Omega(\log N/\log\log N)$ | [奇偶性投影](docs/PEER-LAYERS.md#parallel) |
| $p\le t<q$ | AC⁰ | $\Omega(\log N/\log\log N)$ | [分层恢复](docs/PEER-LAYERS.md#graph) · [三部矩阵](docs/PEER-LAYERS.md#matrix) |
| $q\le t$ | AC⁰ | $O(1)$ | [同邻复制](docs/TWIN-STREAM.md#copy) · [计费](docs/PEER-LAYERS.md#cost) |

静态成员和不给旧位的两问始终 P 完全。在线下界为摊还界，全局计全程阴性历史，成员计任意历史。此构造中总项冗余。[两个充分界何时必然相等](docs/PEER-LAYERS.md#bound) · [与动态查询文献对照](docs/PRIORITY.md#peer-layers)

[Lean 依赖](Lean/Incidence/PeerSupport.lean) · [分层](Lean/Incidence/PeerLayers.lean) · [配额](Lean/Incidence/PeerQuota.lean) · [矩阵](Lean/Incidence/PeerMatrix.lean) · [构图与算法](scripts/peer_layers.py) · [测试](scripts/check_peer_layers.py) · [形式化范围](docs/PEER-LAYERS.md#scope)

<a name="total-quota"></a>

### 两个三角形什么时候只算一次？

一个平衡三角形和一个非平衡三角形可能共用第三点。要求两类各 $k$ 份，总数至少 $2k$。按事件计总数时，常数时间只需 **$k$ 个其他同邻点**。按第三点计总数时，需要 **$2k$ 个**。同邻指给已有点对加第二种类型后，带类型记录星完全相同。无类型底图全程冻结。

设各项正配额最大值为 $M$、和为 $K$，总配额 $T>M$。每个事件在每个接收位置恰给一个角色。[模型与定理](docs/TOTAL-QUOTA.md#result) · [英文证明](THEOREMS.md#total-quota)

| 总数的键 | 同邻点精确门槛 | 证明 |
|---|---|---|
| 不同第三点 | $T$ | [替换上界](docs/TOTAL-QUOTA.md#upper) · [第三点开关](docs/TOTAL-QUOTA.md#point) |
| 完整事件 | $M+\max(0,T-K)$ | [事件开关](docs/TOTAL-QUOTA.md#event) · [冗余情形](docs/ROLE-PRODUCT.md#result) |

静态成员与不给旧位的晋升判定均 P 完全。给正确旧位时，达到门槛后两问都在 AC⁰，低于门槛时两问都 P 完全，唯一例外是总项冗余的单位异或全局问。[在线界](docs/TOTAL-QUOTA.md#online)对全局计全程阴性历史，对成员计任意历史。

[重叠角色与极小向量](docs/TOTAL-QUOTA.md#cap) · [三种结构的共同判据](docs/INCIDENCE.md#exterior) · [Lean 截断和外部冻结](Lean/Incidence/RecipeCap.lean) · [数值界](Lean/Incidence/TotalBand.lean) · [依赖](Lean/Incidence/TotalBridge.lean) · [构图](scripts/total_quota.py) · [复验](scripts/check_total_quota.py) · [书面归约与形式化边界](docs/TOTAL-QUOTA.md#scope)

**已有工作。** [SynCore](https://www.vldb.org/pvldb/vol18/p1412-gao.pdf#page=3)已结合局部和总体点度要求，[阈值查询](https://chercheurs.lille.inria.fr/staworko/papers/staworko-vldb22.pdf#page=6)已有计数截断。候选贡献限于底图冻结时两个精确门槛的证明。[核查证据与未查范围](docs/PRIORITY.md#total-quota)

<a name="cover-family"></a>

### 只有一条旧记录可能晋升，能否编码电路？

**可以，即使保证任意固定个数的同邻点。** 给已有点对加第二种类型。一个三角形可给每条接收记录同时满足多项需求，但在非空的可行类型集上总要漏掉至少一项。对任意正配额，静态成员、原图全局和指定晋升均 P 完全，原图归约中只有指定的旧探针可能变化。[精确模型](docs/COVER-FAMILY.md#result) · [单探针证明](docs/COVER-FAMILY.md#probe) · [English proof](THEOREMS.md#cover-family)

统一配额 $H$ 下，按第三点或完整事件计数，两个在线门槛都为 $H$ 个其他同邻点。全局只对全程阴性历史计时，成员对任意历史计时。下表给出附有正确旧位的单步结果。

| 插后条件 | 任一旧记录晋升 | 指定旧记录晋升 | 证明 |
|---|---|---|---|
| $t\ge H$ 个其他同邻点 | AC⁰ | AC⁰ | [同邻替换与在线界](docs/COVER-FAMILY.md#online) |
| $t<H$，单位匹配情形 | AC⁰ | P 完全 | [匹配判据](docs/COVER-FAMILY.md#matching) · [局部判定](docs/COVER-FAMILY.md#star) |
| $t<H$，其余 | P 完全 | P 完全 | [开关构造](docs/COVER-FAMILY.md#switch) · [穷尽证明](docs/COVER-FAMILY.md#exhaust) |

**例子。** 同一张三色类型图，要求出现任意两色时可以用常深电路做全局判定，要求三色齐全时可以编码电路求值。合并相同行之后，检查每个极大失败集是否都是匹配。[原创性核查](docs/PRIORITY.md#cover-family)

[Lean 投影](Lean/Incidence/CoverProbe.lean) · [补足](Lean/Incidence/CoverPad.lean) · [共同族](Lean/Incidence/CoverFamily.lean) · [匹配](Lean/Incidence/CoverMatching.lean) · [星判据](Lean/Incidence/CoverStar.lean) · [书面归约及边界](docs/COVER-FAMILY.md#scope) · [构造](scripts/cover_family.py) · [复验](scripts/check_cover_family.py)

<a name="role-product"></a>

### 哪些规则允许更简单的全局判定？

**原创定理候选。** 给已有点对加第二种类型。每个三角形对每条接收记录至多提供一个角色，各角色配额均为正。至少两个角色且可行类型集非空时，静态指定成员 P 完全。按第三点或完整事件计数时，两个在线接口的常数时间门槛都是 **最大配额 $H$ 个其他同邻点**。全局只对全程阴性历史计时，成员对任意历史计时。下表是提供正确旧位的单步判定。[模型与标签条件 $F$](docs/ROLE-PRODUCT.md#result) · [English proof](THEOREMS.md#role-product)

| 插后条件 | 任一旧记录晋升 | 指定旧记录晋升 | 证明 |
|---|---|---|---|
| 同邻足额（$F$） | AC⁰ | AC⁰ | [交换与状态图](docs/ROLE-PRODUCT.md#graph) · [RoleBridge](Lean/Incidence/RoleBridge.lean) |
| $F$ 失败，单位异或 | AC⁰ | P 完全 | [异或刻画](docs/ROLE-PRODUCT.md#xor) · [RoleParity](Lean/Incidence/RoleParity.lean) · [ParityStar](Lean/Incidence/ParityStar.lean) |
| $F$ 失败，其他规则 | P 完全 | P 完全 | [两种开关](docs/ROLE-PRODUCT.md#switch) · [电路归约](docs/ROLE-PRODUCT.md#circuit) |

**例子。** 每条符号记录各需一个平衡和一个非平衡三角形，就属于单位异或。不给旧位时，两问对[所有样本](docs/COVER-FAMILY.md#probe)都 P 完全。Lean 核验局部引理与异或判据，归约为书面证明。

[在线下界与计费](docs/ROLE-PRODUCT.md#online) · [四部图与定秩面](docs/ROLE-PRODUCT.md#lift) · [先行工作](docs/PRIORITY.md#role-product) · [构造](scripts/role_product.py) · [复验](scripts/check_role_product.py) · [审计范围](docs/ROLE-PRODUCT.md#scope)

<a name="event-index"></a>

### 事件重数怎样改变在线门槛？

**原创定理候选。** 每步在已有点对上加一条事件，插后该对重数至少为 $q\ge2$。每个完整事件三元组单独计数，三条记录均接收。固定支撑 $B$，表内给出最坏常数时间所需的**最少其他同邻点**。同邻点与标记点不相邻，插后带类型星相同。门槛为正时给一个代表名。全局只给从未有旧晋升的历史计时，成员对全部历史计时。[精确模型](docs/EVENT-INDEX.md#result) · [English proof](THEOREMS.md#event-index)

| 支撑 | 全局 | 成员 | 证明与形式化 |
|---|---:|---:|---|
| $B<q$ | 0 | 0 | [重数饱和](docs/EVENT-INDEX.md#lower) |
| $B=q$ | 0 | $B$ | [局部判据](docs/EVENT-PRODUCT.md#local) |
| $q<B<2q$ | $B-1$ | $B$ | [回溯加权 Core](docs/EVENT-INDEX.md#trace) · [EventRollback](Lean/Incidence/EventRollback.lean) |
| $B=2q$ | $B-1$ | $B$ | [只查一个历史位](docs/EVENT-INDEX.md#key) · [EventHistory](Lean/Incidence/EventHistory.lean) · [EventBand](Lean/Incidence/EventBand.lean) |
| $B>2q$ | $B$ | $B$ | [匹配下界](docs/EVENT-INDEX.md#lower) |

添加第二条事件时，**支撑三的全局门槛为 2，支撑四为 3**。在同样的同邻数下，计入预处理的[带旧位单步判定](docs/EVENT-PRODUCT.md#parallel)仍 P 完全。支撑四时两次单独无效的更新可以共同引起晋升。[具体例子](docs/EVENT-INDEX.md#algorithm)

[邻域核投影](docs/EVENT-INDEX.md#link) · [全局判据](docs/EVENT-INDEX.md#query) · [EventStream](Lean/Incidence/EventStream.lean) · [审计范围](docs/EVENT-INDEX.md#scope) · [文献对照](docs/PRIORITY.md#index) · [索引实现](scripts/event_index.py) · [复验](scripts/check_event_index.py)

<a name="event-product"></a>

### 换一个计数键，能否分开两种查询？

无类型图逐边不变，每步只给已有点对补第二种类型。将不同第三点改为**完整记录三元组**。全接收时，这就是 [Oettershagen 等的时序事件支撑](https://arxiv.org/pdf/2309.11843#page=4)在所有日期同窗、允许同时的特例。允许乱序更新。[模型与定理](docs/EVENT-PRODUCT.md#result) · [English proof](THEOREMS.md#event-product)

**原创证明候选。** 支撑二且给出旧位，全收表的任一旧晋升判定属于一致 AC⁰，指定旧记录晋升即使给一个同邻点仍 P 完全。[不给旧位和同邻承诺时两者均 P 完全](docs/EVENT-PRODUCT.md#parallel)。下表给出在线常数时间所需的最少其他同邻点。全局只给从未有旧晋升的历史计时，成员对全部历史计时。

| 接收规则和支撑 | 全局 | 成员 | 证明 |
|---|---:|---:|---|
| 可用类型非空，至少一个模式不全收 | $B$ | $B$ | [在相同构造上转换计数键](docs/EVENT-PRODUCT.md#transfer) |
| 全收，$B=1$ | 0 | 0 | [三角形存在性](docs/EVENT-PRODUCT.md#result) |
| 全收，$B=2$ | **0** | **2** | [局部判据](docs/EVENT-PRODUCT.md#local) · [EventStar](Lean/Incidence/EventStar.lean) |
| 全收，$B=3,4$ | $B-1$ | $B$ | [环开关](docs/EVENT-PRODUCT.md#terminal) · [索引](docs/EVENT-INDEX.md#algorithm) |
| 全收，$B\ge5$ | $B$ | $B$ | [私有中心](docs/EVENT-PRODUCT.md#grid) · [EventGate](Lean/Incidence/EventGate.lean) |

[无条件与 OMv 计费](docs/EVENT-PRODUCT.md#cost) · [首创性核查](docs/PRIORITY.md#events) · [形式化范围](docs/EVENT-PRODUCT.md#scope) · [实体构造](scripts/event_product.py) · [复验](scripts/check_event_product.py)

<a name="frozen-product"></a>

### 如果整段更新都不改变无类型图呢？

每次只给已有点对补第二种类型。每条活记录需要 $B$ 个不同第三点。标记端点在每次插入后至少有 $t$ 个其他同邻点，即互不相邻且换名后带类型邻接记录完全相同。$t>0$ 时附一个代表名字。两个参数和字母表均固定。[模型与定理](docs/FROZEN-PRODUCT.md#result) · [English proof](THEOREMS.md#frozen-product)

**原创证明候选。** 只要存在可存活类型，且至少一种模式没有给三条记录全部提供支撑，**两类在线查询的常数时间门槛都恰好是 $t=B$**。全局检测有无旧晋升，只给全程无晋升的历史计时。成员查询允许问任意记录，所有历史计时。在确定性字 RAM 中，达到门槛就有最坏常数时间算法。低于门槛时，全局更新、成员更新加查询分别有无条件摊还 $\Omega(\log N/\log\log N)$ 下界。[上界及平凡表](docs/FROZEN-PRODUCT.md#upper) · [计费与另列的 OMv 条件界](docs/FROZEN-PRODUCT.md#cost)

| 怎样把同一矩阵的命中位变成剥离判定？ | 项目证明 | Lean 引理 |
|---|---|---|
| $B=1$ · 比较每种类型可接收的配对清单 | [共用一个中心](docs/FROZEN-PRODUCT.md#unit) | [UnitSwitch](Lean/Incidence/UnitSwitch.lean) |
| $B\ge2$ · 严格依赖都没有返回路 | [分开行列中心](docs/FROZEN-PRODUCT.md#grid) | [SplitHub](Lean/Incidence/SplitHub.lean) |
| $B\ge2$ · 严格依赖存在返回路 | [复制一条可阻断的路径](docs/FROZEN-PRODUCT.md#switch) | [FrozenSwitch](Lean/Incidence/FrozenSwitch.lean) |

[与动态下界先行工作的区别](docs/PRIORITY.md#online) · [形式化范围](docs/FROZEN-PRODUCT.md#scope) · [生成器](scripts/frozen_product.py) · [复验](scripts/check_frozen_product.py)

<a name="pair-classes"></a>

### 普通图一条边都没变，带类型剥离还能计算什么？

只给已有点对补第二种类型。无类型图的 **Core 和 Truss 全部层号、整个极大团族都不变**。有没有旧的带类型记录晋升？每条记录需要两个不同第三点，给定旧成员表和一个同邻点，后者在插入后与编辑端点具有完全相同的带类型邻接记录。每个三角形的三条记录都要活，具体给谁支撑由类型表决定。[定理与定义](docs/PAIR-CLASSES.md#result) · [English proof](THEOREMS.md#pair-classes)

**一张图解释三种难度。** 在[面关联图](docs/INCIDENCE.md#model)上从接收者经过见证走向其他必需记录。删去不能存活的类型后，指向非接收者的依赖称为严格弧。返回路径也可以经过共同接收者。没有这种反馈时，可以先[判定最低层晋升](docs/PAIR-CLASSES.md#first)，再[把局部三角形投影成 Core](docs/PAIR-CLASSES.md#link)。

| 按顺序匹配首个成立条件 | 有无旧晋升 | 本项目证明与 Lean 引理 |
|---|---|---|
| 严格弧有返回路 | P 完全 | [反馈电路](docs/PAIR-CLASSES.md#feedback) · [PairRelay](Lean/Incidence/PairRelay.lean) |
| 两种类型能与同一类型共同接收，但各自允许的「共同接收者、底边」配对清单不可比 | NL 完全 | [有向路径](docs/PAIR-CLASSES.md#fork) · [FirstRise](Lean/Incidence/FirstRise.lean) · [PairLift](Lean/Incidence/PairLift.lean) |
| 其余能存活且至少有一个模式未全收的规则 | L 完全 | [只压缩游走内部](docs/PAIR-CLASSES.md#walk) · [PairClass](Lean/Incidence/PairClass.lean) · [PairWalk](Lean/Incidence/PairWalk.lean) |
| 所有模式全部接收，或没有能存活的类型 | 恒否 | [各行的冻结证明](docs/PAIR-CLASSES.md#frozen) · [PairShadow](Lean/Incidence/PairShadow.lean) |

用两种类型就能看出区别。只接受 000 得 L。全收 000、001、111 得 NL。再让 011 只给 0 支撑就得 P。最后一例的严格弧只有一个方向，001 却能让依赖返回。这是完全性分类，无须假设三个复杂度类彼此不同。

[跨阶静态、单步与在线界](docs/PAIR-CLASSES.md#matrix) · [形式化范围](docs/PAIR-CLASSES.md#scope) · [分类器](scripts/pair_classes.py) · [二色 64 张表与实体复验](scripts/check_pair_classes.py)

<a name="rooted"></a>

### 同一个三角形，谁能得到支撑？

每个 $p$ 点集至多一条带类型记录。一个完整的 $s$ 点见证要求所有子记录存活，按类型规则给其中一部分记录各贡献一次。每条记录只需一次支撑时，把接收者的类型连到其余位置的类型。**复杂度取决于一个见证在同一强连通分量内还要等待几个位置。** 同类型的两个位置也要数两次。[任意固定阶数的定理](docs/ROOTED.md#result) · [English proof](THEOREMS.md#rooted)

下面比较二色三角形。单步插入一条记录，给旧位，无同邻承诺。末列另限最大团大小为三，只新生一个极大团。

| 哪些位置接收支撑 | 静态成员与单步全局晋升 | 单团时的全局晋升 | 证明与 Lean 覆盖 |
|---|---|---|---|
| 每个三角形的全部位置 | AC⁰ | AC⁰ | [消去内部依赖](docs/ROOTED.md#reduce) · [RootPeel](Lean/Incidence/RootPeel.lean) |
| 仅混色三角形的两条多数色边 | NL 完全 | NL 完全 | [从设真到可达性](docs/ROOTED.md#pin) · [RootSlice](Lean/Incidence/RootSlice.lean) |
| 仅混色三角形的一条少数色边 | P 完全 | 恒否 | [接线](docs/ROOTED.md#host) · [电路](docs/ROOTED.md#hard) · [RootWire](Lean/Incidence/RootWire.lean) · [RootBudget](Lean/Incidence/RootBudget.lean) |

**再多一个新团会怎样？** 第三行放宽到两个新团、零失效，判定就已 P 完全。配额升到 $b$，若每个见证最多给一条记录支撑，至少要 $b+1$ 个新团才能使旧记录晋升。在允许自支撑的这类规则下，构造达到该界。这里最大团大小至多 $s$。[预算证明](docs/ROOTED.md#budget)

[在线门槛与例外](docs/ROOTED.md#time) · [形式化范围](docs/ROOTED.md#scope) · [类型判定程序](scripts/rooted.py) · [64 张二色规则表与实体复验](scripts/check_rooted.py)

<a name="time-keys"></a>

### 同一对点上的多条记录，何时能表达方向？

插入一条含 $x$ 的记录，给出支撑二的全部旧位，以及一个插后与 $x$ 记录星相同的同邻点。**是否有旧记录晋升？** 三条记录的类型必须满足固定非空的对称兼容规则。下表默认按不同第三点计数。

为每种类型 $a$ 列出能与它配成见证的所有类型对。同一见证内的类型相连。**每个分量内，这些清单按包含关系排成一条链时，问题为 L 完全。否则为 NL 完全，即使每对点最多两条记录。** [分类定理](docs/TIME-KEYS.md#result) · [English proof](THEOREMS.md#time-keys)

| 同一张关联图上改变什么条件 | 全局晋升 | 证明与 Lean 覆盖 |
|---|---|---|
| 按完整事件三元组计数，或每对至多一条记录 | L 完全 | [投影到 Core](docs/TIME-KEYS.md#link) · [EventLink](Lean/Incidence/EventLink.lean) |
| 清单成链，每对可有任意多条记录 | L 完全 | [保留一个代表](docs/TIME-KEYS.md#chain) · [KeyChain](Lean/Incidence/KeyChain.lean) |
| 同一分量内有不可比的清单 | NL 完全 | [编码有向路径](docs/TIME-KEYS.md#fork) · [PortWalk](Lean/Temporal/PortWalk.lean) |
| 时间半径 $d\ge1$，允许同刻，输入跨度上限为 $d$ 或 $d+1$ | 分别为 L 完全、NL 完全 | [三个时刻足够](docs/TIME-KEYS.md#clock) · [SlotClock](Lean/Temporal/SlotClock.lean) |
| 环和流各需一个，或平衡与非平衡各需一个 | 有一个同邻点在 AC⁰，无同邻承诺时 P 完全 | [双角色证明](docs/TIME-KEYS.md#roles) · [RoleTile](Lean/Temporal/RoleTile.lean) |

**为什么计数方式会影响答案？** 两条从源到汇的路径组成菱形。源点的两个出端口可以对应同一个物理邻点。按事件计数，局部图中留下一个环。按第三点去重，源点先被删除，整个环随之剥空。以上完全性结论不假定 L 与 NL 不同。

**与原有冻结分离的联系。** [在线下界](docs/TIME-KEYS.md#online)允许所有半径的 Core 层都冻结，每次只新生一个极大二点区间团、零失效，检测 Truss 晋升仍然困难。这里允许按任意时间戳插入，窗口频次要求为一，窗宽不超过 Truss 半径。

[静态、单步与在线分类表](docs/TIME-KEYS.md#matrix) · [证明范围](docs/TIME-KEYS.md#scope) · [实体构造](scripts/time_keys.py) · [1,024 张兼容表复验](scripts/check_time_keys.py)

<a name="tag-channels"></a>

### 同邻点到底要有多少种标签？

固定记录阶 $p\ge2$ 和见证阶差 $h\ge1$。每条记录用包含它的 $p+h$ 点团作为见证。对第 $i$ 项需求，按扩张点的**标签多重集**去重，要求 $b_i$ 个键。插入时标记端点 $x$，给定一组插后结构同邻点。固定样本内及与 $x$ 的标签相等关系，允许还有其他同邻点。

**在线充要条件**　[每一项分别检查](docs/TAG-CHANNELS.md#result)，样本里有与 $x$ 同标签的点，或者已有至少 $b_i$ 种标签。全部通过时任取一个代表就能[查旧表](docs/TAG-CHANNELS.md#copy)，即使没有一个代表在所有项上都同标签。任一项失败仍有[无条件摊还下界](docs/TAG-CHANNELS.md#stream)。原生 [D-Truss](docs/ROLE-CONE.md#result) 按第三点分别数环和流，正配额 $(c,f)$ 的精确在线门槛为 $\max(c,f)$ 个其他同邻点。两种结论都适用于负例历史上的全局晋升检测和任意历史上的成员查询。

**给目标旧位，插一条记录，给一个同邻代表。** 下表问任一旧对象或给定旧对象能否进入目标层。复杂度类的完全性使用对应的归约，并未假定 L、NL、P 两两不同。

| 模型 | 全局 | 指定 | 证明 |
|---|---|---|---|
| 普通三角形，支撑二 | L 完全 | P 完全 | [邻域核](docs/TAG-CHANNELS.md#low) · [远端查询](docs/TAG-CHANNELS.md#remote) |
| 三角形，要求两种标签，代表和标记点异标签 | NL 完全 | P 完全 | [有向可达性](docs/TAG-CHANNELS.md#low) · [状态递推](Lean/Incidence/TagWalk.lean) |
| 两项各要两种标签，代表至少一项异标签 | P 完全 | P 完全 | [双需求电路](docs/TAG-CHANNELS.md#gates) |
| 无标签，支撑二，$p\ge3$ 或 $h\ge2$ | P 完全 | P 完全 | [两个起点](docs/TAG-CHANNELS.md#higher) · [跨秩归约](docs/TAG-CHANNELS.md#anchor) |
| D-Truss，正配额且最大值为二 | P 完全 | P 完全 | [角色投影](docs/ROLE-CONE.md#projection) · [完整旧表](docs/ROLE-CONE.md#table) |

[原图、旧表与在线分类](docs/TAG-CHANNELS.md#result) · [English proof](THEOREMS.md#tag-channels) · [Directed proof](THEOREMS.md#role-cone) · [D-Truss 在线下界](docs/ROLE-CONE.md#online) · [实现](scripts/tag_channels.py) · [标签复验](scripts/check_tag_channels.py) · [环流复验](scripts/check_role_cone.py)

<a name="rank-transfer"></a>

### 冻结哪一阶，才能快速判断是否只新生一个极大解？

在简单均匀超图中插入一个缺失的 $p$ 元组，标记一个端点。同邻指去掉中心后记录星完全相同。承诺有同邻点时给出其中一个代表。下表是[在线模型](docs/FROZEN-RANK.md#result)下达到**最坏常数时间所需的最少其他同邻点数**。固定 $p\ge2$、$q\ge1$ 和 $h\ge1$。$D$ 为新生极大团数。完整 $(p,p+h)$ 层号指用存活的 $p+h$ 点团支撑记录时，所有阈值的剥离成员位。

| 旧标签的冻结条件 | $D>1$ | $D>q$，固定 $q\ge2$ | 证明 |
|---|---:|---:|---|
| 无要求，直至同时冻结所有其他阶和交集三元组层号 | 2 | 2 | [升秩](docs/FROZEN-RANK.md#lift) · [保护](docs/FROZEN-RANK.md#guards) |
| 固定任意一个阶差，冻结完整 $(p,p+h)$ 层号 | **1** | 2 | [索引](docs/FROZEN-RANK.md#index) · [下界](docs/FROZEN-RANK.md#lower) |

**换一种读法，代价怎样变化？** 新生判定少一个同邻点，即使零失效仍需摊还 $\Omega(\log\log N)$。沿支撑关系读[剥离层 $B\ge2$](docs/FROZEN-RANK.md#peel)，在线成员查询和只在负例历史计时的全局晋升检测都需要 **$B$ 个同邻点**。当 $B\ge3$，给旧表的一步晋升判定也在同一门槛从 P 完全进入一致 AC⁰。[单步显式新生判定](docs/KNOWN-GAP.md#static)本身就在一致 AC⁰。

[English proof](THEOREMS.md#rank-transfer) · [中文证明](docs/FROZEN-RANK.md#result) · [普通图情形](docs/PATH-PEEL.md#result) · [两种计数](docs/FROZEN-RANK.md#dense) · [为何不会漏报](docs/FROZEN-RANK.md#grow) · [实现](scripts/frozen_rank.py) · [复验](scripts/check_frozen_rank.py) · [前驱论文](https://arxiv.org/pdf/cs/0603043#page=4) · [可达性论文](https://arxiv.org/pdf/1010.3783#page=4)


<a name="channels"></a>

### 七类 Core，什么时候只需查一个同邻点？

**项目定理。** 插入一条记录，标记其中一个点。表中是获得最坏常数时间所需的最少其他同邻点数。$B$ 是最大配额，所有配额均为固定正整数。插后同邻点有相同的记录和属性，彼此不共现，承诺存在时给一个代表。全局列报告有无旧对象晋升，只对全程无晋升的历史计时。成员列可随时查任意对象。

| Core 输入 | 全局晋升 | 成员 | 主要证明 |
|---|---:|---:|---|
| 无向，$B\ge3$ | $B-1$ | $B$ | [端点支撑](docs/CORE-CHANNELS.md#scalar) |
| 有向，入度与出度 | $B$ | $B$ | [有向依赖](docs/CORE-CHANNELS.md#typed) |
| 二部，$2\le a\le B$，$B\ge3$ | $B-1$ | $B$ | [不等配额](docs/CORE-CHANNELS.md#ports) |
| 多部，至少三部，各异部有配额 | $B$ | $B$ | [逐部传递](docs/CORE-CHANNELS.md#typed) |
| 时序，事件 Core，$B\ge2$，半径至少一 | $B-1$ | $B$ | [本地存活集](docs/CORE-CHANNELS.md#time) · [第二层](docs/CORE-CHANNELS.md#two) |
| 符号，正负度均为下限 | $B$ | $B$ | [符号](docs/CORE-CHANNELS.md#typed) · [交替路径](docs/CORE-CHANNELS.md#static) |
| 固定秩至少三的诱导度超核，$B\ge2$ | $B-1$ | $B$ | [超边开关](docs/CORE-CHANNELS.md#ports) |

**为什么相差一个？** 单一度数需求下，标记点与 $B-1$ 个同邻点已能共同支撑全部端点。再有一种需求时，可以让一项只接收前驱信号，另一项向后传递，直到最后一份支撑到来才闭环。时序情形可在每个端点单独剥离，用两个计数比较式检测晋升。

**三类复杂度。** 少一个同邻点，确定性精确模型就有[无条件摊还下界](docs/CORE-CHANNELS.md#online)。[单步矩阵](docs/CORE-CHANNELS.md#one)区分原图与给旧表的输入。有向、符号及多部 Core 达到门槛后，给表为 AC⁰，仅给原图仍可 NL 完全或 P 完全。[完整旧配额表](docs/CORE-CHANNELS.md#profiles) · [时间窗 NC¹ 电路](docs/CORE-CHANNELS.md#parallel)

[中文证明](docs/CORE-CHANNELS.md#result) · [English proof](THEOREMS.md#channels) · [Lean 与证据范围](docs/CORE-CHANNELS.md#scope) · [实体图](scripts/demand_cycle.py) · [时间窗索引](scripts/star_window.py) · [多需求复验](scripts/check_demand_cycle.py) · [单需求复验](scripts/check_scalar_ports.py) · [时序复验](scripts/check_star_window.py)

<a name="oracle"></a>

### 一个可达性问题，三种读数

**项目路径关联定理。** 在分层蝴蝶网络中，每对源汇恰有一条路径。把弧作为行、路径作为列。先用单记录插入写入缺弧集合，再一列一列问路径是否断开。下表从同一张矩阵出发，在不同的[面关联图](docs/INCIDENCE.md#model)中读出同一位答案。只要求负例快速时，选择一个剩余负例都便宜的状态，超时也能判定命中。

| 读数 | 一条路径断开时发生什么 | 证明与分界 |
|---|---|---|
| Core | 回弧第一次闭合成环，源门存活 | [七类图的实现](docs/PATH-MATRIX.md#core) · [环门](docs/TWIN-STREAM.md#gates) |
| Truss | 一个行列格获得完整支撑，或一组逻辑边存活 | [全局与指定对象](docs/PATH-MATRIX.md#peel) · [五种模型的精确门槛](#stream) |
| Clique | 新生极大解数严格超过固定预算 | [七类图的归约](docs/PATH-MATRIX.md#birth) · [同邻点数](#links) · [冻结加强](docs/PATH-MATRIX.md#freeze) |

**无条件摊还下界为 $\Omega(\log N/\log\log N)$。** 适用于[极大解新生](#links)和[剥离](#stream)两张表中同邻点不足的情形。确定性精确字 RAM，$N$ 界住点数与记录数，多项式预处理与空间，成员列合计更新和查询。[七类核的基础归约](docs/PATH-MATRIX.md#core)与[同邻点的精确门槛](#channels)给出各模型条件。对任意高阶对象同时冻结的更强承诺，下一节给出另一条下界。

[中文定理](docs/PATH-MATRIX.md#result) · [English proof](THEOREMS.md#oracle) · [负例快照证明](docs/PATH-MATRIX.md#proof) · [可达性下界原文](https://arxiv.org/pdf/1010.3783#page=4) · [Lean 接口](Lean/Incidence/ProbeSnapshot.lean) · [复验](scripts/check_path_matrix.py) · [证明范围](docs/PATH-MATRIX.md#scope)


<a name="path"></a>

### 同一张面关联图上，冻结哪些对象能加速查询？

**本项目的路径定理。** 把等高满二叉树的每个节点替换成一组非空独立点，祖先与后代之间全连。设一条根叶路径上最多有 $a$ 个内部节点含多个点。对 $d$ 团做剥离时，$d>a$ 的各阶全部保持基准层号，$d\le a$ 的各阶都能让旧对象晋升。[路径判据](docs/PATH-PEEL.md#tree)和[中心投影](docs/PATH-PEEL.md#cone)把这一分界搬到同一张图上的 Core、Truss 与高阶剥离。[独立组保护](docs/PATH-PEEL.md#guard)再固定指定的低阶读数。

**应用到极大团。** 简单图逐步插边，问本步新生的极大团数是否超过固定预算 $q$。下表给出最坏 $O(1)$ 更新时间所需的最少其他同邻点数。插后标记端点与这些点的开邻域相同，有同邻承诺时给一个代表。每阶独立剥离，可同时冻结该阶所有扩张大小、所有单调联合规则下的旧成员位。

| 冻结哪些旧读数 | $q=1$ | 固定 $q\ge2$ | 证明 |
|---|---:|---:|---|
| 不冻结，或任选边以外的阶，包括同时冻结顶点和所有 $r\ge3$ 阶 | 2 | 2 | [路径编码](docs/PATH-PEEL.md#signal) · [两个同邻点算法](docs/LINK-INDEX.md#peel) |
| 一个固定 $s\ge3$ 的完整 $(2,s)$ 层号，可再冻结任意阶 | **1** | 2 | [边索引](docs/FROZEN-ORDER.md#index) · [无同邻点](docs/PATH-PEEL.md#zero) · [全阶冻结](docs/PATH-PEEL.md#all) |

**无条件下界。** 确定性精确字 RAM，允许多项式预处理与空间，$N$ 界住点边总量。比表中少一个，哪怕没有极大团失效，每步都计时的摊还代价仍为 $\Omega(\log\log N)$。[快照归约](docs/PATH-PEEL.md#snapshot)使用[有色前驱下界](https://arxiv.org/pdf/cs/0603043#page=4)。匹配上界限于文中的两阶段树构造。显式单步问题仍在 [AC⁰](docs/KNOWN-GAP.md#static)。下一节给出固定有限个见证阶下更强的条件下界。

[中文定理与证明](docs/PATH-PEEL.md#result) · [English proof](THEOREMS.md#path) · [树族索引](scripts/path_index.py) · [复验](scripts/check_path_index.py) · [跨图型范围、Lean 与开放问题](docs/PATH-PEEL.md#scope)


<a name="order"></a>
<a name="flag"></a>

### 冻结哪些层号，才能加速极大团判定？

**项目统一定理。** 在[面关联图](docs/INCIDENCE.md#model)上固定对象阶 $r$。第 $i$ 项支撑数经过该对象、且全部 $r$ 面仍在的 $(r+i)$ 团。取任意固定 $b\ge1$，可在前 $b$ 项上联合设门槛。$r=1,i=1$ 是 Core，$r=2,i=1$ 是 Truss。把三角形换成四团、五团或任意固定大小的团，下面的分界仍然成立。

普通图每步插一条边，回答本步新生极大团数 $D>q$ 吗？表内给出多项式预处理后达到最坏 $O(1)$ 更新时间所需的最少其他同邻点。标记端点在插后满足承诺，给出其中一个代表。冻结比较每步所有旧对象。

| 冻结承诺 | $q=1$ | 固定 $q\ge2$ | 证明 |
|---|---:|---:|---|
| 仅顶点，从 Core 到所有联合门槛 | 2 | 2 | [仅 Core](docs/FROZEN-FLAG.md#lower) · [所有顶点门槛](docs/FROZEN-ORDER.md#reserve) · [两副本算法](docs/LINK-INDEX.md#peel) |
| 边上任意一个固定阶的完整层号 | **1** | 2 | [两种禁形](docs/FROZEN-FLAG.md#dense) · [三角形索引](docs/FROZEN-FLAG.md#index) · [任意阶计数](docs/FROZEN-ORDER.md#cut) · [索引](docs/FROZEN-ORDER.md#index) |
| 顶点和边各自的所有联合门槛 | **1** | 2 | [无副本下界](docs/FROZEN-ORDER.md#zero) · [一个副本的下界](docs/FROZEN-ORDER.md#hub) |

**为什么有分界？** 对会使极大团分裂的两种局部结构，逐项计算每条边的支撑。若各项一起升高，就违反了冻结承诺。这把 Truss 情形的唯一性判断压缩到[一位和至多两个计数](docs/FROZEN-FLAG.md#index)，即使[新生和失效都任意大](docs/FROZEN-FLAG.md#many)。反过来，预算至少二时能用同一个剥离顺序[冻结全部联合判定](docs/FROZEN-ORDER.md#hub)，同时让新生数编码布尔积。

上界无条件。少一个同邻点时，即使零失效，[OMv 猜想][omv]也排除摊还 $O(N^{1/2-\epsilon})$ 更新，$N$ 界住点数加记录数，$\epsilon>0$ 固定。单次快照有[并行 AC⁰ 判定](docs/KNOWN-GAP.md#static)。[平衡团、部数可变的多部团与指定投影](docs/FROZEN-ORDER.md#models)有相应转移。

**严格分离。** 任意给定的高阶支撑都能[始终保持正层号且全部冻结，同时让同一条旧边在每一个较低阶晋升](docs/FROZEN-ORDER.md#separate)。最后一步还可产生任意多的新生团。

**见证阶增长时**，冻结 $(2,b+2)$ 层号，一个同邻点下预算一只需 $O(1+\min\{b,\sqrt N\})$ 时间。[变阶下界](docs/FROZEN-ORDER.md#growth)在多项式增长区间匹配指数，允许目标层为空。

[中文证明](docs/FROZEN-ORDER.md#result) · [English proof](THEOREMS.md#order) · [三角形起点](docs/FROZEN-FLAG.md#result) · [English base case](THEOREMS.md#flag) · [索引](scripts/frozen_flag.py) · [复验](scripts/check_frozen_order.py) · [基础复验](scripts/check_frozen_flag.py) · [Lean 覆盖范围](docs/FROZEN-ORDER.md#audit) · [基础引理](docs/FROZEN-FLAG.md#audit)


<a name="links"></a>

### 判断新生数是否超限，何时只需常数时间？

**项目极大面定理。** 插入一条记录后，极大解新生数是否超过固定的 $q\ge1$？沿[同一张面关联图的扩张弧](docs/LINK-INDEX.md#link)，给出显式快照时有[固定预算 AC⁰ 判定](docs/KNOWN-GAP.md#static)，连续插入且无冻结承诺时得到下列分界。允许一次多项式预处理，每一步都计时。有同邻承诺时附一个代表。

| 极大解 | 常数时间所需的其他同邻点数 | 证明 |
|---|---:|---|
| 三部图中的团 | 1 | [大小有界时常数延迟](docs/LINK-INDEX.md#height) · [匹配的指数界](docs/LINK-INDEX.md#rates) |
| 普通团、部数可变的横截团 | 2 | [在极大团表上剥离](docs/LINK-INDEX.md#peel) · [矩阵构造](docs/LINK-INDEX.md#matrix) |
| 双向团、传递锦标赛、平衡团、固定窗口团 | 2 | [各自的插入条件](docs/LINK-INDEX.md#models) |
| 固定秩超团 | 2 | [闭邻域编码](docs/LINK-INDEX.md#rows) · [升秩归约](docs/LINK-INDEX.md#models) |
| 闭合二部团 | $\infty$ | [同岸的副本可以共存](docs/LINK-INDEX.md#rectangle) |

[常数时间门槛无条件成立](docs/PATH-MATRIX.md#birth)。[OMv 猜想][omv]另给出更强的指数下界。普通图中，一个同邻点时，对任意固定 $q\ge2$，即使[全部 Core 和 Truss 层号都冻结](docs/LINK-INDEX.md#freeze)，仍有在线条件下界。两个同邻点时，允许预算增长到多项式大小，比较只需 $O(q^2)$ 时间。

[中文证明](docs/LINK-INDEX.md#result) · [English proof](THEOREMS.md#links) · [索引](scripts/link_index.py) · [复验](scripts/check_link_index.py) · [形式化范围](docs/LINK-INDEX.md#audit)

<a name="stream"></a>

### 连续维护要多少个同邻点？

**项目在线定理。** 每次插入后，标记点都有至少 $t$ 个其他同邻点，允许每步换标记点。下表给出以下条件下常数时间算法所需的最小 $t$。在与[单步定理](#pins)共同覆盖的范围内，两列数字分别等于给旧表时的两个 AC⁰ 门槛。下界使用[同一个矩阵构造](docs/TWIN-STREAM.md#matrix)，上界利用[点名映射的合成](docs/TWIN-STREAM.md#copy)。

| 模型 | 任一旧对象晋升 | 成员查询 |
|---|---:|---:|
| [无向 Core，$B\ge3$](docs/TWIN-STREAM.md#gates) | $B-1$ | $B$ |
| [三角形 Truss，$B\ge2$](docs/TWIN-STREAM.md#matrix) | $B$ | $B$ |
| [D-Truss，$(B,B)$，$B\ge2$](docs/TWIN-STREAM.md#transfer) | $B$ | $B$ |
| [Bitruss，$B\ge2$](docs/TWIN-STREAM.md#wing) | $B-1$ | $B$ |
| [交集型 Hypertruss，秩至少三，$B\ge2$](docs/TWIN-STREAM.md#star) | $B$ | $B+1$ |

**计时条件。** 固定参数，一次多项式预处理，每步附一个同邻点。全局列只在第 $B$ 层始终没有旧对象晋升的历史计时。成员列在所有历史都能随时查任一对象。[两个门槛均无条件成立](docs/PATH-MATRIX.md#peel)。低于对应门槛时，[OMv 猜想排除](docs/TWIN-STREAM.md#cost)任意固定 $\epsilon>0$ 的摊还 $O(N^{1/2-\epsilon})$ 更新。成员下界甚至只查一个固定对象，仅在它始终未活的历史计时。$N$ 界住点与记录总数。

**支撑二、一个同邻点。** 给正确旧位，Truss 单步全局判定已是 [L 完全](docs/TWIN-STREAM.md#low)，在线条件下界仍然成立。三部图、平衡三角形支撑和允许同刻事件的时序图也有[相同的三角形在线门槛](docs/TWIN-STREAM.md#transfer)。

**Clique 的对照。** 任意固定 $t$ 都能让[完整层号只取两个值](docs/TWIN-STREAM.md#birth)，同时把布尔积编码在新生极大团数中。单步比较属于 TC⁰，在线只输出一个比较位也有条件下界。

[中文证明](docs/TWIN-STREAM.md#result) · [English proof](THEOREMS.md#stream) · [维护索引](scripts/twin_stream.py) · [复验](scripts/check_twin_stream.py) · [形式化范围](docs/TWIN-STREAM.md#audit)

<a name="clones"></a>
<a name="pins"></a>

### 给出完整旧分解后，哪些晋升仍然难判定？

**项目分界。** 固定支撑 $B\ge3$，Bitruss 还允许 $B=2$。一次插入后，编辑点 $x$ 至少有 $t$ 个其他同邻点。全局问有无旧对象进入第 $B$ 层，指定问某个旧对象是否进入。D-Truss 插一条弧，要求环流各 $B$ 个不同第三点。

**读表方法。** 每个数字 $s$ 表示当 $t\ge s$ 时有一致 AC⁰ 算法，当 $t<s$ 时判定为 P 完全。$\infty$ 表示任意固定 $t$ 仍为 P 完全。最后一列是保证所有避开 $x$ 的旧位冻结所需的同邻点数。

| 模型 | 原图全局 | 原图指定 | 给旧表全局 | 给旧表指定 | 冻结 |
|---|---:|---:|---:|---:|---:|
| [无向 Core](docs/CLONES.md#core) | $B$ | $B$ | $B-1$ | $B$ | $B$ |
| [三角形 Truss](docs/CLONES.md#cone) | $\infty$ | $\infty$ | $B$ | $B$ | $B$ |
| [D-Truss](docs/CLONES.md#flow) · [完整旧表](docs/PINS.md#directed) | $\infty$ | $\infty$ | $B$ | $B$ | $B$ |
| [Bitruss](docs/PINS.md#wing) · [四个极大二部团新生](docs/PINS.md#ports) | $B$ | $B$ | $B-1$ | $B$ | $B+1$ |
| [交集型 Hypertruss](docs/PINS.md#intersection) · [开关](docs/PINS.md#switch) | $\infty$ | $\infty$ | $B$ | $B+1$ | $B+1$ |

**给一层或给全部层，表中的分界相同。** [算法](docs/PINS.md#pin)只读目标层，困难侧给出[完整旧层号](docs/PINS.md#tables)，有向版本甚至给出所有旧阈值对。以 $B=3$ 的 Bitruss 为例，两个同邻点加旧表就能判断全局，三个使指定查询无需旧表，四个才保证避开位冻结。

[中文证明](docs/PINS.md#result) · [English proof](THEOREMS.md#pins) · [复验](scripts/check_pins.py) · [形式化范围](docs/PINS.md#audit)

**只给原图时**，[Core 在 $B-1$](docs/CLONES.md#raw)、[Truss 甚至在 $B$](docs/CLONES.md#cone) 都仍是 P 完全。同一个[替换判据](docs/CLONES.md#cover)还给出[七图型的静态压缩](docs/CLONES.md#models)与[混合增删后的整表恢复](docs/CLONES.md#read)。

**七种输入都得到精确冻结界。** 取 $B\ge2$，要保证避开 $x$ 的对象全部冻结，最坏情况下 Core、三角形与单纯形支撑需要 $B$ 个同邻点，蝴蝶与交集三角形需要 $B+1$ 个。[匹配反例](docs/CLONES.md#sharp)

**Clique 如何接入？** 可以让旧 Core 和 Truss 的**全部层号**冻结，零失效，同时使新生极大团与任意输入图的极大团一一对应。[构造与 #P 完全性](docs/CLONES.md#facets)

[中文证明](docs/CLONES.md#result) · [English proof](THEOREMS.md#clones) · [实体图复验](scripts/check_clones.py) · [Lean 范围与开放问题](docs/CLONES.md#audit)

<a name="births"></a>

### 多少个极大团新生，才能改变一个旧对象的存活状态？

**首次晋升模型。** 插入一条 $p$ 元记录，最大面大小至多 $s$。一个 $r$ 面要有至少 $k$ 个存活的 $s$ 面提供支撑。令 $\beta$ 为首次可能让旧对象进入第 $k$ 层所需的最少新生极大面数，短面也计。随 $d$ 变化时记为 $\beta_d$。固定 $2\le p\le r<s,\ k\ge2$，设 $d=r-p,\ q=s-r,\ h=\lceil\log_2 k\rceil$。

<a name="lift"></a>

**项目统一定理 · 一个静态测试决定一次真实晋升的最小代价。** 从含编辑记录的面中去掉该记录，所有余集组成链接。令 $m=s-p$。把候选链接中的每个 $m$ 元面写成一行。能否选出非空一批行，使每个出现过的 $d$ 元集至少出现 $k$ 次？在通过测试的链接中，最少的极大面数恰为 $\beta$，短面也计。任一通过测试的 $n$ 点链接都能构造出至多 $n+pk$ 点的新宿主，一次插入让旧对象晋升，**零失效，且不增加新生预算**。

普通团、传递锦标赛、均匀超团共用这个证明，差别在于哪些链接合法。固定 $d,m,k$，有 **三均匀超团门槛 ≤ 传递锦标赛门槛 ≤ 普通团门槛**。[下表](#levels)给出两侧都严格、只右侧严格和全部取等的实例。该定理比较可能达到的预算。给定宿主上的判定复杂度另见[归约与适用范围](docs/FACE-LIFT.md#scope)。

[中文证明](docs/FACE-LIFT.md#result) · [English proof](THEOREMS.md#lift) · [Lean 跨模型比较](Lean/Incidence/FaceBudget.lean) · [两份快照复验](scripts/check_face_lift.py)

<a name="tags"></a>

### 一张旧表能省去多少计算？

**项目定理 · 一个可替代端点就能恢复整张新表。** 每项需求分别按不同键计数。若插入后可把编辑端点 $x$ 换成另一个点，保持见证及所需的键关系，那么避开 $x$ 的对象全部冻结，含 $x$ 的对象只需查替换后的旧位。所有端点都可替代时，旧位全冻结。只差一个端点时，仍能达到[原来的最小新生数](docs/TAGGED.md#budget)。

| 同一个按键计数的 Truss 实例 | 复杂度 |
|---|---|
| [给原图和替代点](docs/TAGGED.md#hard) | 支撑至少 3 时，静态指定成员和一步晋升仍为 P 完全。归约从二部 Core 出发。 |
| [再给正确旧表](docs/TAGGED.md#read) | 一致 AC⁰ 恢复全部新位，包括新对象。 |
| [连续插入，每次给出合格替代点](docs/TAGGED.md#online) | 三个旧计数求晋升数。固定阶时可用 $O(1+\Delta\log n)$ 时间维护，$\Delta$ 计新增存活对象，含新对象。 |

[中文证明](docs/TAGGED.md#result) · [不同需求的替代点](docs/TAGGED.md#partner) · [English proof](THEOREMS.md#tags) · [可运行索引](scripts/tag_index.py) · [复验](scripts/check_tagged.py) · [适用范围](docs/TAGGED.md#audit)

<a name="profile"></a>

**项目定理 · 预设分部能把晋升门槛提高指数倍。** 同样插一条边，保持对象阶、见证阶、支撑数一致。取 $q\ge3,\ d\ge q-2,\ k=5\cdot2^{q-2}$。有指定 $s$ 部划分的图与普通图相比，最少新生极大团数之比至少为 **$(6/5)^{q-2}$**。例如 $r=5,s=10,k=40$ 时，普通图新生 625 个极大团就能让旧对象晋升，分部图至少需要 1,080 个。在零失效、至多新生 625 个的预算内，前者的一步晋升判定已是 P 完全，后者恒为否。[五圈乘积证明](docs/FACE-PROFILE.md#separation) · [Lean](Lean/Incidence/FacePentagons.lean)

**项目定理 · 阶差三时普通图的两个精确门槛。** 固定阶差 $q=3$，每次插一条边。两类图允许的最大团阶相同。表中是旧对象首次晋升所需的新生极大团数，普通图一列对每个 $d\ge1$ 成立，多部图一列对充分大的 $d$ 成立。

| 支撑 | 普通图 | 恰有 $s$ 部的图 |
|---|---:|---:|
| [9](docs/FACE-PROFILE.md#cycles) | $25\cdot3^{d-1}$ | $27\cdot3^{d-1}$ |
| [10](docs/FACE-KERNEL.md#formula) | $25\cdot3^{d-1}$ | $36\cdot3^{d-1}$ |

**为什么是 25？** 在插边两端的公共邻域中，取两个五圈并连满圈间边。每圈选一条边，共有 $5\times5$ 个极大团。在 $d=1$ 时，每个外点有 10 个扩展。低于 25 时旧对象不可能晋升，恰好 25 时指定晋升判定已是 [P 完全](docs/FACE-PROFILE.md#audit)。

**同一个证明能跨越多少阶差？** 设 $c=\lceil k^{1/q}\rceil$，令 $a$ 为满足 $(c-1)^a c^{q-a}\ge k$ 的最大整数，$0\le a<q$。普通图门槛除以 $c^{d+q}$ 后的最终常数，只需在至多 $\max(0,3a-1)$ 个位置上求解。阶差每加一，支撑乘 $c$，这个常数单调不减，阶差达到该位置上限后恒定。证明还适用于[平衡团、同步团和宽度二的超团](docs/FACE-PROFILE.md#audit)。[中文证明](docs/FACE-PROFILE.md#result) · [English proof](THEOREMS.md#profile) · [实体插入](scripts/check_face_profile.py)

<a name="levels"></a>

**项目定理 · 一次补弧同时达到三个精确门槛。** 固定 $s=p+3$，每个新见证在插入记录之外还有三个点。随着对象阶下降，同一批三元组要支撑的外部子集从点对变成单点，最后只剩空集。下表给出最少新生极大面数。

| 需要支撑的外部子集 | $(d,q,k)$ | 三均匀超团 | 传递锦标赛 | 普通团 |
|---|---|---:|---:|---:|
| [每个出现的点对](docs/FACE-LEVELS.md#middle) | $(2,1,3)$ | 18 | **21** | 27 |
| [每个出现的单点](docs/FACE-LEVELS.md#uniform) | $(1,2,9)$ | 21 | **21** | 27 |
| [空集](docs/FACE-LEVELS.md#host) | $(0,3,21)$ | 21 | **21** | 21 |

在 13 个点上补一条弧，能同时达到定向列的三个门槛，且零失效。点对支撑三时，最优外部锦标赛在用过的点上同构唯一。三均匀超图达到 18 的结构是四点取二、三点取一。[English proof](THEOREMS.md#levels) · [中文证明](docs/FACE-LEVELS.md#result) · [Lean](Lean/Incidence/FaceThreeLevels.lean) · [共用实例](Lean/Incidence/FaceJoint.lean) · [九格实体插入](scripts/check_face_series.py)

**怎样从新生数读出复杂度？** 表中数字按输出变化计。低于门槛，旧对象一定无法晋升。达到门槛且零失效时，下面的归约对九格分别成立。三个有向门槛共用一个取等实例，困难性证明则逐格进行。

| 任务 | 固定该格参数后能证明什么？ |
|---|---|
| [静态成员判定](docs/FACE-BRANCH.md#cost) | 给定对象是否在最大存活集中，是 P 完全问题。 |
| [动态晋升判定](docs/FACE-LEVELS.md#host) | 即使提供旧表和全部新生面，判断指定旧对象是否在一步后晋升仍是 P 完全问题。[在线报告](docs/ONLINE.md#time)另有 OMv 条件下界。 |
| [并行分解](docs/FACE-BRANCH.md#cost) | 若能用一致 NC 算法求出全部层号，则 P = NC。 |

**推广到更多外点。** 令 $S(q)=21^{\lfloor q/3\rfloor}3^{q\bmod 3}$。每个阶差下，只要 $2^q<k\le S(q)$，普通团与传递锦标赛的门槛之比就随 $d$ 指数增长。在 $q=1,k=3$ 时，定向增长率的范围收紧到 **$\sqrt[6]{21600}/2$ 至 $\sqrt[3]{21}$**，精确值仍待求。[增长率推导与适用条件](docs/FACE-LEVELS.md#rate)

<a name="swaps"></a>

**项目替换定理 · 三种图型的门槛指数分离。** 取 $q=1$，令 $m=d+1$ 表示满长见证在编辑记录之外的点数。把只差一个点的活见证相连，计数这些替换，就能求出均匀超团在**任意支撑**下的增长率。传递锦标赛的次序限制了哪些替换可以同时发生。两者都允许三点冲突，但只要 $k>2$，增长率就严格不同。

| 支撑 $k=4$ 时的模型 | $m=2t$ 时最少新生数 | $m=4$ 时 | 结构原因 |
|---|---:|---:|---|
| 三均匀超团 | $10^t$ | **100** | [每组五点取两点](docs/FACE-SWAPS.md#rigid) |
| 传递锦标赛 | $12^t$ | **144** | [双来源迫使插入位置相邻](docs/FACE-SWAPS.md#directed) |
| 普通团 | $16^t$ | **256** | [每组四点取一点](docs/FACE-SWAPS.md#build) |

比较时固定 $d,q,k$，三种记录的大小分别为 3、2、2。低于各自门槛，旧对象不可能晋升。恰好达到门槛，即使零失效，指定旧对象的晋升判定也已 **P 完全**。表中数字衡量极大面输出的变化量。[静态、动态与并行推论](docs/FACE-SWAPS.md#cost) · [三次实体插入复验](scripts/check_face_swaps.py)

**一般公式。** 从包含编辑记录的面中去掉该记录，得到链接。若每个不可行集都含一个至多 $w$ 点的不可行子集，称宽度至多 $w$。令 $b=w-1$。对无分部限制、宽度至多 $w$ 的均匀超团，$2\le w\le p$ 时，增长率 $\lim_{m\to\infty}\beta_{m-1}^{1/m}$ 为 $\binom{k+b-1}{b}^{1/b}$。当 $b\mid m$ 时，其 $m$ 次方就是精确值。对传递锦标赛，偶数 $k$ 时增长率为 $k\sqrt3/2$。Lean 核验了两个下界和局部均匀构造。等号分类、极限和复杂度归约有纸笔证明。[English proof](THEOREMS.md#swaps) · [中文证明](docs/FACE-SWAPS.md#result)

<a name="period"></a>

**项目定理 · 一段支撑区间内的共同增长率。** 记 $R_w(n)=w^{\lfloor n/(w-1)\rfloor}(1+n\bmod(w-1))$。对无分部限制、链接宽度至多 $w$ 的均匀超团，取 $2\le w\le p,\ 2\le k\le R_w(q)$，有 **$\lim_{d\to\infty}\beta_d^{1/d}=w^{1/(w-1)}$**。普通团取宽度二，传递锦标赛取宽度三，也服从这个公式。[定理](docs/FACE-PERIOD.md#result) · [English proof](THEOREMS.md#period)

**什么时候升两阶恰好乘三？** 取 $k=R_3(q)$，传递锦标赛和链接宽度至多三的均匀超团（$p\ge3$）均满足 $\beta_d=R_3(d+q)$，奇数阶差适用于所有 $d$，偶数阶差适用于 $d\ge q+6$。例如 $r=7,s=10,k=6$ 时，定向图新生 **81** 个极大面就能使一步晋升判定达到 P 完全，普通图至少要新生 **256** 个才可能晋升。[适用范围与复杂度](docs/FACE-PERIOD.md#cost) · [实体复验](scripts/check_face_period.py)

<a name="growth"></a>

**项目定理 · 普通图与多部图最终按同一倍数增长。** 固定阶差 $q$ 和支撑 $k$，让对象阶与见证阶同步增加，令 $c=\lceil k^{1/q}\rceil$。普通图不预设分部，取 $p=2,\ d=r-2$，门槛最终满足 **$\beta_{d+1}=c\beta_d$**。在最优公共邻域中只保留活点后，除有界多个点外，其余点必能分成大小为 $c$ 的独立部，每部与所有外点完全相连。剩余图决定常数。[结构定理](docs/FACE-GROWTH.md#result) · [English proof](THEOREMS.md#growth) · [稳定起点与有限优化](docs/FACE-GROWTH.md#kernel)

**阶差二只有一个例外。** 当 $q=2$ 时，普通图与 $s$ 部图的最终门槛均为 $c^{d+1}\lceil k/c\rceil$，唯一分开的是 **$k=5$**。五圈使普通图在所有 $d$ 上达到 $5\cdot3^d$，多部图最终需要 $6\cdot3^d$。[全部支撑的分类](docs/FACE-GROWTH.md#closed) · [模型迁移、复杂度与 Lean 范围](docs/FACE-GROWTH.md#audit) · [实际插入](scripts/check_face_growth.py)

<a name="width"></a>

**项目定理 · 局部冲突宽度决定最小记录阶。** 固定插入的记录 $E$，取所有能与它共同出现的外部点集，得到它的链接。若每个不可行集都含有一个至多 $w$ 点的不可行子集，称宽度至多 $w$。对无分部限制的 $p$ 均匀超图，$2\le w\le p$，在这个宽度上限下的首次晋升门槛，等于把记录、对象和见证的阶分别换成 $w,w+d,w+d+q$ 后的无宽度限制最优值。结论适用于任意 $k\ge2$。[换秩证明](docs/FACE-WIDTH.md#transfer) · [English](THEOREMS.md#width) · [Lean 等价](Lean/Incidence/FaceRecode.lean)

**同一种图也有不同门槛。** 固定四均匀超图，五点对象，七点见证，支撑三。只把编辑链接的宽度上限依次设为 2、3、4，最少新生数依次为 **7、5、4**。三例均只补一条四元记录，指定旧对象晋升且零失效。[判定宽度](docs/FACE-WIDTH.md#test) · [复验三例](scripts/check_face_width.py) · [复杂度与接线](docs/FACE-WIDTH.md#cost)

<a name="balance"></a>

**项目定理 · 单个外点，任意支撑。** 取 $d=1$，$m=q+1$，令 $n$ 为使 $\binom{n-1}q\ge k$ 的最小整数。在上述均匀超图模型下，$w\ge m+1$ 时有 **$\beta=\lceil nk/m\rceil$**。若 $n=m+2$，把宽度降到 $m$ 后仍取此值的充要条件为 $2k\le m^2$。[证明](docs/FACE-BALANCE.md#result) · [English](THEOREMS.md#balance) · [一般阶的宽度下界](docs/FACE-BALANCE.md#width)

<a name="packing"></a>

**项目定理 · 把一次编辑化为集合填充。** 最多能删去多少见证，还能让旧对象晋升？从每个活的新生见证里去掉编辑记录，剩下的一行有 $m=d+q$ 个外点。出现过的每个 $d$ 点集至少要在 $k$ 行里出现。取使 $K=\binom{q+a}q\ge k$ 的最小正整数 $a$，令 $n=m+a,\ u=K-k$。面关联图给出以下结论。

| 无分部限制的均匀超图 | 首次晋升的最少新生数 |
|---|---|
| $k=K,\ d\ge1$ | $\beta=\binom nm$ 当且仅当 $w\ge m+1$。等号决定整个链接。[每阶新生数](docs/FACE-PACKING.md#rigid) |
| $(a+1)u\le K,\ w\ge m+1$ | $\beta=\binom nm-P$。在 $n$ 点上，每个 $d$ 点集至多被删去 $u$ 次，$P$ 为最多能删的行数。[压缩证明](docs/FACE-PACKING.md#packing) |
| $q=1,\ d\ge1$ | 任意支撑 $k$ 下，$\beta=\binom{d+k}{d+1}$ 当且仅当 $w\ge d+2$。[Lean 充要条件](Lean/Incidence/FaceBinomial.lean) |

**同一对阶，连续九个支撑值。** 固定 $d=q=2,\ p\ge w\ge5$，支撑 2 至 10 的精确门槛依次为 **4、5、11、14、15、25、28、33、35**。[支撑七如何越过密度条件，支撑九为何比递推多一行](docs/FACE-PACKING.md#examples)

**换图型会怎样？** 固定 $d=q=1$，令 $c=\lceil k/2\rceil$。满足 $p\ge w\ge3$ 的均匀超图、定向图的传递团、普通团的门槛依次为 **$\binom{k+1}2$、$c(2k-c)$、$k^2$**。支撑五时分别是 **15、21、25**。低于各自门槛时旧对象不可能晋升。恰达门槛且零失效时，单步晋升判定已是 P 完全。[三个模型](docs/FACE-PACKING.md#models) · [English proof](THEOREMS.md#packing) · [静态、动态和并行推论](docs/FACE-PACKING.md#cost) · [复验](scripts/check_face_packing.py)

<a name="jump"></a>

**项目定理 · 高支撑下，局部宽度何时改变首次晋升门槛？** 仍取无分部限制的均匀超图和上述宽度上限。设 $d\ge1,\ k\ge3,\ n=2d+k$。把每个活的新生见证写成一行，每个出现过的外点写成一列。固定一个点会排除若干行。达到第二行下界时，每列至多排除两行，缺席两行的列可以用连接这两行的边表示。

| 宽度上限 | 最少新生数的下界 | 何时恰好达到下界 |
|---|---:|---|
| $w\ge d+k$ | $d+k$ | 当且仅当 $q\ge k-1$。[逐点计数](docs/FACE-JUMP.md#linear) |
| $w<d+k$ | $n$ | 当且仅当 $q\ge d+k-2$ 且 $2w\ge n$，其中 $2w=n$ 时还需 $4\mid n$。[下界](docs/FACE-JUMP.md#jump) · [四圈的必要性](docs/FACE-JUMP.md#parity) · [达到构造](docs/FACE-JUMP.md#cycles) |

**为什么相差一个？** 当 $n=2w$ 且 $w=2a+3$ 时，四圈无法覆盖全部行。若 $d+q\ge4+6a$，[Fano 平面与四圈](docs/FACE-JUMP.md#plane)恰好用 $n+1$ 行。固定 $(p,r,s,k)=(7,10,17,4)$，宽度上限从 5 到 6 再到 7，精确门槛依次为 **11、10、7**。[完整定理与未解区间](docs/FACE-JUMP.md#result) · [三轴代价](docs/FACE-JUMP.md#cost) · [English](THEOREMS.md#jump) · [Lean 充要条件](Lean/Incidence/FaceExact.lean) · [实际编辑复验](scripts/check_face_jump.py)

<a name="four"></a>

**项目分离 · 宽度相同，方向约束仍会改变答案。** 固定 $r-p=1,k=4$，最大面大小至多 $s$。点对编辑取 $p=2$，三元编辑取 $p=3$。按阶差 $q=s-r$ 读每列。定向图和三均匀超图都允许三点冲突。阶差为二时，要把指定的三个冲突定向成环，就必然多出第四个环。阶差再加一，七点锦标赛让两种模型重新取到相同门槛。

| 图型与面 | $q=1$ | $q=2$ | $q\ge3$ | 证明 |
|---|---:|---:|---:|---|
| 普通团、平衡团、编辑点对首次出现的同步团 | 16 | 8 | 8 | [相邻阶](docs/FACE-FOUR.md#adjacent) · [点对过滤](docs/FACE-ANCHOR.md#cut) |
| 定向图的传递团 | 12 | **8** | 7 | [五点排除](docs/FACE-FOUR.md#gap) · [七点构造](docs/FACE-FOUR.md#seven) · [Lean](Lean/Incidence/FaceSeven.lean) |
| 无分部限制的三均匀超团 | 10 | **7** | 7 | [完整对照](docs/FACE-FOUR.md#result) · [English](THEOREMS.md#four) |
| 编辑点对已有历史时刻的同步团 | 1 | 1 | 1 | [重复次数](docs/FACE-HISTORY.md#result) · [归约与复验](docs/FACE-FOUR.md#scope) |

<a name="three"></a>

**项目定理 · 支撑三的统一公式。** 设 $k=3,\ q\ge2$。点在活见证中总是一起出现时，把它们合成同一列。证明的关键一步是在 $d=2p-3$ 时，假设新生数小于 $2p^2$，推出列之间的极小冲突在每个连通分量内都有一个公共点。各分量的极大选择可以独立组合，由此把支撑条件转成精确的新生数。[列合并](docs/FACE-COMPONENTS.md#quotient) · [分量证明](docs/FACE-COMPONENTS.md#count) · [English](THEOREMS.md#components)

| 面族 | 最少新生数 $\beta$ | 证明与构造 |
|---|---|---|
| 无分部限制的 $p$ 均匀超图，$p\ge3$。写 $d+2=u(p-1)+a,\ 0\le a<p-1$ | $p^u(a+1)$。仅当 $d=p-2$ 且 $q\ge p-1$ 时减一 | [完整定理](docs/FACE-CRITICAL.md#result) · [Lean 全秩下界](Lean/Incidence/FaceThree.lean) · [圈的边覆盖](docs/FACE-CRITICAL.md#ring) · [English](THEOREMS.md#critical) |
| 定向图的传递锦标赛和三均匀超图，$d=2v+b,\ b\in\{0,1\}$ | $d=1$ 时为 **5**，其余为 $3^{v+1}2^b$ | [为何至少 18](docs/FACE-ODD.md#columns) · [Lean 下界](Lean/Incidence/FaceOdd.lean) · [English](THEOREMS.md#odd) |

例如 $r=5,s=7$，补一条弧只需 **18** 个新生极大面，同阶普通图补边需要 **32** 个。[复算两种图的指定对象晋升](scripts/check_face_thresholds.py) · [普通图证明](docs/FACE-CUBE.md#three)。这里的原创指仓库给出的推导，学术优先权仍待文献核验。

<a name="anchor"></a>

**一个例子看清图型的作用。** 固定 $r=4,s=6,k=3$，每一步都只插入一个二元记录。按点集去重，问至少新生几个极大面，才可能有一个旧四点面进入第三层。

| 可行面 | 最少新生数 | 决定答案的条件 |
|---|---|---|
| 普通团、任意边号的平衡团、首次插入该点对的同步团 | **16** | [固定两端后只需检查点对](docs/FACE-ANCHOR.md#cut) · [证明](docs/FACE-CUBE.md#three) |
| 定向图中的传递锦标赛 | **9** | [三点环允许更少的极大面](docs/FACE-ANCHOR.md#three) · [English](THEOREMS.md#anchor) |
| 同步团，该点对已有一个或至少两个历史时刻 | **3** 或 **1** | [每个历史时刻至多固定两个额外点](docs/FACE-HISTORY.md#lower) · [English](THEOREMS.md#history) |

[从实际记录复算四个例子](scripts/check_face_thresholds.py)可检查指定旧对象晋升和极大面零失效。这里按同步点集计数。逐事件和区间模型见[时序证明](docs/TEMPORAL.md)。

**一般分离。** 支撑二时，普通图与传递锦标赛的门槛比为 $(4/3)^{\lfloor(r-1)/2\rfloor}$。若同步团的编辑点对已有 $t$ 个历史时刻，门槛为 $2^{\max(0,r-1-2t)}$。[定向构造](docs/FACE-ANCHOR.md#width) · [单事件实现](docs/FACE-HISTORY.md#mask) · [归约与冻结](docs/FACE-HISTORY.md#host)

**更一般的参数范围**

| 图型与条件 | 最小新生量 $\beta$ | 本仓库的证明 |
|---|---|---|
| 普通图，$p=2,\ k\le2^q,\ d\ge5$ | $2^{d+h}$ | [冲突对与取整](docs/FACE-CUBE.md#proof) · [English](THEOREMS.md#cube) |
| $k=3,\ d=1,\ q\ge2$ | 多部超图 $p\ge3$ 为 **6**，普通图为 **7**，多部普通图为 **8** | [分部限制如何改变答案](docs/FACE-CUBE.md#three) |
| $s$ 部 $p$ 均匀超图，固定 $p,q,k$，充分大的 $d$ | $c\,m^d$，$m=\lceil k^{1/q}\rceil$。常数 $c$ 只需在 $q$ 个坐标上求解 | [起点](docs/FACE-KERNEL.md#result) · [闭式区域](docs/FACE-KERNEL.md#formula) · [English](THEOREMS.md#kernel) |

**同一个数连接三个复杂度维度。** 低于 $\beta$ 时，旧对象在该层全部冻结。恰达 $\beta$ 且零失效时，静态成员与一步晋升判定均 P 完全，一致 NC 全分解将推出 P = NC。在线报告晋升位在 OMv 下有条件平方根下界。[代价与归约](docs/FACE-CUBE.md#cost) · [其他阶同时冻结](docs/RANK-ISOLATION.md#theorem) · [可直接迁移的图型](docs/FACE-COPIES.md#transfer)

**普通图与多部图的证明范围。** Lean 已核验[二分取整](Lean/Incidence/FaceCube.lean)、[晋升下界及第五步饱和](Lean/Incidence/FaceDyadic.lean)和[截面计数引理](Lean/Incidence/FaceKernel.lean)。匹配构造、完整稳定定理及复杂度归约为纸笔证明。[小图复算](scripts/check_face_cube.py) · [多部求解器](scripts/check_face_kernel.py) · [开放问题](ATLAS.md#open)

<a name="rank-cap"></a>

### 什么样的超边批次会使维护变难？

**我们的投影定理。** 把顶点分成两半。当极小障碍至多有 $r$ 点时，每个目标投影都能由至多 $r$ 个较小问题的投影相交得到。沿同一张面关联图的扩张弧，这条引理同时给出[静态并行算法](docs/RANK-CAP.md#split)和[真实变化数量下界](docs/EDIT-DEGREE.md#charge)。[英文定理与证明思路](THEOREMS.md#rank-cap)

给定预算 $K$，答案不超过 $K$ 项就列全，否则报告超限。批次任务合计新生和失效。固定均匀秩 $r\ge3$，一个点的**编辑度**只统计含该点的变化记录。

| 任务 | 固定预算 | 多项式预算 |
|---|---|---|
| 静态极大超团或单次插入 | [AC⁰](docs/KNOWN-GAP.md#static) | [$\mathrm{NC}^{2r-1}$](docs/RANK-CAP.md#result) |
| 每点编辑度有常数上界的任意批次 | [AC⁰](docs/EDIT-DEGREE.md#fixed) | [$\mathrm{NC}^{2r-1}$](docs/EDIT-DEGREE.md#upper) |
| 增长的编辑度 | [$K=1$ 条件下界](docs/EDIT-GROWTH.md#transfer) | [规模与深度](docs/EDIT-GROWTH.md#upper) |
| 仅一点编辑度无界，其余点至多编辑一次 | [$K=1$ 时超限判定已 NP 完全](docs/EDIT-DEGREE.md#star) | [一个新生、三类剥离标签冻结仍困难](docs/EDIT-DEGREE.md#result) |
| 固定 $k$ 的极大 k-plex，任意批次 | [AC⁰](docs/KNOWN-GAP.md#apply) | [$\mathrm{NC}^{2k+1}$，且联合延迟为多项式](docs/KNOWN-GAP.md#defect) |

以秩三为例，插入任意多条互不相交的三元组仍可高效并行。只让它们共享一个点，就足以编码 SAT。静态与单次插入的预算任务在 NC⁵，同时有[条件二次输出下界](docs/FIBER-RANK.md#dual)。

[Lean 合并](Lean/Enumeration/RankJoin.lean) · [计数](Lean/Enumeration/RankCharge.lean) · [SAT](Lean/Enumeration/StarBatch.lean) · [列表补全](Lean/Enumeration/KnownGap.lean) · [缺陷](Lean/Enumeration/DefectRegion.lean) · [固定秩对照](scripts/check_rank_cap.py) · [单中心对照](scripts/check_star_batch.py) · [固定预算](scripts/check_constant_cap.py) · [缺陷对照](scripts/check_defect_delta.py)

<a name="net-route"></a>

### 怎样跳过未改变的极大解？

**我们的扩张弧定理。** 输入同一顶点域上的两份显式快照，按任意顺序联合报告全部新生与失效解，每项恰好一次。记变化总数为 $D$。给定多项式大小的预算 $K$，并行算法在 $D\le K$ 时列全答案，否则报告超限。[英文定理与证明思路](THEOREMS.md#net-route) · [中文证明](docs/NET-ROUTE.md#result)

| 允许无界批次 | 串行枚举 | 并行预算查询 |
|---|---|---|
| 普通团、双向团、多部团、平衡团 | [联合多项式延迟和空间](docs/NET-ROUTE.md#criterion) | [NC³](docs/NET-CAP.md#split) |
| 诱导传递锦标赛 | [从序列切口得到相同保证](docs/NET-ROUTE.md#walk) | [NC⁴](docs/NET-CAP.md#pivot) |
| 每窗有频次要求的区间团 | [计入两个端点后仍有相同保证](docs/NET-ROUTE.md#time) | [NC³](docs/NET-CAP.md#apply) |
| 允许空岸的闭合二部团 | [任一侧都有多项式延迟和空间](docs/NET.md#biclique) | [NC²](docs/NET-CAP.md#rows) |
| 固定 $r\ge3$ 的均匀超团 | [新生恰一个，失效与满足赋值一一对应](docs/SUN-BATCH.md#sat) | [判断 $D>1$ 已 NP 完全](docs/SUN-BATCH.md#result) |

[预算固定时](docs/KNOWN-GAP.md#apply)，前四行都有 AC⁰ 上界，区间团一行须同时固定频次。

**最后一行的另一种限制。** 插入记录共享 $r-2$ 个点，其余点两两不交时，即使[三类剥离标签同时冻结](docs/SUN-BATCH.md#freeze)也能编码 SAT。共享 $r-1$ 个点时，[延迟问题等价于静态横截集枚举](docs/SUN-BATCH.md#cover)。秩三的[累计二次指数](docs/FIBER-RANK.md#transfer)在一般 CNF 弱 SETH 下最优。

[Lean 路径证明](Lean/Enumeration/NetRoute.lean) · [扩张区域](Lean/Enumeration/NetRegion.lean) · [区间](Lean/Enumeration/NetSpan.lean) · [序列合并](Lean/Enumeration/NetMerge.lean) · [赋值对应](Lean/Enumeration/SunBatch.lean) · [枚举对照](scripts/check_net_route.py) · [超图对照](scripts/check_sun_batch.py)

### 聚合图不变，滑窗里能藏下哪两种计算？

**我们的单位速率滑窗定理。** 每个时刻恰有一条事件，定长窗口逐格移动。聚合图和全部极大团可以始终相同。幸存事件只有一个半径的一个阈值可能改变，而且可以选择由 Core 或 Truss 承载计算。[英文定理](THEOREMS.md#slide) · [中文证明](docs/SLIDE.md#result)

| 半径与目标 | 静态成员及单步变化 | 在线维护 |
|---|---|---|
| 固定半径，Core 与 Truss | [边界表算法，NC¹](docs/SLIDE.md#band) | [变化位最坏 O(1)](docs/SLIDE.md#queue) |
| 半径为窗宽的六分之一，Core 第 2 层 | [NL 完全](docs/SLIDE-CORE.md#two) | [全部 Truss 层号冻结](docs/SLIDE-CORE.md#cost) |
| 同一半径，Core 第 3 层起 | [P 完全](docs/SLIDE-CORE.md#gate) | [全部 Truss 层号冻结](docs/SLIDE-CORE.md#result) |
| 同一半径，Truss 支撑 2 起 | [P 完全](docs/SLIDE.md#proof) | [全部 Core 层号冻结](docs/SLIDE.md#core) |

后三行窗宽随输入规模增长。即使只在所有幸存标签全程冻结时计时，也有 [OMv 条件下的平方根更新障碍](docs/SLIDE.md#cost)。[Lean 拼接](Lean/Incidence/BandPeel.lean) · [Lean 时钟](Lean/Temporal/SlideClock.lean) · [边界表测试](scripts/check_band_peel.py) · [Core 测试](scripts/check_slide_core.py) · [Truss 测试](scripts/check_slide.py)

### 极大平衡团只失一生一，改几条边能承载计算？

同时翻转 $t$ 条边的符号，逐条保持原始支撑数。给定旧表，判断第 $k\ge2$ 层是否改变，在 [$t\le k$ 时属于 AC⁰](docs/BATCH-CAP.md#upper)，在 [$t=k+1$ 时已 P 完全](docs/BATCH-CAP.md#star)。如果真正更换三角形见证的改号边原始支撑均至多为 $k$，分界移到 [$k+2$](docs/BATCH-CAP.md#tight)。[一般判据](docs/BATCH-CAP.md#test) · [英文定理](THEOREMS.md#batch-cap) · [Lean](Lean/Incidence/BatchCap.lean) · [测试](scripts/check_batch_cap.py)

### 支撑总数不变，一次编辑还能藏下多少计算？

**我们的见证交换定理。** 用同一张关联图处理改号和改时。固定被编辑对象的三角形总数后，判定难度还取决于给算法哪些旧标签、要求它比较哪些层。[英文定理](THEOREMS.md#exchange) · [中文证明](docs/EXCHANGE.md#result)

改号时，$D$ 计极大平衡团的失效数加新生数。各行都问是否有任何 Truss 标签改变。固定支撑 $k\ge2$。

| 给什么输入，查哪些层 | 容易判定的范围 | 首个 P 完全实例 |
|---|---|---|
| 只给图，查全表 | $D\le2$ 全冻 | [$D=3$，原始支撑 $k$](docs/EXCHANGE.md#probe) |
| 给正确旧表，查全表 | [$D\le3$，查一层即可](docs/EXCHANGE.md#test) | [$D=4$，原始支撑 $k$](docs/EXCHANGE.md#signed) |
| 给正确旧表，只查第 $k$ 层，原始支撑 $k+1$ | $D\le2$ 全冻 | [$D=3$，改号边在更高层必降](docs/EXCHANGE.md#three) |
| 给正确旧表，改一个事件的时间，查所有半径 | 没有更换见证时全冻 | [只在半径 3 换出一个、换入一个](docs/EXCHANGE.md#time) |

时序构造中，全部 Core 标签和全时域单窗的极大团都保持不变，只有一个半径的一个 Truss 阈值可能变化。[共同的反馈构造](docs/EXCHANGE.md#host) · [在线下界与队列过期](docs/EXCHANGE.md#cost) · [Lean 旧表判据](Lean/Incidence/Exchange.lean) · [Lean 开关](Lean/Incidence/LiteralSwitch.lean) · [实体回归](scripts/check_exchange.py) · [证明范围](docs/EXCHANGE.md#audit)

### 极大解只变一点，什么时候已经能承载计算？

**我们的任意正配额判据。** 每组缺色都可以要求不同数量的见证。第一遍只剥离新对象。第二遍只让候选新见证里的旧对象免检，测量它们合在一起能得到多少支撑。缺额给出接入电路的位置。允许全色团新生时，还要计算同色替补能补上多少份。[英文定理](THEOREMS.md#quota) · [两遍判据](docs/QUOTA.md#test) · [全色情形](docs/QUOTA.md#common)

**一个同时区分图型与阶差的例子。** 对象比插入的记录多一个点。选一组与记录不相交的 $h$ 种颜色，要求 $d\ge2$ 份见证，其他组各需一份。见证至少留出一种备用颜色，极大面零失效。各模型首次晋升都需 $d$ 个新生面。下表是给出旧表后，全局晋升位达到 P 完全所需的新生数。

| 面语义 | 补一色或两色 | 补三色及以上 |
|---|---|---|
| [普通团、平衡团、同步团](docs/QUOTA-COUNT.md#jump) | $2d$ | $d+1$ |
| [传递锦标赛或记录阶至少为 3 的超图团](docs/QUOTA.md#transfer) | $d+1$ | $d+1$ |

在这些预算上，[同一阶对的其他正向量可全部冻结](docs/QUOTA.md#isolate)。[静态、动态与并行结论](docs/QUOTA.md#cost) · [禁止全色新生](docs/QUOTA-COUNT.md#star) · [证明范围](docs/QUOTA.md#audit)

### 一张关联图，三个复杂度问题

**我们的任意阶差定理。** 在 $p$ 部图中，每部用一种颜色，每条记录有 $e$ 个点。一个面最多取每色一点，且其中每个 $e$ 元组都有记录。取齐所有颜色的是全色面，其余称短面。

保留一个 $r$ 面，要求对它缺少的**每组** $h$ 种颜色，都能补出一个 $(r+h)$ 面，其中每个 $r$ 子面都存活。插入一条记录，原有极大面全部保持极大。旧晋升指原有对象第一次通过剥离。当 $e\le r+h<p$，首次旧晋升恰好需要 **$\max(1,r-e+2)$ 个新生极大面**。[中文证明](docs/GAP.md#result) · [English](THEOREMS.md#gap)

| 极大团允许怎样变化？ | 以六部普通图为例，每个三点团要求补齐任意两种缺色 |
|---|---|
| 最多新生两个 | [目标的全部旧位冻结](docs/GAP.md#cover)。 |
| 新生三个 | [两个全色团加一个短团](docs/GAP.md#switch)就能编码电路求值。同时可[冻结全部标量层号](docs/GAP.md#freeze)，包括 Core 和 Truss。 |
| 还要求全色团不变 | [恰好需要八个](docs/GAP-SHORT.md#cycle)。推广后，不同图型为此付出的额外代价可以相差任意大。 |

在精确门槛处，静态成员与一步晋升都是 P 完全。三部普通图的全 1 顶点核是 [NL 完全的例外](docs/GAP.md#three)。两者都有 [OMv 条件在线下界](docs/GAP.md#cost)。[证明与形式化范围](docs/GAP.md#audit)

### 旧答案可能改变时，只查旧表够不够？

**我们的统一判据。** 在带计数键的关联图上做单调插入时，先让旧对象免检，只剥离新对象。找出仍可能起作用的新见证涉及的旧对象。若它们在编辑后必然存活，判定是否有旧晋升只要查这些旧位，同时就知道所有新对象的答案。[一般定理](docs/KEYED.md#port) · [Lean 证明](Lean/Incidence/KeyedPort.lean)

**同一个判据给出三个门槛。** 在五部图上剥离三点团。每个缺部都要有足够多的扩展点，使扩成的四点团内所有三点团存活。插一条边，零失效，其他三部的需求固定为 $(1,2,1)$。下表的数字都数新生极大团。

| 两端需求 | 首次有新对象存活 $\beta$ | 首次有旧对象晋升 $\alpha$ | 给旧表的全局变化位达到 P 完全的预算 $\gamma$ |
|---|---|---|---|
| $(1,1)$ | 2 | 2 | [4](docs/PART-LINK.md#examples) |
| $(2,1)$ | 2 | 2 | [2](docs/PART-LINK.md#host) |

第一行新生两团就能改变答案，至多三团时全局变化位还在一致 AC⁰。第二行只提高一端的需求，两团就能接入电路。[数值证明与复算](docs/PART-LINK.md#examples)

对所有固定 $r\ge3,p\ge r+2$ 和正向量，三个门槛都能从共同邻域有限求出。全 1 时为 $(1,r,r)$。在 $\gamma$ 处，静态成员和一步晋升均 P 完全，其他正向量可同时冻结，在线仍有 OMv 条件平方根障碍。[完整分类](docs/PART-LINK.md#result) · [English](THEOREMS.md#part-link) · [验证范围](docs/PART-LINK.md#audit)

**跨图型的差距可以任意大。** 两端需求都为 1，其他三部改为 $(1,d,1)$，$d\ge2$。四种模型首次旧晋升都需要 $d$ 个新生团。给旧表的全局变化位，**普通团、平衡团、同步团的困难门槛为 $2d$，传递锦标赛只需 $d+1$**。一个有向环恰好去掉了线路需要检验的那份支撑。[证明与求解程序](docs/PART-LINK.md#gap) · [各模型限制](docs/PART-LINK.md#transfer)

### 只让一个坐标承担计算，其余层号能否全部冻结？

**可以。** 在三部图上插入一条边，恰好新生一个极大三角形，零失效。普通度核和边 Truss 的全部旧层号都冻结。此时按三角形数剥离**顶点**，问是否有顶点进入支撑二层，已经是 P 完全问题。[三类边如何变成三类顶点](docs/RANK-ISOLATION.md#host)

**统一定理。** 考虑最大团大小至多 $s$ 的 $p$ 均匀超图，包括普通图 $p=2$，也可以要求 $s$ 部。用 $(i,j)$ 表示由 $j$ 面共同支撑 $i$ 面。选定目标 $(r,s)$ 和支撑 $k\ge2$。在一次插入带来的新见证中，只检查包含新记录的对象。使这个局部剥离留下见证的最小极大面新生数记为 $\beta$。[定理](docs/RANK-ISOLATION.md#theorem) · [English](THEOREMS.md#isolation) · [有限求解](docs/FACE-BRANCH.md#local)

- **低于 $\beta$**，所有旧对象在目标层冻结，即使允许极大面失效。
- **恰好 $\beta$**，除[普通二核](docs/BIPARTITE.md#low)外，静态成员判定为 P 完全，一致 NC 分解将推出 P = NC。即使零失效并给出全部目标旧层号，判定有无晋升也为 P 完全。只对全部目标旧层号冻结的历程计时，在线仍有 OMv 条件平方根障碍。
- **同时冻结**。任意固定 $k\ge2$、任意阶差都成立。无论目标是否晋升，其余所有 $p\le j\le s,1\le i<j$ 坐标的全部旧层号都能保持不变。[证明](docs/RANK-ISOLATION.md#freeze)

**为什么目标可以独立变化？** 固定 $p,s,k$ 和输入类。从 $r=p$ 起，触发首次晋升所需的最小新生数 $\beta_r$ 随对象阶严格增加。在最优实例中，最多用 $\max(p,k-1)$ 个共享替身点就能让更高阶对象提前获得足够支撑，同时保留目标的计算能力。[严格增长](docs/FACE-COPIES.md#drop) · [反例与修正](docs/FACE-COPIES.md#example) · [有向、符号和单时刻的标量推论](docs/FACE-COPIES.md#transfer)

**支撑二的精确值。** $p>r$ 时只需一团。否则一般类取 $b=p-1$，多部类取 $b=1$。写 $r+1-p=ub+a$，$0\le a<b$，则

$$\beta=(b+1)^u(a+1).$$

同一构造还同时达到[每一阶的最小新增量](docs/RANK-ISOLATION.md#profile)。当支撑为 3 且 $s=r+2,r=p+1$ 时，五种限制给出 **4、5、6、7、8** 五个不同答案。证明借用了[已有面数极值方法](docs/REFERENCES.md)，用局部支撑推出编辑下界，再将极小实例接入计算归约。[统一证明路线](docs/INCIDENCE.md#plan)

下文的线性门槛允许更大极大面，并问任一层号能否变化。

### 三角形覆盖数的分界

**在同一张面关联图上量两个数。** $h$ 是碰到所有三角形最少要选的点数，$d$ 是一条边最多参加的三角形数。对支撑 2 的 Truss，$h\le2$ 或 $d\le2$ 时成员判定在 L，两个上界同时为 2 就已 L 完全。放宽到 **$h=d=3$，判定 P 完全**。即使已给全部旧层号、所有点核数恒为 4、每次只新生两个极大团且没有失效，问有无旧边晋升仍然困难。[定理与证明](docs/HUBS.md#boundary) · [English](THEOREMS.md#hubs)

同一套行列关联还给出普通核、符号和时序支撑，以及**无反向弧的有向 Truss**。最小正阈值对 $(1,1)$ 已经 P 完全，此时只需新增一个极大传递锦标赛。[跨图转换与原始输入代价](docs/HUB-TRANSFER.md#input)

### 一次插边能表达什么计算？

**本项目的统一归约。** 给定显式的单调支撑系统，问一个指定对象能否留下。即使有循环依赖、多个阈值和按键去重，我们也能把这个问题变成四部图插一条边后，是否有旧边的逐部 Truss 标签变化。**只新生一个极大团，零失效**。固定有界阈值时，构造规模对显式支撑表线性。每个共享输入位的开启只需插一条边。[定理与范围](THEOREMS.md#universal) · [七图型如何编码](docs/KEYED.md#model) · [证明路线](docs/INCIDENCE.md#plan)

**同图、同编辑，两种答案。** 只数三角形总数，所有旧边层号冻结。按第三点所在部计数，设前两部是插边两端。给出对应阈值的旧成员表后，$(2,1,1,1)$ 的全局变化位在 AC⁰，指定旧边晋升却是 P 完全。改成 $(3,1,1,1)$，连全局变化位也是 P 完全。[完整分界](docs/ONE-BIRTH.md#classification)

**推广到任意正向量。** 在至少四部的图中，任意指定逐部 Truss 正阈值向量 $t$。令 $d$ 为非端点部需求的最大值。只需新生 $\max(2,d)$ 个极大团、零失效，静态成员与一步晋升判定就都是 P 完全问题。即使给出完整旧正标签表，仍能只让 $t$ 承担计算。其他正 Truss 向量、全部正 Core 标签、所有按团总数剥离的标量层号同时冻结。[定理与范围](docs/PART-BUDGET.md#result) · [English](THEOREMS.md#part-budget)

当 $d\ge2$ 时，这个预算是旧边能晋升的精确最小值。全 1 时，一个新生团必冻结，两个就够。关键是让一条边的两项需求分别检查两个输入，再用反馈控制所有线路。[四种颜色如何实现电路](docs/PART-BUDGET.md#circuit)

### 从冻结到统一归约

**标量精确分界。** 在均匀超图中补一条缺失的 $p$ 元边，$p=2$ 就是普通图。固定 $2\le p\le s,\;1\le r<s$。若没有极大团失效，能使**至少一个旧对象的 $(r,s)$ 层号改变**的最小新生极大团数为

$$B_{\min}=\max(1,r-p+2).$$

例如普通图插边，Core 的分界是 **1**，三角形支撑边时分界是 **2**，四团支撑三角形时分界是 **3**。记 $b=\max(1,p-r)$。当 $p>r$ 时，每次实际插入都至少达到分界。

**带类型的三条分界。** 用各色点数向量 $e,r,s^a$ 表示编辑边、对象和各项见证，假设 $e\le r\le s^a$。某色只要在一项见证中需要的点数比对象多，就称为增长色。$d$ 是所有增长色中 $r_i-e_i$ 的最小值，$D$ 只在编辑触及的增长色上取最小值。若未触及增长色，旧标签永远冻结。否则假设每个新生极大团去掉编辑边中任一点后，都能在旧图中补入一个与该点同色的外点。

在这一[同色替补](docs/COLOR.md#model)条件下，对**任意均匀秩** $p\ge2$，旧标签首次可能改变所需的新生极大团数是 $T$。

$$U=d+2+\max(0,d+2-p),\qquad V=D+2,\qquad T=\min(U,V).$$

普通图取 $T=\min(D+2,2d+2)$。两个分量分别回答**支撑来自哪里**和**哪些变化能局部判定**。例如 $p=3$，$e=(3,0)$，$r=(9,3)$，$s=(10,4)$，取第 4 层。新生七个极大面就可能改变旧标签。此时给出旧成员表，全局变化位仍在 AC⁰。新生八个时，即使给出旧表也能 P 完全。[英文定理导读](THEOREMS.md#thresholds)

| 本项目证明的结论 | 证明入口与范围 |
|---|---|
| **任意正配额。** Lean 覆盖接口判据、键合并的计数界、编辑锥和全色互证。实体实现及复杂度为纸笔证明。 | [KeyedDeficit](Lean/Incidence/KeyedDeficit.lean) · [QuotaCone](Lean/Multipartite/QuotaCone.lean) · [QuotaBlock](Lean/Multipartite/QuotaBlock.lean) · [QuotaTransfer](Lean/Incidence/QuotaTransfer.lean) · [求解器](scripts/check_quota_cone.py) · [实体测试](scripts/check_quota_hosts.py) · [降阶](scripts/check_quota_star.py) |
| **任意阶差的全 1 需求。** Lean 覆盖下降、最高阶读数、星投影和顶点规则。实体构造与复杂度归约为纸笔证明。 | [PartGap](Lean/Multipartite/PartGap.lean) · [GapQuota](Lean/Multipartite/GapQuota.lean) · [GapStar](Lean/Multipartite/GapStar.lean) · [GapCore](Lean/Multipartite/GapCore.lean) · [接线](docs/GAP.md#wire) · [复算](scripts/check_part_gap.py) · [Core](scripts/check_gap_core.py) · [求解器](scripts/check_gap_budget.py) |
| **任意阶差的同时冻结。** Lean 已证明极小实例中的阈值下降、压缩与展开、接口保护和真实局部超图上的冻结。预算比较及外部接线为纸笔证明。 | [严格增长](docs/FACE-COPIES.md#drop) · [共享替身](docs/FACE-COPIES.md#compression) · [接口](docs/FACE-COPIES.md#port) · [Lean 关联图](Lean/Incidence/FaceCopies.lean) · [Lean 超图](Lean/Incidence/FaceReplica.lean) · [复算](scripts/check_face_copies.py) · [English](THEOREMS.md#copies) |
| **跨阶隔离。** Lean 已证明过滤、从极小性提取接口、一般秩的最高项下界、三角形对应及给定删除次序的冻结定理。其余系数、匹配构造和复杂度为纸笔证明。 | [过滤](docs/RANK-ISOLATION.md#shadow) · [Lean](Lean/Incidence/FaceShadow.lean) · [计数](docs/RANK-ISOLATION.md#profile) · [Lean](Lean/Incidence/FaceProduct.lean) · [隔离](docs/RANK-ISOLATION.md#freeze) · [Lean](Lean/Incidence/FaceGuard.lean) · [实体复算](scripts/check_face_shadow.py) |
| **首次晋升的复杂度。** 顶层见证的局部最小值同时决定冻结和计算困难。Lean 覆盖抽取、分支计数与换点，电路接线及计时为纸笔证明。 | [计数](docs/FACE-BRANCH.md#count) · [接线](docs/FACE-BRANCH.md#host) · [代价](docs/FACE-BRANCH.md#cost) · [覆盖数](docs/FACE-BRANCH.md#width) · [Lean](Lean/Incidence/FaceBranch.lean) · [乘积复算](scripts/check_face_branch.py) · [接口复算](scripts/check_face_port.py) |
| **同一冻结承诺下的查询分离。** 两点独立覆盖，每边至多两个三角形，每步至多失效一团。只对全冻结历程计时，第二层变化位最坏 O(1)，任一层号变化位仍有 OMv 条件平方根障碍。 | [算法与下界](docs/HUB-ONLINE.md#history) · [Lean](Lean/Peeling/HubHistory.lean) · [检验](scripts/check_hub_history.py) |
| **两个结构参数。** 三点覆盖承载循环计算。每个固定支撑 $k\ge3$，最小可行覆盖数 $k$ 已能达到 P 完全。 | [两点公式](docs/HUBS.md#easy) · [Lean](Lean/Peeling/HubTruss.lean) · [三点图](docs/HUBS.md#host) · [Lean](Lean/Peeling/ThreeHub.lean) · [高阈值](docs/HUBS.md#higher) · [测试](scripts/check_hub_lifts.py) |
| **在线分界。** 两点覆盖、每边至多两个三角形时，零失效支持对数时间。允许失效一团且只保证第二层冻结时，第二层变化位有 OMv 条件平方根下界。 | [模型与上界](docs/HUB-ONLINE.md#table) · [采样下界](docs/HUB-ONLINE.md#lower) · [穷举](scripts/check_hub_boundary.py) |
| **单弧更新。** 任意固定正阈值对的有向 Truss 变化位 P 完全，负例可冻结含零坐标的全部旧标签。 | [方向与填充](docs/HUB-TRANSFER.md#directed) · [Lean 方向引理](Lean/Peeling/HubOrientation.lean) · [实体图](scripts/check_hub_truss.py) · [高阈值测试](scripts/check_hub_direction.py) |
| **多项需求、按键计数。** 混合编辑的接口定理和带循环的统一归约。 | [接口与证明](docs/KEYED.md#boundary) · [归约](docs/KEYED.md#compiler) · [Lean 接口与根控制](Lean/Incidence/Keyed.lean) · [回归](scripts/check_keyed.py) |
| **标签替换与方向角色** | [TagOrbit](Lean/Incidence/TagOrbit.lean) · [TagCone](Lean/Incidence/TagCone.lean) · [TagWalk](Lean/Incidence/TagWalk.lean) · [TagWire](Lean/Incidence/TagWire.lean) · [RoleCone](Lean/Incidence/RoleCone.lean) · [标签范围](docs/TAG-CHANNELS.md#scope) · [方向范围](docs/ROLE-CONE.md#scope) |
| **跨秩投影与记录冻结** | [FrozenSlots](Lean/Incidence/FrozenSlots.lean) · [AnchorSpectrum](Lean/Incidence/AnchorSpectrum.lean) · [审计范围](docs/FROZEN-RANK.md#scope) |
| **多需求剥离与时序事件** | [DemandCycle](Lean/Incidence/DemandCycle.lean) · [StarWindow](Lean/Incidence/StarWindow.lean) · [审计范围](docs/CORE-CHANNELS.md#scope) |
| **路径剥离、严格增量与摊还快照** | [PathPeel](Lean/Incidence/PathPeel.lean) · [PathGain](Lean/Incidence/PathGain.lean) · [ProbeSnapshot](Lean/Incidence/ProbeSnapshot.lean) |
| **多阶计数与联合冻结** | [FrozenOrder](Lean/Incidence/FrozenOrder.lean) · [FrozenPattern](Lean/Incidence/FrozenPattern.lean) · [FrozenSpectrum](Lean/Incidence/FrozenSpectrum.lean) |
| **冻结层号与新生唯一性** | [FrozenDense](Lean/Incidence/FrozenDense.lean) · [FrozenFlag](Lean/Incidence/FrozenFlag.lean) |
| **链接与闭邻域编码** | [LinkCopy](Lean/Incidence/LinkCopy.lean) · [LinkRows](Lean/Incidence/LinkRows.lean) · [LinkKernel](Lean/Incidence/LinkKernel.lean) · [LinkQuery](Lean/Incidence/LinkQuery.lean) |
| **极大面、剥离、调度与矩阵** | [LinkLift](Lean/Incidence/LinkLift.lean) · [LinkPeel](Lean/Incidence/LinkPeel.lean) · [LinkFibre](Lean/Incidence/LinkFibre.lean) · [LinkMatrix](Lean/Incidence/LinkMatrix.lean) |
| **连续复制、矩阵与局部投影。** | [TwinCache](Lean/Incidence/TwinCache.lean) · [WingHistory](Lean/Incidence/WingHistory.lean) · [TwinThreshold](Lean/Incidence/TwinThreshold.lean) · [StarHistory](Lean/Incidence/StarHistory.lean) · [TwinProduct](Lean/Incidence/TwinProduct.lean) · [TwinLocal](Lean/Incidence/TwinLocal.lean) · [TwinBirth](Lean/Incidence/TwinBirth.lean) |
| **例外集与交集开关。** | [PinRead](Lean/Incidence/PinRead.lean) · [LostIndex](Lean/Incidence/LostIndex.lean) · [证明](docs/PINS.md#pin) |
| **蝴蝶的两个全局判据。** | [TwinWing](Lean/Incidence/TwinWing.lean) · [TwinWingRaw](Lean/Incidence/TwinWingRaw.lean) · [证明](docs/PINS.md#wing) |
| **双需求分区。实体归约为纸笔证明。** | [TwinSink](Lean/Incidence/TwinSink.lean) · [证明](docs/PINS.md#directed) |
| **逐轮压缩与混合查表。** | [CloneSupport](Lean/Incidence/CloneSupport.lean) · [证明](docs/CLONES.md#read) |
| **Core 两种问题与锥图投影。** | [CloneCore](Lean/Incidence/CloneCore.lean) · [CloneCone](Lean/Incidence/CloneCone.lean) · [证明](docs/CLONES.md#cone) |
| **双向支撑、极大解与全层号证书。** | [CloneFlow](Lean/Incidence/CloneFlow.lean) · [CloneFacet](Lean/Incidence/CloneFacet.lean) · [证明](docs/CLONES.md#facets) |
| **多需求与不同标签的精确乘积。** | [RowKeys](Lean/Incidence/RowKeys.lean) · [TagProduct](Lean/Incidence/TagProduct.lean) · [TagCut](Lean/Incidence/TagCut.lean) · [证明](docs/TAGGED.md#product) |
| **真实更新与最小新生数。** | [TagHost](Lean/Incidence/TagHost.lean) · [TagBudget](Lean/Incidence/TagBudget.lean) · [TagSharp](Lean/Incidence/TagSharp.lean) · [证明](docs/TAGGED.md#budget) |
| **替代条件、冻结与旧表读出。** | [TagTwin](Lean/Incidence/TagTwin.lean) · [TagCopy](Lean/Incidence/TagCopy.lean) · [TagLookup](Lean/Incidence/TagLookup.lean) · [证明](docs/TAGGED.md#read) |
| **逐部读出与三个计数。复杂度归约和时间界为纸笔证明。** | [TagLift](Lean/Incidence/TagLift.lean) · [TagCount](Lean/Incidence/TagCount.lean) · [TagPartner](Lean/Incidence/TagPartner.lean) · [证明](docs/TAGGED.md#online) |
| **从局部证书到真实晋升。最大稳定族与旧对象的支撑上限。** | [FaceThin](Lean/Incidence/FaceThin.lean) · [FaceAdjoin](Lean/Incidence/FaceAdjoin.lean) · [FaceInsert](Lean/Incidence/FaceInsert.lean) · [推导](docs/FACE-LIFT.md#star) |
| **均匀记录、补弧与跨模型门槛。** | [FaceGlobal](Lean/Incidence/FaceGlobal.lean) · [FaceOriented](Lean/Incidence/FaceOriented.lean) · [FaceBudget](Lean/Incidence/FaceBudget.lean) · [推导](docs/FACE-LIFT.md#models) |
| **同一条弧达到三个最优值，另外六格逐格达到。** | [FaceJoint](Lean/Incidence/FaceJoint.lean) · [推导](docs/FACE-LIFT.md#host) |
| **支撑剖面与有界阶缩减。** | [FaceShortage](Lean/Incidence/FaceShortage.lean) · [FaceProfileCore](Lean/Incidence/FaceProfileCore.lean) · [§3](docs/FACE-PROFILE.md#reduce) |
| **独立分量与多项式稳定起点。** | [FaceIsolated](Lean/Incidence/FaceIsolated.lean) · [FaceOnset](Lean/Incidence/FaceOnset.lean) · [§4](docs/FACE-PROFILE.md#onset) |
| **宽度二与三。** 普通团的完全幂公式和三均匀超团的 18 新生下界。 | [FaceEighteenWidth](Lean/Incidence/FaceEighteenWidth.lean) · [FaceBand](Lean/Incidence/FaceBand.lean) · [证明](docs/FACE-LEVELS.md#uniform) |
| **中点引理。** 从补弧晋升到 21 新生下界及匹配的局部锦标赛。 | [FaceMiddle](Lean/Incidence/FaceMiddle.lean) · [FaceTwentyOne](Lean/Incidence/FaceTwentyOne.lean) · [FacePaley](Lean/Incidence/FacePaley.lean) · [证明](docs/FACE-LEVELS.md#middle) |
| **定向增长率。** 整数奇偶下界、有序乘积与三个支撑条件。 | [FaceInteger](Lean/Incidence/FaceInteger.lean) · [FaceSeries](Lean/Incidence/FaceSeries.lean) · [FaceThreeLevels](Lean/Incidence/FaceThreeLevels.lean) · [证明](docs/FACE-LEVELS.md#audit) |
| **替换计数。** 从旧对象晋升到乘积下界。 | [FaceMean](Lean/Incidence/FaceMean.lean) · [FaceWeight](Lean/Incidence/FaceWeight.lean) · [FaceReturns](Lean/Incidence/FaceReturns.lean) · [FaceVolume](Lean/Incidence/FaceVolume.lean) · [FaceSwaps](Lean/Incidence/FaceSwaps.lean) · [证明](docs/FACE-SWAPS.md#lower) |
| **局部构造。** 任意阶差及整除时的精确值。 | [FaceComplete](Lean/Incidence/FaceComplete.lean) · [FaceLayers](Lean/Incidence/FaceLayers.lean) · [证明](docs/FACE-SWAPS.md#build) |
| **定向替换。** 固定点后重算来源。 | [FaceRoute](Lean/Incidence/FaceRoute.lean) · [FaceCharge](Lean/Incidence/FaceCharge.lean) · [FaceDouble](Lean/Incidence/FaceDouble.lean) · [FaceReveal](Lean/Incidence/FaceReveal.lean) · [证明](docs/FACE-SWAPS.md#directed) |
| **传递锦标赛。** 插入位置奇偶性与补弧晋升下界。 | [FaceSlot](Lean/Incidence/FaceSlot.lean) · [FaceOrder](Lean/Incidence/FaceOrder.lean) · [FaceRidge](Lean/Incidence/FaceRidge.lean) · [FaceDirectedRate](Lean/Incidence/FaceDirectedRate.lean) · [证明](docs/FACE-SWAPS.md#directed) |
| **宽度三下界。** 从旧对象晋升到奇数阶的加强界。 | [FaceTernary](Lean/Incidence/FaceTernary.lean) · [FaceTight](Lean/Incidence/FaceTight.lean) · [FaceFork](Lean/Incidence/FaceFork.lean) · [FacePeriod](Lean/Incidence/FacePeriod.lean) · [证明](docs/FACE-PERIOD.md#induction) |
| **任意宽度。** 分组乘积的支撑与局部均匀超图实现。 | [FaceCapacity](Lean/Incidence/FaceCapacity.lean) · [证明](docs/FACE-PERIOD.md#blocks) |
| **冲突组。** 缺少完整冲突组时的外点数与活行数。 | [FaceConflict](Lean/Incidence/FaceConflict.lean) · [FacePrivate](Lean/Incidence/FacePrivate.lean) · [FaceScarce](Lean/Incidence/FaceScarce.lean) · [证明](docs/FACE-GROWTH.md#scarce) |
| **组间干扰。** 短极大面计费、漏组额外分支、组间禁配。 | [FaceFacetGrowth](Lean/Incidence/FaceFacetGrowth.lean) · [FaceSelect](Lean/Incidence/FaceSelect.lean) · [FaceTouch](Lean/Incidence/FaceTouch.lean) · [证明](docs/FACE-GROWTH.md#groups) |
| **稳定性。** 剩余规模与递推到稳定的算术。完整图构造和闭式分类见纸笔证明。 | [FaceResidue](Lean/Incidence/FaceResidue.lean) · [FaceEventual](Lean/Incidence/FaceEventual.lean) · [证明](docs/FACE-GROWTH.md#kernel) |
| **单点支撑。** 不重复的换点与任意支撑的取整公式。 | [FaceBalance](Lean/Incidence/FaceBalance.lean) · [FaceOne](Lean/Incidence/FaceOne.lean) · [证明](docs/FACE-BALANCE.md#exchange) |
| **宽度代价。** 增加一个外点的代价和多两个点时的取等条件。 | [FaceLocalDensity](Lean/Incidence/FaceLocalDensity.lean) · [FaceTwoExtra](Lean/Incidence/FaceTwoExtra.lean) · [证明](docs/FACE-BALANCE.md#two) |
| **关联计数。** 逐点支撑和各阶新生数下界。 | [FaceSlice](Lean/Incidence/FaceSlice.lean) · [FaceMass](Lean/Incidence/FaceMass.lean) · [FaceFront](Lean/Incidence/FaceFront.lean) · [FaceShadowSize](Lean/Incidence/FaceShadowSize.lean) · [证明](docs/FACE-PACKING.md#count) |
| **取等。** 等号强制整个链接，宽度决定能否实现。 | [FaceComplete](Lean/Incidence/FaceComplete.lean) · [FaceSpread](Lean/Incidence/FaceSpread.lean) · [FaceBinomial](Lean/Incidence/FaceBinomial.lean) · [证明](docs/FACE-PACKING.md#rigid) |
| **集合填充。** 压缩到固定点数，再从填充构造均匀记录。 | [FacePack](Lean/Incidence/FacePack.lean) · [FaceCompress](Lean/Incidence/FaceCompress.lean) · [FacePacking](Lean/Incidence/FacePacking.lean) · [证明](docs/FACE-PACKING.md#packing) |
| **越过密度条件。** 两个互补五圈在支撑七时恰好达到 25 个新生。 | [FaceRowCheck](Lean/Incidence/FaceRowCheck.lean) · [FaceOmissions](Lean/Incidence/FaceOmissions.lean) · [连续九个支撑值](docs/FACE-PACKING.md#examples) |
| **方向约束。** 两组独立集给出下界，三部循环定向实现外部最优。 | [FaceSides](Lean/Incidence/FaceSides.lean) · [FaceOrientation](Lean/Incidence/FaceOrientation.lean) · [FaceCycleHost](Lean/Incidence/FaceCycleHost.lean) · [FaceCyclic](Lean/Incidence/FaceCyclic.lean) · [证明](docs/FACE-PACKING.md#models) |
| **换秩。** Lean 核验链接保真、最小可编码秩、宽度判据、支撑三预算上的旧对象接口和高阶排除。 | [FaceLink](Lean/Incidence/FaceLink.lean) · [FaceRecode](Lean/Incidence/FaceRecode.lean) · [FaceWidth](Lean/Incidence/FaceWidth.lean) · [FaceWidthPort](Lean/Incidence/FaceWidthPort.lean) · [证据边界](docs/FACE-WIDTH.md#audit) |
| **逐点下降和四圈条件。** Lean 从晋升推出下界，证明取等时宽度恰为行数一半时每个极小覆盖都给出配对。 | [FaceSlope](Lean/Incidence/FaceSlope.lean) · [FaceJump](Lean/Incidence/FaceJump.lean) · [FacePairing](Lean/Incidence/FacePairing.lean) · [FaceParity](Lean/Incidence/FaceParity.lean) · [FaceSquare](Lean/Incidence/FaceSquare.lean) |
| **匹配构造和精确值。** Lean 验证乘积、圈与 Fano 块、均匀记录实现和全部极大新生数。 | [FaceBlocks](Lean/Incidence/FaceBlocks.lean) · [FaceBuild](Lean/Incidence/FaceBuild.lean) · [FaceRing](Lean/Incidence/FaceRing.lean) · [FaceCycles](Lean/Incidence/FaceCycles.lean) · [FaceExact](Lean/Incidence/FaceExact.lean) · [范围](docs/FACE-JUMP.md#audit) |
| **一般秩的支撑三下界。** Lean 从旧对象晋升推出所有参数的计数下界。局部匹配构造见上行。接线与复杂度归约为纸笔证明。 | [FaceRate](Lean/Incidence/FaceRate.lean) · [FaceRows](Lean/Incidence/FaceRows.lean) · [FaceCluster](Lean/Incidence/FaceCluster.lean) · [FaceComponents](Lean/Incidence/FaceComponents.lean) · [FaceThree](Lean/Incidence/FaceThree.lean) · [声明索引](docs/FACE-COMPONENTS.md#lean) |
| **临界深度与宽度三。** 临界计数和另一条奇数阶证明。 | [FaceDeficit](Lean/Incidence/FaceDeficit.lean) · [FaceCritical](Lean/Incidence/FaceCritical.lean) · [FaceMix](Lean/Incidence/FaceMix.lean) · [FaceColumns](Lean/Incidence/FaceColumns.lean) · [FaceEighteen](Lean/Incidence/FaceEighteen.lean) · [FaceOdd](Lean/Incidence/FaceOdd.lean) · [复验](scripts/check_face_odd.py) |
| **跨图型的标量门槛。** Lean 核验定向恢复、局部递推、三点冲突下界、历史时刻的固定点及去重。实体接线和复杂度为纸笔证明。 | [换点接口](docs/FACE-ANCHOR.md#host) · [FaceAnchor](Lean/Incidence/FaceAnchor.lean) · [FaceLocal](Lean/Incidence/FaceLocal.lean) · [FaceTriple](Lean/Incidence/FaceTriple.lean) · [FaceHistory](Lean/Incidence/FaceHistory.lean) · [定向与超图](scripts/check_face_anchor.py) · [时序](scripts/check_face_history.py) |
| **还原新见证。** Lean 覆盖任意边号与同步团。有向图的三段拼接为纸笔证明。 | [跨图型](docs/PART-LINK.md#transfer) · [Lean](Lean/Incidence/LocalFlag.lean) · [测试](scripts/check_local_flag.py) |
| **旧表与高阶门槛。** Lean 证明一般判据、多部面实例、乘积等号与全色覆盖。缺额、接线和代价为纸笔证明。 | [判据](docs/PART-LINK.md#test) · [Lean](Lean/Multipartite/PartLink.lean) · [等号](docs/PART-LINK.md#rigid) · [Lean](Lean/Multipartite/PartRigid.lean) · [接线](docs/PART-LINK.md#host) · [向量隔离](docs/PART-LINK.md#isolate) · [代价](docs/PART-LINK.md#cost) · [求解与测试](scripts/check_part_link.py) |
| **逐部向量隔离。** Lean 覆盖乘积下界、精确计数、保护条件和逻辑线路等价。实体接线、完整旧表和复杂度为纸笔证明。 | [计数](docs/PART-BUDGET.md#count) · [Lean](Lean/Multipartite/PartProduct.lean) · [开关](docs/PART-BUDGET.md#switch) · [Lean](Lean/Multipartite/PartBudget.lean) · [冻结](docs/PART-BUDGET.md#freeze) · [Lean](Lean/Multipartite/PartShield.lean) · [逻辑](Lean/Multipartite/PartStrip.lean) · [复算](scripts/check_part_budget.py) |
| **多种对象型。** 从边推广到任意固定 $r$ 点团、至少 $r+2$ 部。低阈值下给新生团或只给插边，零变化流上分别可达 O(1) 与摊还 O(√N)，后者在 OMv 下指数匹配。 | [局部定理](docs/ONE-BIRTH.md#local) · [Lean](Lean/Multipartite/PartFaces.lean) · [实体构造](docs/ONE-BIRTH.md#host) · [在线证明](docs/ONE-BIRTH.md#online) · [图测试](scripts/check_one_birth.py) · [在线测试](scripts/check_one_stream.py) |
| **标量分界以下**，无失效时所有旧层号冻结。即使允许失效，新对象的层号也恰好是单个包含它的团能给出的最大支撑。 | [证明与 AC⁰ 推论](docs/INCIDENCE.md#theorem) · [Lean 主定理](Lean/Incidence/FaceBarrier.lean) · [计数引理](Lean/Incidence/FaceCount.lean) · [穷举](scripts/check_faces.py) |
| 每个固定层 $k\ge b+3$ 的静态成员判定 P 完全。**恰到标量分界**且无失效时，单步变化判定也 P 完全，在线变化位在 OMv 下有条件平方根下界。 | [实体构造](docs/PORTS.md) · [单步判定](docs/PORTS.md#static) · [在线归约](docs/PORTS.md#online) · [Lean 端口条件下的等价](Lean/Incidence/PortTransfer.lean) · [回归](scripts/check_incidence.py) · [低层反馈归约](docs/COLOR-HARD.md#switch) |
| **低于 U**，新对象存活当且仅当有一个包含它的新生极大面同时满足全部需求。**达到 T**，即使有同色替补也能改变旧标签。 | [计数证明](docs/SHARP.md#count) · [Lean](Lean/Incidence/ColorSharp.lean) · [匹配构造](docs/ATTAIN.md#one) · [旧标签](docs/ATTAIN.md#two) |
| **低于 V**，在全部新生极大面的子面族上剥离，对照旧成员表就能判定全局变化。**达到 V**，给出旧表也能 P 完全。 | [局部证明](docs/SHARP.md#star) · [Lean](Lean/Incidence/ColorLocal.lean) · [AC⁰ 电路](docs/SHARP.md#parallel) · [反馈归约与 OMv](docs/ATTAIN.md#feedback) · [测试](scripts/check_color_star.py) |
| **一次变化与两次变化**。单项支撑，$B=U<V$ 且给出旧成员表。问有无变化在 AC⁰，问是否至少两处变化或指定对象是否变化，在同一层就能 P 完全。在线下界允许负例每步恰有一次变化。 | [证明与在线条件下界](docs/ATTAIN.md#query) · [复验](scripts/check_color_star.py) |
| **单项支撑**。同色替补和无失效可以给出不同的分界。 | [对照](docs/COLOR.md#boundary) · [普通图情形](Lean/Incidence/ColorGraph.lean) · [实体构造](docs/COLOR-HARD.md) · [回归](scripts/check_colored.py) |
| **多项支撑需求**。在相应预算内，新对象存活必须有同一极大面满足全部需求。强制保留一批对象后，可在旧图上重算全部旧成员。 | [证明与 AC⁰ 变化位](docs/COLOR.md#pins) · [逐色计数](Lean/Incidence/ColorCount.lean) · [下降](Lean/Incidence/ColorLayer.lean) · [重算](Lean/Incidence/ColorEdit.lean) · [穷举](scripts/check_color_layer.py) |
| **反向分离**，Core、Truss 冻结时，极大团族最多能变化多大？ | [原稿精确极值](#papers) · [Lean](Lean/Extremal/SaturationExact.lean) · [超图三重冻结](docs/UNIFORM-SEAL.md) |
| **二部图**。每步一个新生闭合二部团，固定多项矩形支撑的变化位在多项式预处理后可在全负流上每步 O(1) 报告。 | [端点判据](docs/COLOR.md#rectangles) · [Bitruss 第 2 层完整维护](docs/BISTREAM.md) · [四次新生下界](docs/BIPARTITE.md#switch) |

以上是本项目围绕极大解与剥离关系提出并推导的研究结果。按阶数计算支撑已有 [Nucleus decomposition](https://sariyuce.com/papers/tweb17.pdf) 等先行工作。这里单列本项目的证明与[引用依据](docs/REFERENCES.md)，首轮对照见[贡献核查](docs/PRIORITY.md)。[七图型对照与反例](docs/INCIDENCE.md#scope)解释哪些信息不能丢掉。[证明路线](docs/INCIDENCE.md#plan)列出有向、符号、时序和带类型模型还缺的迁移条件。

下方用**七种图型、三类结构、三个复杂度维度**检验统一理论。另见[专题证明](docs/README.md)、[定理对照表](THEOREMS.md)和[Lean 目录](Lean/README.md)。

### 如何读表

- **静态与并行**针对同一判定问题。剥离类给定阈值，问指定对象是否存活。完整分解至少能回答这个问题。[P 障碍](ATLAS.md#models)表示若有一致 NC 算法则 P = NC。另见[剥离的通用工作量与深度上界](ATLAS.md#peeling-cost)。
- **动态**默认采用多项式预处理后的确定性精确在线插入模型。批量改号只比较两端，滑窗只比较幸存事件。**零变下界**表示对任意固定 ε > 0，即使只在旧标签全程冻结的序列上要求速度，也不能同时达到更新 $O(N^{1/2-\varepsilon})$ 和末次查询 $O(N^{1-\varepsilon})$。**存在下界**用同一对指数排除小结构存在性查询，不加冻结条件。两者都以 [OMv 猜想及 OuMv 定理 2.7](https://arxiv.org/pdf/1511.06773#page=14) 为前提。N 计顶点与关系记录总数上界。**变化位**只问任一旧对象的成员位或标签有无变化。
- 每格链接给出证明或归约。最右列列出部分 Lean 引理及相关论文，文献有时只提供模型或出发问题。[详细总表](ATLAS.md)给出各项参数域、归约与[开放问题](ATLAS.md#open)。

<a name="core"></a>

## 1. 核 Core

允许超边收缩时见[带颜色的关联核](#star-quotas)。下表的均匀超图使用完整超边。

[四分类](#port-states)适用于固定的双端配额，允许类型矩阵不对称。[证明与例子](docs/PORT-STATES.md#example)

顶点能否留下取决于有多少邻居也能留下。有向图和多部图同时检查多项要求。时序行把每次接触作为独立的剥离对象。

[七类批次模型](docs/CAUSES.md#models) · [小证书判定](docs/CAUSES.md#peeling) · [在线代价](docs/CAUSES.md#online)

| 图型 | 静态成员判定 | 动态维护 | 并行 | Lean 与文献 |
|---|---|---|---|---|
| 无向 | [2 为 L 完全](docs/BIPARTITE.md#low) · [3 为 P 完全](ATLAS.md#core-hardness) · [固定预算](docs/MENU-SHIFT.md#weight) · [核层森林](docs/CORE-FOREST.md#image) · [自适应恢复 PSPACE 完全](docs/CHAIN-DEPTH.md#result) | [2 多对数](docs/BIPARTITE.md#low) · [3 零变下界](docs/ONLINE.md#hosts) · [两种判定分界](docs/CLONES.md#core) · [同邻点在线界](docs/TWIN-STREAM.md#gates) · [路径下界](docs/PATH-MATRIX.md#core) · [同邻点门槛](docs/CORE-CHANNELS.md#scalar) · [一同邻与非自适应查询](docs/TREE-PROBES.md#lower) · [全阶冻结](docs/RIDGE-STREAM.md#freeze) · [三新生冻结](docs/FORK.md#freeze) · [冻结奇偶](docs/WINDOWS.md#cone) · [单路变化](docs/STAR-PAIR.md#online) · [输入边数](docs/HIGH-CORE.md#result) · [路径下界](docs/HIGH-CORE.md#time) · [交叠预算](docs/TRACE-BUDGET.md#result) · [选层](docs/PROBE-COVER.md#packets) · [精确恢复](docs/EXACT-PROBES.md#scalar) · [插入与删除](docs/CORE-FOREST.md#cuts) · [同图保持](docs/CORE-FOREST.md#lift) | [2 在 NC²](docs/BIPARTITE.md#low) · [3 有 P 障碍](ATLAS.md#core-hardness) · [完整旧层号](docs/PINS.md#tables) · [单步判定](docs/CORE-CHANNELS.md#one) · [支撑奇偶](docs/WINDOWS.md#parallel) · [批次选择](docs/STAR-PAIR.md#patterns) · [限轮查询](docs/BATCH-GAME.md#scalar) · [标量限轮](docs/CORE-FOREST.md#result) | [Lean](Lean/Peeling/SilentCore.lean) · [Anderson–Mayr][am] · [Couto–Fernandes][cf] · [树查询归属](docs/PRIORITY.md#tree-probes) · [预装计费归属](docs/PRIORITY.md#ridge-stream) · [历史容量归属](docs/PRIORITY.md#fork) · [诱导测试归属](docs/PRIORITY.md#windows) · [共中心插入](docs/PRIORITY.md#star-pair) · [共用边](docs/PRIORITY.md#high-core) · [输入模式](docs/PRIORITY.md#trace-budget) · [选层](docs/PRIORITY.md#probe-cover) · [精确恢复](docs/PRIORITY.md#exact-probes) · [限轮查询](docs/PRIORITY.md#batch-game) · [固定预算](docs/PRIORITY.md#menu-shift) · [森林](docs/PRIORITY.md#core-forest) · [阈值](docs/PRIORITY.md#chain-depth) · [独立位查询](docs/CUBE-DEPTH.md#hosts) |
| 有向 | [双单位配额 NL 完全，其他正配额 P 完全](docs/CORE-CHANNELS.md#static) · [单向配额](docs/QUOTA-FLOW.md#result) · [固定预算](docs/MENU-SHIFT.md#weight) | [全 1 目标下界](docs/GAP.md#cost) · [零变下界](ATLAS.md#directed) · [路径下界](docs/PATH-MATRIX.md#core) · [同邻点门槛](docs/CORE-CHANNELS.md#typed) · [单向配额](docs/QUOTA-FLOW.md#forest) · [弧预算](docs/ARC-BUDGET.md#degree) · [选层](docs/PROBE-COVER.md#pairs) · [精确恢复](docs/EXACT-PROBES.md#degree) | [全 1 在 NC²，其他正配额有 P 障碍](docs/CORE-CHANNELS.md#static) · [单步判定](docs/CORE-CHANNELS.md#one) · [单向配额](docs/QUOTA-FLOW.md#upper) · [批次判定](docs/ARC-BUDGET.md#cost) · [限轮查询](docs/BATCH-GAME.md#degree) · [单记录查询](docs/MENU-SHIFT.md#degree) | [Lean](Lean/Directed/DirectedFreeze.lean) · [出发问题][cf] · [归属](docs/PRIORITY.md#quota-flow) · [弧预算](docs/PRIORITY.md#arc-budget) · [选层](docs/PRIORITY.md#probe-cover) · [精确恢复](docs/PRIORITY.md#exact-probes) · [限轮查询](docs/PRIORITY.md#batch-game) · [单记录查询](docs/PRIORITY.md#menu-shift) · [独立位查询](docs/CUBE-DEPTH.md#hosts) |
| 二部 | [一岸为 1 在 AC⁰，(2,2) 为 L 完全](docs/BIPARTITE.md#low) · [其余正阈值对 P 完全](docs/BIPARTITE.md#core) · [定向点对](docs/QUOTA-FLOW.md#circuit) · [带颜色关联](docs/STAR-QUOTAS.md#result) | [(2,2) 多对数](docs/BIPARTITE.md#low) · [高阈值对零变下界](docs/BIPARTITE.md#core) · [同邻列](docs/CLONES.md#raw) · [同邻点在线界](docs/TWIN-STREAM.md#gates) · [路径下界](docs/PATH-MATRIX.md#core) · [同邻点门槛](docs/CORE-CHANNELS.md#ports) · [定向点对](docs/QUOTA-FLOW.md#lower) · [半数门槛](docs/STAR-QUOTAS.md#half) · [非自适应双二门槛](docs/TREE-PROBES.md#lower) · [冻结端点星](docs/SPARSE-STREAM.md#stars) · [逐位一条](docs/SINGLE-INPUT.md#quota) · [选层](docs/PROBE-COVER.md#fringe) · [精确恢复](docs/EXACT-PROBES.md#degree) | [低阈值在 NC²](docs/BIPARTITE.md#low) · [高阈值有 P 障碍](docs/BIPARTITE.md#core) · [单步判定](docs/CORE-CHANNELS.md#one) · [定向点对](docs/QUOTA-FLOW.md#result) · [同邻分界](docs/STAR-QUOTAS.md#parallel) · [限轮查询](docs/BATCH-GAME.md#degree) | [Lean](Lean/Bipartite/BiCoreBoundary.lean) · [命题 6][cf] · [归属](docs/PRIORITY.md#quota-flow) · [关联核归属](docs/PRIORITY.md#star-quotas) · [树查询归属](docs/PRIORITY.md#tree-probes) · [历史界归属](docs/PRIORITY.md#sparse-stream) · [联合读数](docs/PRIORITY.md#single-input) · [选层](docs/PRIORITY.md#probe-cover) · [精确恢复](docs/PRIORITY.md#exact-probes) · [限轮查询](docs/PRIORITY.md#batch-game) · [独立位查询](docs/CUBE-DEPTH.md#hosts) |
| 多部 | [全 1 时三部 NL 完全，四部起 P 完全](docs/GAP.md#core) · [三部起非全 1 正向量均 P 完全](docs/QUOTA.md#vertex) · [三部 (1,1,2) 为 P 完全](docs/POSITIVE.md#core) · [双向单位需求](docs/MUTUAL.md#result) · [非对称矩阵](docs/PORT-STATES.md#result) · [连通正配额图](docs/TYPE-KERNEL.md#trim) · [混合配额](docs/MIXED-PORTS.md#blocks) | [全 1 目标下界](docs/GAP.md#cost) · [全正标签零变下界](docs/POSITIVE.md#time) · [路径下界](docs/PATH-MATRIX.md#core) · [同邻点门槛](docs/CORE-CHANNELS.md#typed) · [共同门槛](docs/MUTUAL.md#online) · [最大配额开关](docs/PORT-STATES.md#online) · [同邻门槛](docs/TYPE-KERNEL.md#result) · [成员门槛](docs/MIXED-PORTS.md#online) · [联合计数](docs/THREE-PROFILES.md#core) · [选层](docs/PROBE-COVER.md#index) · [精确恢复](docs/EXACT-PROBES.md#parts) | [NL 情形在 NC²](docs/GAP.md#three) · [P 障碍](docs/POSITIVE.md#core) · [单步判定](docs/CORE-CHANNELS.md#one) · [独立环数](docs/MUTUAL.md#gates) · [四分类](docs/PORT-STATES.md#upper) · [双向门](docs/TYPE-KERNEL.md#wires) · [五种读数](docs/MIXED-PORTS.md#parallel) · [批次判定](docs/THREE-PROFILES.md#cost) · [限轮查询](docs/BATCH-GAME.md#parts) | [Lean](Lean/Multipartite/PartCircuit.lean) · [电路问题][cvp] · [归属](docs/PRIORITY.md#mutual) · [双端](docs/PRIORITY.md#port-states) · [类型图归属](docs/PRIORITY.md#type-kernel) · [混合端口归属](docs/PRIORITY.md#mixed-ports) · [联合计数](docs/PRIORITY.md#three-profiles) · [选层](docs/PRIORITY.md#probe-cover) · [精确恢复](docs/PRIORITY.md#exact-probes) · [限轮查询](docs/PRIORITY.md#batch-game) · [独立位查询](docs/CUBE-DEPTH.md#hosts) |
| 时序 | [半径 ≥1 时第 2 层 NL 完全](docs/TEMPORAL.md#reachability) · [≥3 为 P 完全](docs/TEMPORAL.md#core) · [单位速率滑窗](docs/SLIDE-CORE.md#result) · [固定预算](docs/MENU-SHIFT.md#weight) · [全层时间](docs/INTERVAL-PEEL.md#events) | [全半径零变下界](docs/TEMPORAL.md#time) · [固定半径 O(1)](docs/SLIDE.md#queue) · [增长半径下界](docs/SLIDE-CORE.md#cost) · [路径下界](docs/PATH-MATRIX.md#core) · [同邻点门槛](docs/CORE-CHANNELS.md#time) · [全半径与一次新生](docs/TIME-KEYS.md#online) · [输入边数](docs/HIGH-CORE.md#result) · [路径下界](docs/HIGH-CORE.md#time) · [逐位一条](docs/SINGLE-INPUT.md#time) · [选层](docs/PROBE-COVER.md#time) · [精确恢复](docs/EXACT-PROBES.md#degree) · [半径与速率](docs/WINDOW-FOLD.md#cost) | [2 在 NC²](docs/TEMPORAL.md#reachability) · [≥3 有 P 障碍](docs/TEMPORAL.md#core) · [单位速率、固定半径 NC¹](docs/SLIDE.md#band) · [单步判定](docs/CORE-CHANNELS.md#parallel) · [限轮查询](docs/BATCH-GAME.md#degree) · [单记录查询](docs/MENU-SHIFT.md#degree) · [多槽时钟](docs/WINDOW-FOLD.md#upper) | [Lean](Lean/Temporal/TimeWire.lean) · [事件模型][events] · [共用边](docs/PRIORITY.md#high-core) · [联合读数](docs/PRIORITY.md#single-input) · [选层](docs/PRIORITY.md#probe-cover) · [精确恢复](docs/PRIORITY.md#exact-probes) · [限轮查询](docs/PRIORITY.md#batch-game) · [单记录查询](docs/PRIORITY.md#menu-shift) · [独立位查询](docs/CUBE-DEPTH.md#hosts) · [速率查新](docs/PRIORITY.md#window-fold) · [区间查新](docs/PRIORITY.md#interval-peel) |
| 符号 | [双单位配额 NL 完全，其他正配额 P 完全](docs/CORE-CHANNELS.md#static) | [零变下界](ATLAS.md#signed) · [路径下界](docs/PATH-MATRIX.md#core) · [同邻点门槛](docs/CORE-CHANNELS.md#typed) · [逐位一条](docs/SINGLE-INPUT.md#signed) · [选层](docs/PROBE-COVER.md#pairs) · [精确恢复](docs/EXACT-PROBES.md#degree) | [全 1 在 NC²，其他正配额有 P 障碍](docs/CORE-CHANNELS.md#static) · [单步判定](docs/CORE-CHANNELS.md#one) · [限轮查询](docs/BATCH-GAME.md#degree) | [Lean](Lean/Multipartite/ProfileAxis.lean) · [另见负度上限][caps] · [联合读数](docs/PRIORITY.md#single-input) · [选层](docs/PRIORITY.md#probe-cover) · [精确恢复](docs/PRIORITY.md#exact-probes) · [限轮查询](docs/PRIORITY.md#batch-game) · [独立位查询](docs/CUBE-DEPTH.md#hosts) |
| 均匀超图 | [诱导超边度 ≥2 为 P 完全](docs/UNIFORM.md#core) · [跨阶隔离](docs/RANK-ISOLATION.md#host) · [单向锚点](docs/QUOTA-FLOW.md#rank) · [批次判定](docs/TRACE-BUDGET.md#cost) · [固定预算](docs/MENU-SHIFT.md#weight) · [核层森林](docs/CORE-FOREST.md#image) · [自适应恢复 PSPACE 完全](docs/CHAIN-DEPTH.md#result) | [仅新生一个超团时的零变下界](docs/UNIFORM.md#time) · [各阶新增量](docs/RANK-ISOLATION.md#profile) · [路径下界](docs/PATH-MATRIX.md#core) · [同邻点门槛](docs/CORE-CHANNELS.md#ports) · [单向锚点](docs/QUOTA-FLOW.md#rank) · [同色分批冻结](docs/CONTACT-FILTERS.md#sparse) · [全阶冻结](docs/RIDGE-STREAM.md#freeze) · [三新生冻结](docs/FORK.md#lift) · [冻结例](docs/SECTIONS.md#ice) · [冻结宿主](docs/COUPLES.md#ice) · [冻结奇偶](docs/WINDOWS.md#cone) · [联合困难性下的核冻结](docs/BLEND.md#freeze) · [各阶冻结](docs/RANK-SWITCH.md#freeze) · [核冻结与线性间隙](docs/QUIET.md#freeze) · [五阶同时冻结](docs/FIVE.md#freeze) · [统一秩分界](docs/SIX.md#result) · [失效门槛](docs/FAN.md#result) · [交叠预算](docs/TRACE-BUDGET.md#degree) · [选层](docs/PROBE-COVER.md#packets) · [精确恢复](docs/EXACT-PROBES.md#scalar) · [插入与删除](docs/CORE-FOREST.md#cuts) | [P 障碍](docs/UNIFORM.md#results) · [单步判定](docs/CORE-CHANNELS.md#one) · [单向锚点](docs/QUOTA-FLOW.md#rank) · [支撑奇偶](docs/WINDOWS.md#parallel) · [限轮查询](docs/BATCH-GAME.md#scalar) · [四路实现](docs/MENU-SHIFT.md#four) · [标量限轮](docs/CORE-FOREST.md#result) | [Lean](Lean/Peeling/GateFamily.lean) · [电路问题][cvp] · [交集形状归属](docs/PRIORITY.md#contact-filters) · [预装计费归属](docs/PRIORITY.md#ridge-stream) · [历史容量归属](docs/PRIORITY.md#fork) · [共现归属](docs/PRIORITY.md#sections) · [激活归属](docs/PRIORITY.md#couples) · [诱导测试归属](docs/PRIORITY.md#windows) · [联合支撑](docs/PRIORITY.md#blend) · [秩分界](docs/PRIORITY.md#rank-switch) · [全局间隙](docs/PRIORITY.md#quiet) · [三条晋升](docs/PRIORITY.md#five) · [六阶核查](docs/PRIORITY.md#six) · [极大面失效](docs/PRIORITY.md#fan) · [输入模式](docs/PRIORITY.md#trace-budget) · [选层](docs/PRIORITY.md#probe-cover) · [精确恢复](docs/PRIORITY.md#exact-probes) · [限轮查询](docs/PRIORITY.md#batch-game) · [四路实现](docs/PRIORITY.md#menu-shift) · [森林](docs/PRIORITY.md#core-forest) · [阈值](docs/PRIORITY.md#chain-depth) · [独立位查询](docs/CUBE-DEPTH.md#hosts) |

<a name="truss"></a>

## 2. 边支撑 Truss

在带指定角色的三角形与蝴蝶中，[一条记录可同时支撑两端](docs/PORT-STATES.md#transfer)。

一条边存活需要足够多的完整局部结构，参与支撑的其他边也必须存活。表中直接用支撑数作阈值。例如三角形支撑 3 对应加二惯例中的 5-Truss。

[七类批次模型](docs/CAUSES.md#models) · [小证书判定](docs/CAUSES.md#peeling) · [在线代价](docs/CAUSES.md#online)

| 图型 | 静态成员判定 | 动态维护 | 并行 | Lean 与文献 |
|---|---|---|---|---|
| 无向 | [支撑 ≥2 为 P 完全](docs/HUBS.md#hard) · [按键支撑 ≥3](docs/TAGGED.md#hard) · [标签支撑二](docs/TAG-CHANNELS.md#result) · [带类型支撑二](docs/PAIR-CLASSES.md#result) · [带类型配额](docs/ROLE-PRODUCT.md#circuit) · [重叠角色](docs/COVER-FAMILY.md#probe) · [总配额](docs/TOTAL-QUOTA.md#result) · [两道门槛](docs/PEER-LAYERS.md#result) · [端口三角形](docs/QUOTA-FLOW.md#ports) · [共存边归约](docs/CHAIN-DEPTH.md#host) | [全部层号零变下界与低参数算法](docs/HUB-ONLINE.md#table) · [早期构造](docs/ONLINE.md#two) · [同键替代下的索引](docs/TAGGED.md#online) · [同邻点分界](docs/CLONES.md#cone) · [同邻点在线界](docs/TWIN-STREAM.md#matrix) · [路径下界](docs/PATH-MATRIX.md#peel) · [逐项判据](docs/TAG-CHANNELS.md#copy) · [带类型更新与同邻](docs/PAIR-CLASSES.md#matrix) · [只添第二种类型](docs/FROZEN-PRODUCT.md#result) · [点对翻倍](docs/EVENT-PRODUCT.md#local) · [加权邻域回退](docs/EVENT-INDEX.md#trace) · [带类型配额](docs/ROLE-PRODUCT.md#online) · [重叠角色](docs/COVER-FAMILY.md#online) · [总配额](docs/TOTAL-QUOTA.md#upper) · [两道门槛](docs/PEER-LAYERS.md#matrix) · [端口三角形](docs/QUOTA-FLOW.md#online) · [树实例支撑二](docs/TREE-PROBES.md#graph) · [新记录层号](docs/RIDGE-STREAM.md#result) · [三新生冻结](docs/FORK.md#freeze) · [冻结奇偶](docs/WINDOWS.md#cone) · [单路变化](docs/STAR-PAIR.md#online) · [输入边数](docs/HIGH-CORE.md#result) · [路径下界](docs/HIGH-CORE.md#time) · [交叠预算](docs/TRACE-BUDGET.md#result) · [选层](docs/PROBE-COVER.md#support) · [精确恢复](docs/EXACT-PROBES.md#support) · [同图保持](docs/CORE-FOREST.md#lift) | [支撑 2 的 L 与 P 分界](docs/HUBS.md#boundary) · [有替代和旧表时 AC⁰](docs/TAGGED.md#read) · [一个同邻点，支撑二给表全局 L 完全](docs/TWIN-STREAM.md#low) · [指定查询 P 完全](docs/TAG-CHANNELS.md#remote) · [多记录局部核](docs/TIME-KEYS.md#link) · [带类型接收者](docs/ROOTED.md#reduce) · [带类型配额](docs/ROLE-PRODUCT.md#switch) · [重叠角色](docs/COVER-FAMILY.md#matching) · [总配额](docs/TOTAL-QUOTA.md#event) · [两道门槛](docs/PEER-LAYERS.md#parallel) · [端口三角形](docs/QUOTA-FLOW.md#result) · [单新生读出](docs/RIDGE-STREAM.md#read) · [支撑奇偶](docs/WINDOWS.md#parallel) · [批次选择](docs/STAR-PAIR.md#patterns) · [限轮查询](docs/BATCH-GAME.md#support) · [逐轮投影](docs/CORE-FOREST.md#lift) | [Lean](Lean/Peeling/ThreeHub.lean) · [支撑 3](docs/MATRIX.md#triangle) · [Lean](Lean/Online/TwoBirthOnline.lean) · [命题 4][cf] · [Lean 查表](Lean/Incidence/TagLookup.lean) · [归属](docs/PRIORITY.md#quota-flow) · [树查询归属](docs/PRIORITY.md#tree-probes) · [预装计费归属](docs/PRIORITY.md#ridge-stream) · [历史容量归属](docs/PRIORITY.md#fork) · [诱导测试归属](docs/PRIORITY.md#windows) · [共中心插入](docs/PRIORITY.md#star-pair) · [共用边](docs/PRIORITY.md#high-core) · [输入模式](docs/PRIORITY.md#trace-budget) · [选层](docs/PRIORITY.md#probe-cover) · [精确恢复](docs/PRIORITY.md#exact-probes) · [限轮查询](docs/PRIORITY.md#batch-game) · [森林](docs/PRIORITY.md#core-forest) · [阈值](docs/PRIORITY.md#chain-depth) · [独立位查询](docs/CUBE-DEPTH.md#hosts) |
| 有向 | [所有固定正阈值对 P 完全](docs/HUB-TRANSFER.md#directed) · [角色门电路](docs/ROLE-CONE.md#gates) · [时序环流](docs/TIME-KEYS.md#roles) | [单弧零变下界](docs/HUB-TRANSFER.md#directed) · [七层构造](ATLAS.md#oriented) · [单弧与旧表](docs/CLONES.md#flow) · [同邻点在线界](docs/TWIN-STREAM.md#transfer) · [路径下界](docs/PATH-MATRIX.md#peel) · [任意正配额](docs/ROLE-CONE.md#online) · [时序保护块](docs/TIME-KEYS.md#online) · [弧预算](docs/ARC-BUDGET.md#support) · [选层](docs/PROBE-COVER.md#support) · [精确恢复](docs/EXACT-PROBES.md#support) | [从 (1,1) 起有 P 障碍](docs/HUB-TRANSFER.md#directed) · [全部阈值对](docs/PINS.md#directed) · [任意正配额与旧表](docs/ROLE-CONE.md#table) · [批次判定](docs/ARC-BUDGET.md#cost) · [限轮查询](docs/BATCH-GAME.md#support) | [Lean](Lean/Peeling/HubOrientation.lean) · [早期提升](Lean/Directed/Layers.lean) · [D-Truss 模型][directed] · [弧预算](docs/PRIORITY.md#arc-budget) · [选层](docs/PRIORITY.md#probe-cover) · [精确恢复](docs/PRIORITY.md#exact-probes) · [限轮查询](docs/PRIORITY.md#batch-game) · [独立位查询](docs/CUBE-DEPTH.md#hosts) |
| 二部 | [蝴蝶 1 在 AC⁰](docs/BIPARTITE.md#one) · [≥2 为 P 完全](docs/BIPARTITE.md#ladder) · [指定角](docs/QUOTA-FLOW.md#ports) | [零变下界](docs/BIPARTITE.md#switch) · [一个新生解](docs/COLOR.md#rectangles) · [第 2 层完整维护](docs/BISTREAM.md) · [最坏单步分界](docs/BITRUSS-PEAK.md#result) · [蝴蝶替换](docs/CLONES.md#models) · [同邻点在线界](docs/TWIN-STREAM.md#wing) · [路径下界](docs/PATH-MATRIX.md#peel) · [指定角](docs/QUOTA-FLOW.md#lower) · [层号冻结矩阵](docs/SPARSE-STREAM.md#hosts) · [原始蝴蝶奇偶](docs/WINDOWS.md#scope) · [逐位一条](docs/SINGLE-INPUT.md#wing) · [选层](docs/PROBE-COVER.md#support) · [精确恢复](docs/EXACT-PROBES.md#support) | [1 在 AC⁰](docs/BIPARTITE.md#one) · [≥2 有 P 障碍](docs/BIPARTITE.md#ladder) · [两种查询](docs/PINS.md#wing) · [指定角](docs/QUOTA-FLOW.md#result) · [限轮查询](docs/BATCH-GAME.md#support) · [新边三与四的分界](docs/BIPARTITE.md#feedback-read) | [Lean](Lean/Bipartite/BiTerminal.lean) · [OMv][omv] · [归属](docs/PRIORITY.md#quota-flow) · [历史界归属](docs/PRIORITY.md#sparse-stream) · [诱导测试归属](docs/PRIORITY.md#windows) · [联合读数](docs/PRIORITY.md#single-input) · [选层](docs/PRIORITY.md#probe-cover) · [精确恢复](docs/PRIORITY.md#exact-probes) · [限轮查询](docs/PRIORITY.md#batch-game) · [独立位查询](docs/CUBE-DEPTH.md#hosts) · [支撑二查新](docs/PRIORITY.md#bitruss-peak) |
| 多部 | [任意阶差与正配额](docs/QUOTA.md#result) · [任意阶差全 1](docs/GAP.md#result) · [高阶对象](docs/PART-LINK.md#result) · [四部及以上任意正向量 P 完全](docs/PART-BUDGET.md#result) · [单团](docs/ONE-BIRTH.md#static) · [四部图](docs/ROLE-PRODUCT.md#lift) · [四部迁移](docs/COVER-FAMILY.md#scope) · [四部开关](docs/TOTAL-QUOTA.md#online) · [三部构造](docs/PEER-LAYERS.md#family) · [带类型辐条](docs/MUTUAL.md#result) | [配额下界](docs/QUOTA.md#cost) · [高阶流](docs/PART-LINK.md#cost) · [完整正标签零变下界](docs/PART-BUDGET.md#cost) · [单团算法](docs/ONE-BIRTH.md#online) · [三部变化位 O(√N)](docs/POSITIVE.md#flag) · [同邻点在线界](docs/TWIN-STREAM.md#transfer) · [路径下界](docs/PATH-MATRIX.md#peel) · [四部图](docs/ROLE-PRODUCT.md#lift) · [三部构造](docs/PEER-LAYERS.md#matrix) · [共同门槛](docs/MUTUAL.md#online) · [联合计数](docs/THREE-PROFILES.md#support) · [选层](docs/PROBE-COVER.md#cone) · [精确恢复](docs/EXACT-PROBES.md#parts) | [旧表判据](docs/PART-LINK.md#test) · [单团 AC⁰ 与 P 完全分界](docs/ONE-BIRTH.md#classification) · [多团给完整旧表](docs/PART-BUDGET.md#table) · [三部变化位在 AC⁰](docs/POSITIVE.md) · [四部图](docs/ROLE-PRODUCT.md#lift) · [三部构造](docs/PEER-LAYERS.md#parallel) · [独立环数](docs/MUTUAL.md#gates) · [批次判定](docs/THREE-PROFILES.md#cost) · [限轮查询](docs/BATCH-GAME.md#parts) | [Lean](Lean/Multipartite/PartFaces.lean) · [早期构造](docs/POSITIVE.md#truss) · [Lean](Lean/Multipartite/PartCone.lean) · [电路问题][cvp] · [归属](docs/PRIORITY.md#mutual) · [联合计数](docs/PRIORITY.md#three-profiles) · [选层](docs/PRIORITY.md#probe-cover) · [精确恢复](docs/PRIORITY.md#exact-probes) · [限轮查询](docs/PRIORITY.md#batch-game) · [独立位查询](docs/CUBE-DEPTH.md#hosts) |
| 时序 | [半径 ≥2、支撑 ≥2 为 P 完全](docs/TEMPORAL.md#truss) · [单位速率滑窗](docs/SLIDE.md#result) · [一般类型规则](docs/TIME-KEYS.md#matrix) · [每对一个日期，选择性支撑](docs/ROOTED.md#result) · [同窗事件成员](docs/EVENT-PRODUCT.md#parallel) · [双日期](docs/ROLE-PRODUCT.md#result) · [三日期](docs/COVER-FAMILY.md#matching) · [日期类型](docs/TOTAL-QUOTA.md#result) · [固定日期表](docs/PEER-LAYERS.md#result) · [全层时间](docs/INTERVAL-PEEL.md#events) | [全半径零变下界](docs/TEMPORAL.md#time) · [改时与过期](docs/EXCHANGE.md#cost) · [固定半径 O(1)](docs/SLIDE.md#queue) · [增长半径下界](docs/SLIDE.md#cost) · [批量改动](docs/CLONES.md#read) · [同邻点在线界](docs/TWIN-STREAM.md#transfer) · [路径下界](docs/PATH-MATRIX.md#peel) · [一次新生的无条件下界](docs/TIME-KEYS.md#online) · [有限日期、不同第三点](docs/FROZEN-PRODUCT.md#grid) · [完整事件三元组](docs/EVENT-PRODUCT.md#result) · [重数门槛](docs/EVENT-INDEX.md#result) · [双日期](docs/ROLE-PRODUCT.md#online) · [三日期](docs/COVER-FAMILY.md#online) · [日期类型](docs/TOTAL-QUOTA.md#cap) · [固定日期表](docs/PEER-LAYERS.md#cost) · [输入边数](docs/HIGH-CORE.md#result) · [路径下界](docs/HIGH-CORE.md#time) · [逐位一条](docs/SINGLE-INPUT.md#time) · [选层](docs/PROBE-COVER.md#support) · [精确恢复](docs/EXACT-PROBES.md#support) · [半径与速率](docs/WINDOW-FOLD.md#cost) | [P 障碍](docs/TEMPORAL.md#truss) · [单位速率、固定半径 NC¹](docs/SLIDE.md#band) · [旧表与跨度分界](docs/TIME-KEYS.md#clock) · [有限日期与选择性支撑](docs/PAIR-CLASSES.md#walk) · [全局与指定晋升](docs/EVENT-PRODUCT.md#parallel) · [重复事件电路](docs/EVENT-INDEX.md#lower) · [双日期](docs/ROLE-PRODUCT.md#result) · [三日期](docs/COVER-FAMILY.md#star) · [日期类型](docs/TOTAL-QUOTA.md#point) · [固定日期表](docs/PEER-LAYERS.md#graph) · [限轮查询](docs/BATCH-GAME.md#support) · [多槽时钟](docs/WINDOW-FOLD.md#upper) | [Lean](Lean/Temporal/TimeTiles.lean) · [事件模型][events] · [共用边](docs/PRIORITY.md#high-core) · [联合读数](docs/PRIORITY.md#single-input) · [选层](docs/PRIORITY.md#probe-cover) · [精确恢复](docs/PRIORITY.md#exact-probes) · [限轮查询](docs/PRIORITY.md#batch-game) · [独立位查询](docs/CUBE-DEPTH.md#hosts) · [速率查新](docs/PRIORITY.md#window-fold) · [区间查新](docs/PRIORITY.md#interval-peel) |
| 符号 | [平衡三角形支撑 ≥2 为 P 完全](docs/HUB-TRANSFER.md#other) · [双奇偶 P 完全](docs/TIME-KEYS.md#roles) · [二色接收规则](docs/ROOTED.md#result) · [同对双符号](docs/ROLE-PRODUCT.md#circuit) · [同对双符号](docs/TOTAL-QUOTA.md#result) | [零变下界](docs/HUB-TRANSFER.md#other) · [单边改号](docs/RESIGN.md#three) · [等计数改号](docs/EXCHANGE.md#signed) · [批量改号](docs/BATCH-CAP.md#result) · [同邻点在线界](docs/TWIN-STREAM.md#transfer) · [路径下界](docs/PATH-MATRIX.md#peel) · [同邻判据](docs/TIME-KEYS.md#matrix) · [单团与旧表](docs/ROOTED.md#pin) · [每对至多两种类型](docs/FROZEN-PRODUCT.md#switch) · [同对双符号](docs/ROLE-PRODUCT.md#online) · [同对双符号](docs/TOTAL-QUOTA.md#online) · [逐位一条](docs/SINGLE-INPUT.md#signed) · [选层](docs/PROBE-COVER.md#support) · [精确恢复](docs/EXACT-PROBES.md#support) | [P 障碍](docs/HUB-TRANSFER.md#other) · [旧表判据](docs/EXCHANGE.md#test) · [批量 AC⁰](docs/BATCH-CAP.md#upper) · [同一对允许双符号](docs/TIME-KEYS.md#clock) · [二色规则的支撑二](docs/PAIR-CLASSES.md#result) · [同对双符号](docs/ROLE-PRODUCT.md#xor) · [同对双符号](docs/TOTAL-QUOTA.md#event) · [限轮查询](docs/BATCH-GAME.md#support) | [Lean](Lean/Signed/SignCover.lean) · [出发问题][cf] · [联合读数](docs/PRIORITY.md#single-input) · [选层](docs/PRIORITY.md#probe-cover) · [精确恢复](docs/PRIORITY.md#exact-probes) · [限轮查询](docs/PRIORITY.md#batch-game) · [独立位查询](docs/CUBE-DEPTH.md#hosts) |
| 均匀超图 | [单纯形](docs/UNIFORM.md#simplex)与[交集三角形](docs/UNIFORM.md#intersection)在支撑 ≥2 时均 P 完全 · [按键支撑 ≥3](docs/TAGGED.md#hard) · [任意固定阶差](docs/FROZEN-RANK.md#peel) · [支撑二起点](docs/TAG-CHANNELS.md#higher) · [单位配额全部接收规则](docs/ROOTED.md#result) · [带类型单纯形](docs/ROLE-PRODUCT.md#lift) · [单探针](docs/COVER-FAMILY.md#scope) · [配额升秩](docs/TOTAL-QUOTA.md#online) · [锚点编码](docs/PEER-LAYERS.md#cost) · [精确形状](docs/CONTACT-FILTERS.md#hard) · [联合门槛一 P 完全](docs/BLEND.md#result) · [单位门槛](docs/RANK-SWITCH.md#result) · [三面端口](docs/QUIET.md#contact) · [五阶指定](docs/FIVE.md#cost) · [六阶补全](docs/SIX.md#cost) · [双面构造](docs/FAN.md#gate) · [批次判定](docs/TRACE-BUDGET.md#cost) | [仅新生两个或一个超团时的零变下界](docs/UNIFORM.md#time) · [各阶新增量](docs/RANK-ISOLATION.md#profile) · [同键替代下的索引](docs/TAGGED.md#online) · [副本数](docs/CLONES.md#models) · [同邻点在线界](docs/TWIN-STREAM.md#star) · [路径下界](docs/PATH-MATRIX.md#peel) · [成员门槛](docs/FROZEN-RANK.md#peel) · [去重键下界](docs/TAG-CHANNELS.md#stream) · [带类型记录更新](docs/ROOTED.md#time) · [各阶重复记录](docs/PAIR-CLASSES.md#matrix) · [带类型单纯形](docs/ROLE-PRODUCT.md#lift) · [锚点编码](docs/PEER-LAYERS.md#cost) · [联合冻结](docs/CONTACT-FILTERS.md#result) · [分项晋升](docs/CONTACT-FILTERS.md#hard) · [新记录层号](docs/RIDGE-STREAM.md#result) · [三新生冻结](docs/FORK.md#lift) · [原始支撑与新生](docs/SECTIONS.md#switch) · [原始度数](docs/COUPLES.md#degree) · [冻结宿主](docs/COUPLES.md#ice) · [冻结奇偶](docs/WINDOWS.md#cone) · [剥离前原始计数](docs/TENSOR-BATCH.md#result) · [三四阶冻结](docs/BLEND.md#unit) · [联合 OMv](docs/BLEND.md#cost) · [五阶首次晋升](docs/RANK-SWITCH.md#five) · [固定目标](docs/RANK-SWITCH.md#cost) · [全局 OMv](docs/QUIET.md#cost) · [二条与三条](docs/FIVE.md#cost) · [统一秩分界](docs/SIX.md#result) · [失效门槛](docs/FAN.md#result) · [交叠预算](docs/TRACE-BUDGET.md#simplex) · [选层](docs/PROBE-COVER.md#support) · [精确恢复](docs/EXACT-PROBES.md#support) | [均有 P 障碍](docs/UNIFORM.md#results) · [有替代和旧表时 AC⁰](docs/TAGGED.md#read) · [交集分界](docs/PINS.md#intersection) · [给旧表时的分界](docs/FROZEN-RANK.md#peel) · [任意阶差带标签](docs/TAG-CHANNELS.md#anchor) · [可达性与电路](docs/ROOTED.md#hard) · [带类型单纯形](docs/ROLE-PRODUCT.md#lift) · [锚点编码](docs/PEER-LAYERS.md#cost) · [形状隔离](docs/CONTACT-FILTERS.md#hard) · [单新生读出](docs/RIDGE-STREAM.md#read) · [支撑奇偶](docs/WINDOWS.md#parallel) · [联合电路](docs/BLEND.md#cost) · [冻结开关](docs/RANK-SWITCH.md#cost) · [零与线性](docs/QUIET.md#cost) · [全局与指定](docs/FIVE.md#rule) · [全局困难性](docs/SIX.md#cost) · [四个失效](docs/FAN.md#rule) · [限轮查询](docs/BATCH-GAME.md#support) · [四路实现](docs/MENU-SHIFT.md#contact) | [Lean](Lean/Hypergraph/RankLift.lean) · [交集模型][hyper] · [Lean 查表](Lean/Incidence/TagLookup.lean) · [交集形状归属](docs/PRIORITY.md#contact-filters) · [预装计费归属](docs/PRIORITY.md#ridge-stream) · [历史容量归属](docs/PRIORITY.md#fork) · [共现归属](docs/PRIORITY.md#sections) · [激活归属](docs/PRIORITY.md#couples) · [诱导测试归属](docs/PRIORITY.md#windows) · [分批算法归属](docs/PRIORITY.md#tensor-batch) · [联合支撑](docs/PRIORITY.md#blend) · [秩分界](docs/PRIORITY.md#rank-switch) · [全局间隙](docs/PRIORITY.md#quiet) · [三条晋升](docs/PRIORITY.md#five) · [六阶核查](docs/PRIORITY.md#six) · [极大面失效](docs/PRIORITY.md#fan) · [输入模式](docs/PRIORITY.md#trace-budget) · [选层](docs/PRIORITY.md#probe-cover) · [精确恢复](docs/PRIORITY.md#exact-probes) · [限轮查询](docs/PRIORITY.md#batch-game) · [四路实现](docs/PRIORITY.md#menu-shift) · [独立位查询](docs/CUBE-DEPTH.md#hosts) |

**同一结构，任务不同，分界也不同。** 每步至多新生三个闭合二部团且无失效时，[支撑 2 的全部成员位](docs/BISTREAM.md)可在 O(1) 时间查询，在所有合法序列上可用摊还 $O(N^{35/72}\log N)$ 时间维护。[最坏时间](docs/BITRUSS-PEAK.md#lower)三次新生已有条件障碍。对于摊还时间，[四次新生](docs/BIPARTITE.md#switch)已足以触发条件平方根下界。如果问的是**任意层号**有无变化，两次新生就够了。见[参考实现](scripts/bitruss_stream.py)。

<a name="clique"></a>

## 3. 团 Clique

所有根类型均可用[固定大小的多部团表示](docs/PORT-STATES.md#clique)，当且仅当端口状态图无环。

静态列问是否存在达到目标大小的团，大小是输入的一部分。并行列固定目标大小。动态列分别标出小结构存在性和[极大解新生预算](#links)的证据。

[七类批次模型](docs/CAUSES.md#models) · [小证书判定](docs/CAUSES.md#oracle) · [在线代价](docs/CAUSES.md#online)

| 图型 | 静态存在性 | 动态存在与计数 | 并行存在性 | 归约起点与相关工作 |
|---|---|---|---|---|
| 无向 | [团 NP 完全](ATLAS.md#clique-transfer) · [固定预算](docs/MENU-SHIFT.md#weight) · [自适应恢复 PSPACE 完全](docs/CHAIN-DEPTH.md#result) | [三角形](ATLAS.md#clique-transfer) · [全冻结计数](docs/CLONES.md#facets) · [全冻结下的新生数比较](docs/TWIN-STREAM.md#birth) · [新生预算](docs/LINK-INDEX.md#peel) · [冻结分界](docs/FROZEN-FLAG.md#result) · [多阶冻结](docs/FROZEN-ORDER.md#result) · [无条件分界](docs/PATH-PEEL.md#result) · [路径下界](docs/PATH-MATRIX.md#birth) · [选择性支撑与两个新团](docs/ROOTED.md#budget) · [无类型团族完全冻结](docs/PAIR-CLASSES.md#frozen) · [在线冻结团族](docs/FROZEN-PRODUCT.md#cost) · [单新生与局部计数](docs/TREE-PROBES.md#rows) · [局部净增指数](docs/FACET-ROWS.md#cost) · [有界编辑度](docs/SPARSE-STREAM.md#index) · [在线长度](docs/RIDGE-STREAM.md#models) · [第三个新解](docs/FORK.md#scope) · [激活归约范围](docs/COUPLES.md#scope) · [计数恢复标识](docs/WINDOWS.md#scope) · [冻结奇偶](docs/WINDOWS.md#cone) · [单路变化](docs/STAR-PAIR.md#online) · [输入边数](docs/HIGH-CORE.md#result) · [路径下界](docs/HIGH-CORE.md#time) · [交叠预算](docs/TRACE-BUDGET.md#result) · [核层报警](docs/PROBE-COVER.md#alarm) · [精确恢复](docs/EXACT-PROBES.md#support) · [同图保持](docs/CORE-FOREST.md#lift) | [固定大小在 AC⁰](ATLAS.md#fixed-size) · [离线增量](docs/SPARSE-STREAM.md#trade) · [单新生读出](docs/RIDGE-STREAM.md#read) · [链接重建](docs/SECTIONS.md#scope) · [支撑奇偶](docs/WINDOWS.md#parallel) · [批次选择](docs/STAR-PAIR.md#patterns) · [限轮查询](docs/BATCH-GAME.md#support) · [标量限轮](docs/CORE-FOREST.md#result) | [Karp][karp] · [动态维护][mc] · [树查询归属](docs/PRIORITY.md#tree-probes) · [参与数归属](docs/PRIORITY.md#facet-rows) · [历史界归属](docs/PRIORITY.md#sparse-stream) · [预装计费归属](docs/PRIORITY.md#ridge-stream) · [历史容量归属](docs/PRIORITY.md#fork) · [诱导测试归属](docs/PRIORITY.md#windows) · [共中心插入](docs/PRIORITY.md#star-pair) · [共用边](docs/PRIORITY.md#high-core) · [输入模式](docs/PRIORITY.md#trace-budget) · [核层报警](docs/PRIORITY.md#probe-cover) · [精确恢复](docs/PRIORITY.md#exact-probes) · [限轮查询](docs/PRIORITY.md#batch-game) · [固定预算](docs/PRIORITY.md#menu-shift) · [森林](docs/PRIORITY.md#core-forest) · [阈值](docs/PRIORITY.md#chain-depth) · [独立位查询](docs/CUBE-DEPTH.md#hosts) |
| 有向 | [双向团、诱导传递锦标赛均 NP 完全](ATLAS.md#clique-transfer) · [固定预算](docs/MENU-SHIFT.md#weight) | [三点](ATLAS.md#clique-transfer) · [新生预算](docs/LINK-INDEX.md#models) · [双向投影](docs/FROZEN-FLAG.md#models) · [高阶](docs/FROZEN-ORDER.md#models) · [全阶下界范围](docs/PATH-PEEL.md#scope) · [路径下界](docs/PATH-MATRIX.md#birth) · [双向投影净增](docs/FACET-ROWS.md#models) · [有界编辑度](docs/SPARSE-STREAM.md#index) · [在线长度](docs/RIDGE-STREAM.md#models) · [第三个新解](docs/FORK.md#scope) · [激活归约范围](docs/COUPLES.md#scope) · [计数恢复标识](docs/WINDOWS.md#scope) · [弧预算](docs/ARC-BUDGET.md#tests) · [精确恢复](docs/EXACT-PROBES.md#degree) | [固定大小在 AC⁰](ATLAS.md#fixed-size) · [离线增量](docs/SPARSE-STREAM.md#trade) · [单新生读出](docs/RIDGE-STREAM.md#read) · [链接重建](docs/SECTIONS.md#scope) · [批次判定](docs/ARC-BUDGET.md#cost) · [限轮查询](docs/BATCH-GAME.md#degree) · [单记录查询](docs/MENU-SHIFT.md#degree) | [Karp][karp] · [枚举](docs/ENUMERATION.md#delay) · [参与数归属](docs/PRIORITY.md#facet-rows) · [历史界归属](docs/PRIORITY.md#sparse-stream) · [预装计费归属](docs/PRIORITY.md#ridge-stream) · [历史容量归属](docs/PRIORITY.md#fork) · [诱导测试归属](docs/PRIORITY.md#windows) · [弧预算](docs/PRIORITY.md#arc-budget) · [精确恢复](docs/PRIORITY.md#exact-probes) · [限轮查询](docs/PRIORITY.md#batch-game) · [单记录查询](docs/PRIORITY.md#menu-shift) · [独立位查询](docs/CUBE-DEPTH.md#hosts) |
| 二部 | [(p,q) 二部团 NP 完全](ATLAS.md#biclique) | [四圈](ATLAS.md#biclique) · [新生预算](docs/LINK-INDEX.md#rectangle) · [路径下界](docs/PATH-MATRIX.md#birth) · [两新生与同岸失效](docs/FACET-ROWS.md#rectangle) · [局部读写界](docs/SPARSE-STREAM.md#result) · [增否判定](docs/RIDGE-STREAM.md#models) · [双解标识](docs/FORK.md#scope) · [激活归约范围](docs/COUPLES.md#scope) · [计数恢复标识](docs/WINDOWS.md#scope) · [逐位一条](docs/SINGLE-INPUT.md#selector) · [精确恢复](docs/EXACT-PROBES.md#support) | [固定双岸大小在 AC⁰](ATLAS.md#fixed-size) · [离线增量](docs/SPARSE-STREAM.md#trade) · [链接重建](docs/SECTIONS.md#scope) · [限轮查询](docs/BATCH-GAME.md#support) | [平衡二部团][bi] · [动态维护][mb] · [参与数归属](docs/PRIORITY.md#facet-rows) · [历史界归属](docs/PRIORITY.md#sparse-stream) · [预装计费归属](docs/PRIORITY.md#ridge-stream) · [历史容量归属](docs/PRIORITY.md#fork) · [诱导测试归属](docs/PRIORITY.md#windows) · [联合读数](docs/PRIORITY.md#single-input) · [精确恢复](docs/PRIORITY.md#exact-probes) · [限轮查询](docs/PRIORITY.md#batch-game) · [独立位查询](docs/CUBE-DEPTH.md#hosts) |
| 多部 | [部数可变时 NP 完全](ATLAS.md#clique-transfer) · [全类型团参与](docs/MUTUAL.md#result) | [三部三角形](ATLAS.md#clique-transfer) · [全冻结下的新生数比较](docs/TWIN-STREAM.md#birth) · [新生预算](docs/LINK-INDEX.md#height) · [冻结下界](docs/FROZEN-FLAG.md#lower) · [部数可变](docs/FROZEN-ORDER.md#models) · [全阶下界范围](docs/PATH-PEEL.md#scope) · [路径下界](docs/PATH-MATRIX.md#birth) · [共同门槛](docs/MUTUAL.md#online) · [可变部数与局部计数](docs/FACET-ROWS.md#models) · [有界编辑度](docs/SPARSE-STREAM.md#index) · [在线长度](docs/RIDGE-STREAM.md#models) · [第三个新解](docs/FORK.md#scope) · [激活归约范围](docs/COUPLES.md#scope) · [计数恢复标识](docs/WINDOWS.md#scope) · [联合计数](docs/THREE-PROFILES.md#choices) · [精确恢复](docs/EXACT-PROBES.md#parts) | [固定大小在 AC⁰](ATLAS.md#fixed-size) · [冻结分离](docs/MUTUAL.md#gap) · [离线增量](docs/SPARSE-STREAM.md#trade) · [单新生读出](docs/RIDGE-STREAM.md#read) · [链接重建](docs/SECTIONS.md#scope) · [批次判定](docs/THREE-PROFILES.md#cost) · [限轮查询](docs/BATCH-GAME.md#parts) | [Karp][karp] · [归属](docs/PRIORITY.md#mutual) · [参与数归属](docs/PRIORITY.md#facet-rows) · [历史界归属](docs/PRIORITY.md#sparse-stream) · [预装计费归属](docs/PRIORITY.md#ridge-stream) · [历史容量归属](docs/PRIORITY.md#fork) · [诱导测试归属](docs/PRIORITY.md#windows) · [联合计数](docs/PRIORITY.md#three-profiles) · [精确恢复](docs/PRIORITY.md#exact-probes) · [限轮查询](docs/PRIORITY.md#batch-game) · [独立位查询](docs/CUBE-DEPTH.md#hosts) |
| 时序 | [指定交图](ATLAS.md#intersection)与[每窗频次区间团](docs/TEMPORAL.md#clique)均 NP 完全 · [固定预算](docs/MENU-SHIFT.md#weight) | [三角形](ATLAS.md#clique-transfer) · [新生预算](docs/LINK-INDEX.md#models) · [窗口投影](docs/FROZEN-FLAG.md#models) · [高阶](docs/FROZEN-ORDER.md#models) · [全阶下界范围](docs/PATH-PEEL.md#scope) · [路径下界](docs/PATH-MATRIX.md#birth) · [一次新生与剥离下界](docs/TIME-KEYS.md#online) · [单时刻局部计数](docs/FACET-ROWS.md#models) · [有界编辑度](docs/SPARSE-STREAM.md#index) · [在线长度](docs/RIDGE-STREAM.md#models) · [第三个新解](docs/FORK.md#scope) · [激活归约范围](docs/COUPLES.md#scope) · [计数恢复标识](docs/WINDOWS.md#scope) · [输入边数](docs/HIGH-CORE.md#result) · [路径下界](docs/HIGH-CORE.md#time) · [逐位一条](docs/SINGLE-INPUT.md#time) · [精确恢复](docs/EXACT-PROBES.md#degree) · [聚合团冻结](docs/WINDOW-FOLD.md#result) | [固定大小与频次在 AC⁰](docs/TEMPORAL.md#clique) · [离线增量](docs/SPARSE-STREAM.md#trade) · [单新生读出](docs/RIDGE-STREAM.md#read) · [链接重建](docs/SECTIONS.md#scope) · [限轮查询](docs/BATCH-GAME.md#degree) · [单记录查询](docs/MENU-SHIFT.md#degree) | [Lean](Lean/Temporal/SpanDelta.lean) · [窗口模型][window] · [参与数归属](docs/PRIORITY.md#facet-rows) · [历史界归属](docs/PRIORITY.md#sparse-stream) · [预装计费归属](docs/PRIORITY.md#ridge-stream) · [历史容量归属](docs/PRIORITY.md#fork) · [诱导测试归属](docs/PRIORITY.md#windows) · [共用边](docs/PRIORITY.md#high-core) · [联合读数](docs/PRIORITY.md#single-input) · [精确恢复](docs/PRIORITY.md#exact-probes) · [限轮查询](docs/PRIORITY.md#batch-game) · [单记录查询](docs/PRIORITY.md#menu-shift) · [独立位查询](docs/CUBE-DEPTH.md#hosts) · [速率查新](docs/PRIORITY.md#window-fold) |
| 符号 | [平衡团 NP 完全](ATLAS.md#clique-transfer) | [平衡三角形](ATLAS.md#clique-transfer) · [新生预算](docs/LINK-INDEX.md#models) · [平衡团分界](docs/FROZEN-FLAG.md#models) · [高阶](docs/FROZEN-ORDER.md#models) · [全阶下界范围](docs/PATH-PEEL.md#scope) · [路径下界](docs/PATH-MATRIX.md#birth) · [双阵营净增](docs/FACET-ROWS.md#models) · [有界编辑度](docs/SPARSE-STREAM.md#index) · [在线长度](docs/RIDGE-STREAM.md#models) · [第三个新解](docs/FORK.md#scope) · [激活归约范围](docs/COUPLES.md#scope) · [计数恢复标识](docs/WINDOWS.md#scope) · [逐位一条](docs/SINGLE-INPUT.md#signed) · [精确恢复](docs/EXACT-PROBES.md#degree) | [固定大小在 AC⁰](ATLAS.md#fixed-size) · [离线增量](docs/SPARSE-STREAM.md#trade) · [单新生读出](docs/RIDGE-STREAM.md#read) · [链接重建](docs/SECTIONS.md#scope) · [限轮查询](docs/BATCH-GAME.md#degree) | [Lean](Lean/Signed/SignedMax.lean) · [Karp][karp] · [参与数归属](docs/PRIORITY.md#facet-rows) · [历史界归属](docs/PRIORITY.md#sparse-stream) · [预装计费归属](docs/PRIORITY.md#ridge-stream) · [历史容量归属](docs/PRIORITY.md#fork) · [诱导测试归属](docs/PRIORITY.md#windows) · [联合读数](docs/PRIORITY.md#single-input) · [精确恢复](docs/PRIORITY.md#exact-probes) · [限轮查询](docs/PRIORITY.md#batch-game) · [独立位查询](docs/CUBE-DEPTH.md#hosts) |
| 均匀超图 | [固定秩 r ≥ 3 时 NP 完全](ATLAS.md#hyperclique) · [固定图](docs/COUPLES.md#graph) · [兼容行](docs/TENSOR-BATCH.md#boxes) · [批次判定](docs/TRACE-BUDGET.md#cost) · [固定预算](docs/MENU-SHIFT.md#weight) · [自适应恢复 PSPACE 完全](docs/CHAIN-DEPTH.md#result) · [枚举指数](docs/FIBER-RANK.md#result) | [r+1 点](ATLAS.md#hyperclique) · [新生预算](docs/LINK-INDEX.md#rows) · [路径下界](docs/PATH-MATRIX.md#birth) · [冻结记录阶](docs/FROZEN-RANK.md#result) · [带类型晋升的新生下界](docs/ROOTED.md#budget) · [全阶冻结与局部净增](docs/FACET-ROWS.md#freeze) · [同时冻结交集支撑](docs/CONTACT-FILTERS.md#rows) · [有界编辑度](docs/SPARSE-STREAM.md#index) · [在线长度](docs/RIDGE-STREAM.md#models) · [第三个新解](docs/FORK.md#scope) · [原始支撑与新生](docs/SECTIONS.md#switch) · [激活归约范围](docs/COUPLES.md#scope) · [匹配条件](docs/COUPLES.md#filter) · [冻结宿主](docs/COUPLES.md#ice) · [计数恢复标识](docs/WINDOWS.md#scope) · [冻结奇偶](docs/WINDOWS.md#cone) · [第四个新解](docs/WINDOWS.md#single) · [三元新生 $O(N^{0.6635})$](docs/TENSOR-BATCH.md#result) · [联合困难性下的单新生](docs/BLEND.md#backup) · [单位门槛单新生](docs/RANK-SWITCH.md#switch) · [单新生线性间隙](docs/QUIET.md#site) · [五阶单新生](docs/FIVE.md#blocks) · [统一秩分界](docs/SIX.md#result) · [失效门槛](docs/FAN.md#result) · [交叠预算](docs/TRACE-BUDGET.md#layout) · [核层报警](docs/PROBE-COVER.md#alarm) · [精确恢复](docs/EXACT-PROBES.md#support) · [编辑度条件下界](docs/EDIT-GROWTH.md#transfer) · [单条插入枚举](docs/FIBER-RANK.md#transfer) · [混合批次枚举](docs/EDIT-OVERLAP.md#result) · [叠加图层](docs/MASKED-PAIRS.md#matching) | [固定大小在 AC⁰](ATLAS.md#fixed-size) · [单步新生判定](docs/KNOWN-GAP.md#static) · [离线增量](docs/SPARSE-STREAM.md#trade) · [单新生读出](docs/RIDGE-STREAM.md#read) · [链接重建](docs/SECTIONS.md#scope) · [前缀位](docs/COUPLES.md#graph) · [支撑奇偶](docs/WINDOWS.md#parallel) · [邻居位](docs/TENSOR-BATCH.md#scope) · [限轮查询](docs/BATCH-GAME.md#support) · [四路实现](docs/MENU-SHIFT.md#four) · [标量限轮](docs/CORE-FOREST.md#result) · [局部表容量](docs/EDIT-GROWTH.md#upper) · [预算工作量](docs/FIBER-RANK.md#dual) · [不同阶约束](docs/MASKED-PAIRS.md#parallel) | [Karp][karp] · [三重冻结](docs/UNIFORM-SEAL.md#exponential) · [参与数归属](docs/PRIORITY.md#facet-rows) · [交集形状归属](docs/PRIORITY.md#contact-filters) · [历史界归属](docs/PRIORITY.md#sparse-stream) · [预装计费归属](docs/PRIORITY.md#ridge-stream) · [历史容量归属](docs/PRIORITY.md#fork) · [共现归属](docs/PRIORITY.md#sections) · [激活归属](docs/PRIORITY.md#couples) · [诱导测试归属](docs/PRIORITY.md#windows) · [分批算法归属](docs/PRIORITY.md#tensor-batch) · [联合支撑](docs/PRIORITY.md#blend) · [秩分界](docs/PRIORITY.md#rank-switch) · [全局间隙](docs/PRIORITY.md#quiet) · [三条晋升](docs/PRIORITY.md#five) · [六阶核查](docs/PRIORITY.md#six) · [极大面失效](docs/PRIORITY.md#fan) · [输入模式](docs/PRIORITY.md#trace-budget) · [核层报警](docs/PRIORITY.md#probe-cover) · [精确恢复](docs/PRIORITY.md#exact-probes) · [限轮查询](docs/PRIORITY.md#batch-game) · [四路实现](docs/PRIORITY.md#menu-shift) · [森林](docs/PRIORITY.md#core-forest) · [阈值](docs/PRIORITY.md#chain-depth) · [独立位查询](docs/CUBE-DEPTH.md#hosts) · [编辑度查新](docs/PRIORITY.md#edit-growth) · [秩三查新](docs/PRIORITY.md#fiber-rank) · [重叠界查新](docs/PRIORITY.md#edit-overlap) · [匹配插入查新](docs/PRIORITY.md#masked-pairs) |

<a name="enumeration"></a>

## 4. 极大解、计数与模型变体

**极大**指不能再扩张，**最大**指规模达到最优。一次插入可能带来指数多个极大解。枚举延迟要同时控制首次输出、相邻输出和结束等待的时间。

| 问题 | 结论与证明 | 代码或论文 |
|---|---|---|
| 单次插入，同时报新生与失效 | 上述普通图类有[多项式延迟](docs/ENUMERATION.md#delay)。[三均匀超团](docs/ENUMERATION.md#rank-three)有[条件最优的累计二次界](docs/FIBER-RANK.md#result)。 | [代码](scripts/enumerate_delta.py) · [Cohen–Sagiv][enum] |
| 只报失效 | 无向图双重冻结下，[失效存在仍为 NP 完全](docs/ENUMERATION.md#loss)。[允许空岸的闭合二部团](docs/ENUMERATION.md#biclique)可用 AC⁰ 判定、多项式延迟枚举。 | [Lean](Lean/Enumeration/FrozenLoss.lean) · [二部团][mb] |
| 任意混合批次 | [联合报告](docs/NET-ROUTE.md#result) · [时间区间](docs/NET-ROUTE.md#time) · [闭合二部团单侧报告](docs/NET.md#biclique) · [单点编辑数有界的超团](docs/EDIT-OVERLAP.md#prefix) | [图](scripts/net_delta.py) · [区间](scripts/time_clique.py) · [预算模拟](scripts/net_cap.py) · [前缀算法](scripts/edit_overlap.py) |
| 补全已知表或比较 k-plex | [固定预算](docs/KNOWN-GAP.md#gap) · [局部条件](docs/KNOWN-GAP.md#defect) | [补全](scripts/constant_cap.py) · [k-plex](scripts/defect_delta.py) · [超图](scripts/rank_cap.py) |
| 统计变化数 | [多项式时间图灵归约下的 #P 完全性](docs/ENUMERATION.md#count) · [高秩超团的延迟推论](docs/RANK4.md) | [Lean](Lean/Enumeration/SelectorPadding.lean) |
| 改变模型 | [可变部数](docs/DIMENSION.md) · [负支撑上限](docs/SIGNED.md) · [单边改号](docs/RESIGN.md) | [Lean](Lean/Multipartite/ProfileSAT.lean) · [符号模型][caps] |

<a name="papers"></a>

## 论文与证明范围

**[The output exponent of bounded-rank transversal enumeration](paper/fiber-rank.pdf)**<br>
研究稿 · [LaTeX 源码](paper/fiber-rank.tex) · [证明与核验范围](docs/FIBER-RANK.md#scope) · [文献对照](docs/PRIORITY.md#fiber-rank)

**[Two Edges Suffice — Maximal-Clique Changes under Frozen Core and Truss Labels](paper/main.pdf)**<br>
Anxin Tian、Huiwen Yang · 香港科技大学<br>
[LaTeX 源码](paper/main.tex) · [逐定理 Lean 链接](THEOREMS.md) · [按主题查阅外部文献](docs/REFERENCES.md)

当 n ≥ 9 且允许至少两次插边时，双重冻结下的精确极值是 **5g(n−3)**，其中 g 是 Moon–Moser 极值函数。[两条相邻插边可达到极值](Lean/Extremal/Tight.lean)。由 [Zhou 等定理 2](https://arxiv.org/pdf/1402.2807#page=4) 可推出，单次插边只改变一个极大团时，[所有旧边层号保持不变](Lean/Separation/JointThreshold.lean)。两个团变化就能在核数冻结时伴随平方量级的旧边升层，包括[两增零失](Lean/Separation/TwoNew.lean)和[一增一失](Lean/Separation/CascadeCount.lean)。

PDF 还涵盖二部图编辑和有向图七层构造。更广的复杂度分类收录于专题研究笔记。Lean 核验给定前提下的有限定理，复杂度类、渐近代价和外部假设须结合对应论证阅读。本项目使用 AI 辅助研究和写作，尚未经同行评议，不作优先权声明。

<a name="verify"></a>

## 复验

安装 [elan](https://github.com/leanprover/elan)、Bash 和 Python 3 后，在仓库根目录运行以下命令。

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

[Lean 4.19.0](lean-toolchain) · [613 个模块](lakefile.toml) · [3234 个审计入口](Audit.lean) · [全部复验与论文构建](scripts/README.md)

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
