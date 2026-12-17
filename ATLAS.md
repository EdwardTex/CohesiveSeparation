# 七种图型的复杂度矩阵

[中文首页](README.zh.md) · [English](README.md) · [论文与证明](THEOREMS.md) · [复验](scripts/README.md)

**先读[统一问题与证明路线](docs/INCIDENCE.md)。** 同一张面关联图给出 Core、Truss、高阶支撑与极大解。固定 2≤p≤s、1≤r<s，无失效时，p 均匀超图补边能改变旧 (r,s) 层号所需的最小新生数是 max(1,r−p+2)。见[冻结定理](docs/INCIDENCE.md#theorem)、[匹配的困难侧](docs/PORTS.md)。

**七类图的共同查询界。** [逐位可读](docs/CUBE-DEPTH.md#hosts) · [分预算与轮数的完整表](docs/CUBE-DEPTH.md#result) · [查新](docs/PRIORITY.md#cube-depth)

**任意顺序询问核层。** [短链上的精确深度](docs/CHAIN-DEPTH.md#cost) · [从核到团恢复](docs/CHAIN-DEPTH.md#host) · [先例](docs/PRIORITY.md#chain-depth)

**哪些核层能一起变化？** [插入与删除](docs/CORE-FOREST.md#image) · [限轮分类](docs/CORE-FOREST.md#result) · [同图保持三种读数](docs/CORE-FOREST.md#lift) · [先例](docs/PRIORITY.md#core-forest)

**同一批输入。** [四路实现与记录数](docs/MENU-SHIFT.md#four) · [有向与时序每位一条](docs/MENU-SHIFT.md#degree) · [查新](docs/PRIORITY.md#menu-shift)

**限轮查询。** [七类宿主与包长](docs/BATCH-GAME.md#result) · [按轮强制顺序](docs/BATCH-GAME.md#slots) · [先例](docs/PRIORITY.md#batch-game)

**团的精确恢复。** [复杂度分类](docs/EXACT-PROBES.md#result) · [并行总预算](docs/EXACT-PROBES.md#rounds) · [查新](docs/PRIORITY.md#exact-probes)

**选层与报警。** [七图型完整分类](docs/PROBE-COVER.md#result) · [隐藏批次查询复杂度](docs/PROBE-COVER.md#cover) · [团报警](docs/PROBE-COVER.md#alarm) · [查新](docs/PRIORITY.md#probe-cover)

**配额维数和记录成本。** [多部联合计数](docs/THREE-PROFILES.md#result) · [批次和输出](docs/THREE-PROFILES.md#cost) · [有向宿主下界](docs/ARC-BUDGET.md#merge) · [有向配额构造](docs/ARC-BUDGET.md#degree)

**交叠与精确输入预算。** [普通图与均匀超图](docs/TRACE-BUDGET.md#result) · [批次与在线](docs/TRACE-BUDGET.md#cost) · [首创性核查](docs/PRIORITY.md#trace-budget)

**逐位一条记录。** [符号](docs/SINGLE-INPUT.md#signed) · [双日期](docs/SINGLE-INPUT.md#time) · [二部](docs/SINGLE-INPUT.md#quota) · [批次和在线界](docs/SINGLE-INPUT.md#patterns) · [文献核查](docs/PRIORITY.md#single-input)

**共用输入边。** [高层预算](docs/HIGH-CORE.md#result) · [事件与在线下界](docs/HIGH-CORE.md#time) · [文献核查](docs/PRIORITY.md#high-core)

**无向图全部旧层号。** [两边同步表示](docs/STAR-PAIR.md#result) · [八种组合](docs/STAR-PAIR.md#patterns) · [文献对照](docs/PRIORITY.md#star-pair)

**同一批物理编辑。** [同图三路实现](docs/CAUSES.md#shared) · [七图型](docs/CAUSES.md#models) · [小批次判定](docs/CAUSES.md#result) · [文献对照](docs/PRIORITY.md#causes)

**一次插入完成多个单纯形。** [失效数门槛](docs/FAN.md#result) · [第二层保护](docs/FAN.md#geometry) · [文献对照](docs/PRIORITY.md#fan)

**单位联合剥离的秩分界。** [静态、给表单步、在线维护](docs/SIX.md#result) · [九点端口](docs/SIX.md#site) · [文献核查](docs/PRIORITY.md#six)

**五阶的三个读数。** [给旧表全局在 AC⁰](docs/FIVE.md#rule) · [指定旧位 P 完全、连续更新预算二与三](docs/FIVE.md#cost) · [首创性核查](docs/PRIORITY.md#five)

**单位门槛下的冻结。** [五阶首次晋升](docs/RANK-SWITCH.md#five) · [指定目标的静态、并行与在线下界](docs/RANK-SWITCH.md#cost) · [全局判定与零变化下界](docs/QUIET.md#result) · [反馈先例](docs/PRIORITY.md#quiet) · [首创性核查](docs/PRIORITY.md#rank-switch)

**联合剥离的秩分界。** [静态与并行](docs/BLEND.md#result) · [三元和四元的单位门槛](docs/BLEND.md#unit) · [分别冻结下的在线下界](docs/BLEND.md#cost) · [文献核查](docs/PRIORITY.md#blend)

**一般超图的动态上界。** [三元与高阶](docs/TENSOR-BATCH.md#result) · [从新解到固定行](docs/TENSOR-BATCH.md#boxes) · [更新预算](docs/TENSOR-BATCH.md#schedule) · [算术依据](docs/PRIORITY.md#tensor-batch)

**从标量恢复所有新解。** [诱导计数](docs/WINDOWS.md#count) · [奇偶解码](docs/WINDOWS.md#parity) · [全阶冻结](docs/WINDOWS.md#cone) · [并行分离](docs/WINDOWS.md#parallel) · [文献核查](docs/PRIORITY.md#windows)

**固定图激活。** [记录对](docs/COUPLES.md#graph) · [计数恒等式](docs/COUPLES.md#degree) · [匹配条件](docs/COUPLES.md#filter) · [冻结下界](docs/COUPLES.md#ice) · [模型分离](docs/COUPLES.md#random) · [文献对照](docs/PRIORITY.md#couples)

**从原始支撑到极大解。** [静态与并行重建](docs/SECTIONS.md#rank) · [在线支撑和](docs/SECTIONS.md#score) · [计数双向归约](docs/SECTIONS.md#switch) · [各阶冻结](docs/SECTIONS.md#ice) · [文献对照](docs/PRIORITY.md#sections)

**第三个新解。** [历史容量](docs/FORK.md#capacity) · [双解恢复](docs/FORK.md#seed) · [三解条件下界](docs/FORK.md#cost) · [静态、并行与各模型](docs/FORK.md#scope) · [既有特例](docs/PRIORITY.md#fork)

**预处理后的在线长度。** [三种读数](docs/RIDGE-STREAM.md#result) · [混合交表](docs/RIDGE-STREAM.md#join) · [全阶冻结](docs/RIDGE-STREAM.md#freeze) · [分批下界](docs/RIDGE-STREAM.md#lower) · [学术归属](docs/PRIORITY.md#ridge-stream)

**历史编辑。** [七类图的面内编辑数界](docs/SPARSE-STREAM.md#history) · [二部三、四门槛](docs/SPARSE-STREAM.md#result) · [冻结矩阵](docs/SPARSE-STREAM.md#hosts) · [文献对照](docs/PRIORITY.md#sparse-stream)

**交集形状。** [线性点数的充要条件](docs/CONTACT-FILTERS.md#result) · [保留局部计数指数](docs/CONTACT-FILTERS.md#rows) · [总量冻结时的分项困难性](docs/CONTACT-FILTERS.md#hard) · [文献对照](docs/PRIORITY.md#contact-filters)

**一个解能写多少信息。** [按点名收费](docs/FACET-ROWS.md#upper) · [全阶冻结](docs/FACET-ROWS.md#freeze) · [七种模型](docs/FACET-ROWS.md#models) · [局部净增下界](docs/FACET-ROWS.md#cost) · [文献对照](docs/PRIORITY.md#facet-rows)

**同一张普通图上的三问。** [结构与层号](docs/TREE-PROBES.md#graph) · [固定读取位置的下界](docs/TREE-PROBES.md#lower) · [冻结且只新生一个团](docs/TREE-PROBES.md#rows) · [学术归属](docs/PRIORITY.md#tree-probes)

**混合端口。** [五种读数](docs/MIXED-PORTS.md#result) · [单向环接线](docs/MIXED-PORTS.md#switch) · [任意历史](docs/MIXED-PORTS.md#online) · [固定树边界](docs/MIXED-PORTS.md#pair) · [学术归属](docs/PRIORITY.md#mixed-ports)

**连通正配额模板。** [静态、单步与在线分类](docs/TYPE-KERNEL.md#result) · [合法根](docs/TYPE-KERNEL.md#half) · [双向接线](docs/TYPE-KERNEL.md#wires) · [团参与和枚举](docs/TYPE-KERNEL.md#clique) · [文献核查](docs/PRIORITY.md#type-kernel)

**带颜色的关联核。** [两岸全部正配额的分类](docs/STAR-QUOTAS.md#result) · [超边收缩](docs/STAR-QUOTAS.md#projection) · [半数算法](docs/STAR-QUOTAS.md#half) · [团枚举](docs/STAR-QUOTAS.md#clique) · [首创性](docs/PRIORITY.md#star-quotas)

**双端非对称整数配额。** [AC⁰、L、NL 与 P 的判据](docs/PORT-STATES.md#result) · [何时恰能改写成固定大小的团](docs/PORT-STATES.md#clique) · [插入与在线计费](docs/PORT-STATES.md#online) · [首创性](docs/PRIORITY.md#port-states)

**双向单位需求。** [类型图、三种读数与并行分类](docs/MUTUAL.md#result) · [树上相等与环上冻结](docs/MUTUAL.md#gap) · [在线判据](docs/MUTUAL.md#online) · [优先权核查](docs/PRIORITY.md#mutual)

**按类型请求邻居。** [单向配额图](docs/QUOTA-FLOW.md#result)同时给出静态和单步三分类、全局和成员在线门槛。[指定三角形与蝴蝶](docs/QUOTA-FLOW.md#ports)保留一次编辑和完整同邻星。[先行工作](docs/PRIORITY.md#quota-flow)

**单步和连续历史。** 同一张重叠配额表上，[并行 AC⁰ 与在线常数时间的门槛](docs/PEER-LAYERS.md#result)可分别指定为任意固定 $1\le p\le q$。[奇偶性投影](docs/PEER-LAYERS.md#parallel)与[三部矩阵](docs/PEER-LAYERS.md#matrix)分别给下界。[核查记录](docs/PRIORITY.md#peer-layers)

**总数与分项。** [第三点与事件的门槛](docs/TOTAL-QUOTA.md#result)在冻结底图上可相差角色数倍。[极小向量](docs/TOTAL-QUOTA.md#cap)给出可计算的事件截断界，[接线条件](docs/TOTAL-QUOTA.md#event)说明何时它也是在线下界。[先行工作](docs/PRIORITY.md#total-quota)

**重叠需求。** [原图一条旧位的归约](docs/COVER-FAMILY.md#probe)包含任意同邻样本。[商图匹配](docs/COVER-FAMILY.md#matching)判定单位配额给表全局的例外。[优先权边界](docs/PRIORITY.md#cover-family)

**同一张需求图的两种读数。** [多配额分类](docs/ROLE-PRODUCT.md#result)给出冻结底图上的[异或例外](docs/ROLE-PRODUCT.md#xor)。[电路归约](docs/ROLE-PRODUCT.md#circuit)与[先行工作](docs/PRIORITY.md#role-product)分别说明困难侧和优先权范围。

**从 Truss 到局部 Core 再到在线索引。** [插后至少有 $q$ 个事件](docs/EVENT-INDEX.md#result)时，全收表在 $q<B\le2q$ 的全局门槛是 $B-1$。[唯一列](docs/EVENT-INDEX.md#key)给出临界情形的查询方式。加第二条事件时，支撑三、四的全局值分别为 2、3。[核查](docs/PRIORITY.md#index)

**同窗事件的两种读出。** [完整三元组计数](docs/EVENT-PRODUCT.md#result)下，全收表支撑二时，给旧位的[单步全局与指定查询](docs/EVENT-PRODUCT.md#parallel)分别在一致 AC⁰ 与 P 完全格。对应在线门槛为 0 与 2。[文献对照](docs/PRIORITY.md#events)

**在线定理与文献核查。** [整段历史底图不变](docs/FROZEN-PRODUCT.md#result)时，按第三点去重的三角形剥离有精确同邻门槛。[逐项对照](docs/PRIORITY.md#online)区分普通动态下界、显式全表、隐式成员和阴性全局查询。

**冻结所有普通图结构还能得到什么？** [选择性三角形支撑二](docs/PAIR-CLASSES.md#result)按严格弧的返回路和共同接收者的配对清单给出 L、NL、P 完全性。[单步冻结](docs/PAIR-CLASSES.md#frozen)和[在线界](docs/PAIR-CLASSES.md#matrix)区分无类型图与带类型记录。

**见证能给哪些记录提供支撑？** [任意固定阶数的接收者分类](docs/ROOTED.md#result)在单位配额下从一张类型图读出静态成员与单步复杂度。[极大团新生数](docs/ROOTED.md#budget)和[在线同邻门槛](docs/ROOTED.md#time)再把结果连回复杂度矩阵。

**类型能否编码方向？** 先把三角形 Truss [投影为局部 Core](docs/TIME-KEYS.md#link)，再由[三元兼容表](docs/TIME-KEYS.md#result)判定支撑二、有同邻和旧表时的全局复杂度。[时间跨度分界](docs/TIME-KEYS.md#clock)与[剥离和区间团的同步分离](docs/TIME-KEYS.md#online)给出同一模型的并行和动态后果。

**一个代表能保留哪些读数？** [同邻样本判据](docs/TAG-CHANNELS.md#result)把每项的键数与配额比较。[支撑二的低层例外](docs/TAG-CHANNELS.md#low)分开全局和指定查询。[D-Truss 的角色投影](docs/ROLE-CONE.md#projection)给出任意正环流配额及完整旧表的分类。

**一条超边如何同时承载两种读数？** [从普通边升秩](docs/FROZEN-RANK.md#lift)保留一次编辑、同邻类、极大新生解和各阶联合判定。比较[预算一的分界](docs/FROZEN-RANK.md#result)和[任意见证阶差的剥离门槛](docs/FROZEN-RANK.md#peel)。

**七类核什么时候可以常数时间判定？** [完整参数表](docs/CORE-CHANNELS.md#result) · [单步与并行](docs/CORE-CHANNELS.md#one) · [多需求的全配额证明](docs/CORE-CHANNELS.md#profiles) · [时序局部剥离](docs/CORE-CHANNELS.md#time)。

**七类图共用哪一个下界？** [路径关联定理](docs/PATH-MATRIX.md#proof)把可达性归约到 [Core](docs/PATH-MATRIX.md#core)、[Truss](docs/PATH-MATRIX.md#peel) 与 [Clique](docs/PATH-MATRIX.md#birth)。指定模型的无条件摊还下界为 $\Omega(\log N/\log\log N)$，更强的 OMv 条件指数另列。

**同时冻结所有对象阶后，还能读出什么？** [常数时间分界](docs/PATH-PEEL.md#result)把顶点、边和更高阶放在同一张面关联图。固定预算下，一次显式插入可在 [AC⁰](docs/KNOWN-GAP.md#static) 判定，多步在线却可编码[有色前驱](docs/PATH-PEEL.md#snapshot)。[跨模型范围与未决问题](docs/PATH-PEEL.md#scope)。

**支撑阶之间能否统一？** [多阶分界](docs/FROZEN-ORDER.md#result)把顶点与边的不同读数放在同一张面图。冻结一个固定阶的边层号即可加速预算一判定，冻结顶点的全部固定阶联合门槛仍有 OMv 条件下界。[预算至少二](docs/FROZEN-ORDER.md#hub)和[变阶查询](docs/FROZEN-ORDER.md#growth)有不同的困难侧。

**冻结哪一层会改变判定代价？** [预算一与二](docs/FROZEN-FLAG.md#result)给出普通团的精确同邻点门槛。冻结 Truss 把预算一所需的其他同邻点从两个降到一个。只冻结 Core 或预算至少二时仍需两个。必要性依赖 OMv。[双向投影、窗口投影与平衡团](docs/FROZEN-FLAG.md#models)使用各自的支撑层号。

**固定预算也难吗？** [在线极大解分界](docs/LINK-INDEX.md#result)给出三部图、普通团、闭合二部团三种结论。三部图可[常数延迟枚举](docs/LINK-INDEX.md#height)，普通团可以[剥离极大面表](docs/LINK-INDEX.md#peel)，闭合二部团允许[同岸共存](docs/LINK-INDEX.md#rectangle)。

**层号全部冻结，计数能否快速维护？** [三部图六块构造](docs/TWIN-STREAM.md#birth)使全部核数和边层号始终分别为 $2K,K$。即使零失效、每步有任意固定数目的同邻点，比较本步极大团新生数与预给的增长阈值仍有 OMv 条件下界。

**连续插入时如何复用旧表？** [在线分界](docs/TWIN-STREAM.md#result)用同一套同邻承诺比较全局标志和成员查询。区别在于哪些历史计时。[三部矩阵](docs/TWIN-STREAM.md#matrix)给出全层冻结的负例，[支撑二](docs/TWIN-STREAM.md#low)分开单步 L 完全与在线 OMv 条件下界。

**给完整旧分解会改变分界吗？** [五种模型的全局与指定判定](docs/PINS.md#result)比较原图、目标层旧表、完整旧表。Bitruss 在支撑 $B$ 下给出三个不同的门槛。交集支撑在 $B$ 个同邻点时，全局进入 AC⁰，指定仍 P 完全。

**同邻点能替代多少计算？** [七图型替换判据](docs/CLONES.md#models)给出逐轮压缩和混合增删的查表条件。[精确分界](docs/CLONES.md#result)比较 Core、Truss 和双需求 D-Truss。即使把全部旧层号给出，[新生极大团计数](docs/CLONES.md#facets)仍为 #P 完全。

**同一实例的静态、动态、并行差别。** 从[二部 Core 到按键计数的 Truss](docs/TAGGED.md#hard)，固定支撑至少三，原图上的指定成员和一步晋升都是 P 完全。插入端点有合格替代且给正确旧表时，[整表恢复在一致 AC⁰](docs/TAGGED.md#read)。逐次提供对换时，[三个计数](docs/TAGGED.md#online)就能精确求出本步旧对象晋升数。

**一个静态测试给出三类图的动态门槛。** 固定 $d=r-p\ge0,\ m=s-p>d,\ k\ge2$。最小新生数等于[通过局部支撑测试的最少极大面数](docs/FACE-LIFT.md#result)，允许失效也无法更省。[Lean 跨模型比较](Lean/Incidence/FaceBudget.lean)证明三均匀超团门槛 ≤ 传递锦标赛门槛 ≤ 普通团门槛。[指定判定的复杂度](docs/FACE-LIFT.md#scope)依赖独立归约。

**固定支撑和最大面阶。** 此时改问旧对象能否进入第 $k$ 层。[普通图](docs/FACE-CUBE.md#result)在 $r-2\ge5,\ 2\le k\le 2^{s-r}$ 时最少需要 $2^{r-2+\lceil\log_2 k\rceil}$ 个新生面。[多部图](docs/FACE-KERNEL.md#result)固定 $p,s-r,k$ 后，最小值最终每阶乘 $\lceil k^{1/(s-r)}\rceil$。这些值直接代入[三个复杂度维度的分界](docs/RANK-ISOLATION.md#theorem)。

**三个外点，三种支撑。** 固定 $s=p+3$，取 $(r-p,k)=(2,3),(1,9),(0,21)$。三均匀超团的[精确预算](docs/FACE-LEVELS.md#uniform)依次为 18、21、21，普通团为 27、27、21。[同一次补弧](docs/FACE-LEVELS.md#host)能以 21 个新生和零失效同时达到传递锦标赛的三个门槛。[中点引理](docs/FACE-LEVELS.md#middle) · [Lean 三行定理](Lean/Incidence/FaceThreeLevels.lean) · [九格复验](scripts/check_face_series.py)

**同样允许三点冲突，增长率也会分开。** 固定 $s=r+1,\ m=r-p+1$，取 $k>2$。沿关联图的共同子面计数[单点替换](docs/FACE-SWAPS.md#lower)，三均匀超团的首次晋升门槛增长率为 $\sqrt{k(k+1)/2}$。传递锦标赛受[插入位置限制](docs/FACE-SWAPS.md#directed)，至少为 $k\sqrt3/2$，偶数 $k$ 取等。普通团为 $k$。当 $k=m=4$ 时依次恰需 **100、144、256** 个新生极大面。[三轴代价](docs/FACE-SWAPS.md#cost) · [Lean 定向下界](Lean/Incidence/FaceDirectedRate.lean) · [实体复算](scripts/check_face_swaps.py)

**固定支撑，比较局部冲突宽度。** 对宽度至多 $w$ 的无分部均匀超团，$2\le w\le p,\ 2\le k\le R_w(q)$ 时，[增长率](docs/FACE-PERIOD.md#result)为 $w^{1/(w-1)}$。普通团和传递锦标赛分别适用宽度二与三的公式。取 $r=7,s=10,k=6$，一步晋升的精确分界依次为 **256、81**。[结构证明](docs/FACE-PERIOD.md#tight) · [Lean](Lean/Incidence/FacePeriod.lean) · [三个复杂度轴](docs/FACE-PERIOD.md#cost)

**同一任务，分部代价指数增长。** 对所有 $q\ge3,\ d\ge q-2,\ k=5\cdot2^{q-2}$，有给定 $s$ 部划分与没有分部限制的最小新生数之比至少为 $(6/5)^{q-2}$。[五圈乘积](docs/FACE-PROFILE.md#separation) · [Lean](Lean/Incidence/FacePentagons.lean)

**同一支撑比例下，增加阶差会怎样？** [支撑剖面](docs/FACE-PROFILE.md#test)把普通图的最终系数化为有界阶优化。$q=3,k=10$ 与 $q=4,k=30$ 的支撑比例都是 $10/27$，但相同且充分大的外部阶 $m$ 下，极大团最少新生数分别为 $25\cdot3^{m-4}$ 和 $30\cdot3^{m-4}$。[双五圈分离](docs/FACE-PROFILE.md#cycles) · [三轴结论与图型限制](docs/FACE-PROFILE.md#audit)

**没有预设分部的普通图也会稳定。** 固定 $q=s-r,k$，任意支撑下最少新生数最终每阶乘 $c=\lceil k^{1/q}\rceil$。[冲突图证明](docs/FACE-GROWTH.md#groups)给出[固定阶优化](docs/FACE-GROWTH.md#kernel)。[阶差二的闭式](docs/FACE-GROWTH.md#two)与多部图仅在支撑五分开，普通图为 $5\cdot3^{r-2}$，多部图最终为 $6\cdot3^{r-2}$。[模型迁移和证据范围](docs/FACE-GROWTH.md#audit) · [复验](scripts/check_face_growth.py)

**支撑只依赖一个外点时的取整公式。** 无分部限制，$r=p+1,\ m=1+s-r,\ p\ge w\ge m+1$。取最小 $n$ 使 $\binom{n-1}{m-1}\ge k$，则门槛为 $\lceil nk/m\rceil$。[换点证明](docs/FACE-BALANCE.md#exchange) · [降宽条件](docs/FACE-BALANCE.md#two)

**固定图型和记录阶，改变局部宽度。** 对 $2\le w\le p\le r<s$，若编辑链接的最小冲突至多 $w$ 点，保持 $r-p,s-r,k$ 不变，[首次晋升门槛等于无分部限制的 $w$ 均匀最优值](docs/FACE-WIDTH.md#transfer)。四均匀超图中取五点对象、七点见证、支撑三，宽度上限 2、3、4 依次得到 **7、5、4**。[同阶复算](scripts/check_face_width.py) · [三个维度](docs/FACE-WIDTH.md#cost)

**固定外部阶，比较图型。** 令 $d=r-p,\ q=s-r$。$d=q=1$ 时，任意支撑 $k\ge2$ 下，无分部限制的三均匀超团、定向图的传递团、普通团的最少新生数分别为 $\binom{k+1}2,\ c(2k-c),\ k^2$，其中 $c=\lceil k/2\rceil$。一般阶差下，[填充定理](docs/FACE-PACKING.md#packing)把一段支撑区间的精确值归到固定点数的集合填充。[三类输入](docs/FACE-PACKING.md#models) · [Lean 压缩](Lean/Incidence/FaceCompress.lean) · [复杂度与证据边界](docs/FACE-PACKING.md#cost)

**更高支撑的宽度分界。** 令 $d=r-p\ge1,k\ge3$，无分部限制。上限 $w$ 低于 $d+k$ 时，下界从 $d+k$ 提高到 $2d+k$。[两条取等条件](docs/FACE-JUMP.md#result)与[奇数边界](docs/FACE-JUMP.md#plane)给出固定 $(p,r,s,k)=(7,10,17,4)$ 时宽度上限 5、6、7 对应的精确分界 **11、10、7**。[Lean 局部精确值](Lean/Incidence/FaceExact.lean) · [三个复杂度维度](docs/FACE-JUMP.md#cost)

**冲突宽度相同，能否实现同一预算？** 固定 $r-p=1,k=4$，传递团与三均匀超团都允许三点冲突。按 $s-r=1,2,\ge3$ 分组，前者门槛为 **12、8、7**，后者为 **10、7、7**。[跨图型表](docs/FACE-FOUR.md#result) · [五点方向障碍](docs/FACE-FOUR.md#gap) · [Lean 七点构造](Lean/Incidence/FaceSeven.lean)

**支撑三，阶差至少二。** 对无分部限制的 $p$ 均匀超图，$3\le p\le r$，写 $r-p+2=u(p-1)+a,\ 0\le a<p-1$。最少新生数为 $p^u(a+1)$，仅在 $r=2p-2,\ s-r\ge p-1$ 时减一。[临界深度](docs/FACE-CRITICAL.md#deficit) · [所有余数的证明](docs/FACE-COMPONENTS.md#result) · [宽度三与定向图](docs/FACE-ODD.md#result)

**同一目标跨图型比较。** 在最大面大小 $s$ 的标量模型中，固定 $r=4,s=6,k=3$，普通团和任意符号的平衡团首次晋升需要 16 个新生极大面，[传递锦标赛](docs/FACE-ANCHOR.md#three)只需 9 个。[同步团按点集去重](docs/FACE-HISTORY.md#result)时，编辑点对有 0、1、至少 2 个历史时刻分别需要 16、3、1 个。四个数都可以同时达到[静态、单步和在线困难侧](docs/FACE-HISTORY.md#host)。区间极大解、逐事件剥离和分开计环流的模型另列。

**极大面预算查询。** 在列全解或确认超过 $K$ 项的任务中，固定秩 $r$ 的[静态与单次插入](docs/RANK-CAP.md#result)以及[常数编辑度的任意混合批次](docs/EDIT-DEGREE.md#upper)均有 $\mathrm{NC}^{2r-1}$ 上界，固定预算为 AC⁰。若 $r\ge3$，仅放开一个点的编辑度就能在[三重冻结下编码 SAT](docs/EDIT-DEGREE.md#star)。[固定缺陷规则](docs/KNOWN-GAP.md#defect)把联合延迟和空间界扩展到极大 k-plex。

**连续定长滑窗。** 初窗在内每个时刻恰一条事件。[固定半径](docs/SLIDE.md#queue)的 Core、Truss 均能以最坏常数时间判断幸存层号变化。[多项式尺度定理](docs/WINDOW-FOLD.md#result)在半径达到窗宽平方根时就保留条件平方根下界。每刻事件数达到窗内总量平方根时，[选定半径的 Core 重算](docs/INTERVAL-PEEL.md#events)匹配条件指数。原来半径为窗宽六分之一时，[Core 单独承载 NL 或 P 完全问题](docs/SLIDE-CORE.md#result)，[Truss 也可单独承载 P 完全问题](docs/SLIDE.md#proof)，聚合图始终不变。符号图的[批量交换](docs/BATCH-CAP.md#result)另给出仅失一生一时按改号边数的分界。

**同时增删见证。** [等计数改号](docs/EXCHANGE.md#result)把旧表是否给出、只问一层还是问全表分开。极大团变化预算分别在 3 和 4 处出现 P 完全实例。[事件改时](docs/EXCHANGE.md#time)只在一个半径交换一份支撑，同一归约还可用于一次时间窗滑动。

**带类型的推广。** 固定一种对象型，允许同时要求多种见证。[三条精确分界](docs/SHARP.md)覆盖任意均匀秩。首次解冻 T 可以早于给出旧表后变化位仍 P 完全的预算 V。其间的[并行电路](docs/SHARP.md#parallel)只需在编辑面的闭星内剥离。[实体构造](docs/ATTAIN.md)允许任意颜色组合的边，二部、多部、时间与符号等受限输入仍须核对宿主。

**每组缺色各需一份支撑。** 在 $p$ 部 $e$ 均匀图上，$e\le r+h<p$，补出 $h$ 种颜色的全 1 目标与标量层号首次晋升的预算公式相同，见[任意阶差定理](docs/GAP.md#result)。两种读数可以[同时隔离](docs/GAP.md#freeze)。若所有全色面也必须冻结，最小预算变成[链接极值](docs/GAP-SHORT.md#result)，且普通图和传递团间有[无界差距](docs/GAP-SHORT.md#cycle)。

**逐组配额。** [两遍剥离](docs/QUOTA.md#test)和[端点交集](docs/QUOTA.md#common)判定任意正配额的三道门槛。[只提高一个外部组](docs/QUOTA-COUNT.md#jump)，普通图补两色和补三色的困难预算已可相差任意大。跨图型仅对[列明的逐色语义](docs/QUOTA.md#transfer)转移。

本表选择可比较的精确问题。每行含静态、动态、并行三格。符号表示有证明的界，不能理解为各格已得到最优时间。原论文的[冻结分离](paper/main.pdf)与[跨结构归约](docs/MATRIX.md)分别控制输出规模和判定成本。

<a name="models"></a>

## 读表

- **P 完全**指固定阈值、指定点或边的成员判定，对数空间多一归约。全部阈值的剥离分解可在多项式时间完成，至少与此判定一样难。并行列的 **P 障碍** 指一致 NC 解将推出 P=NC。
- **NP 完全**指目标大小作为输入的存在性判定。**固定 AC⁰** 指固定大小、显式关系输入、无界扇入、常数深度多项式规模的存在性判定。可变大小若进入 NC 则 P=NP。极大解枚举与最大解判定分列讨论。
- **零变下界**采用[分离三、加强四](docs/MATRIX.md)的 OMv 假设和确定性模型。N 计输入顶点与关系记录数上界。不存在同时达到更新 O(N^(1/2−ε))、查询 O(N^(1−ε)) 的算法，即使只要求在每一步旧对象完整标签均不变的序列上达到此界。所用负例的查询对象始终存在。有向及符号行计完整参数向量，二部 Core 可计两个坐标均至少为 2 的全部阈值对，或计对角标量层号。多部行的全正阈值可计完整向量，动态查询阈值见[多部定理](docs/POSITIVE.md)。
- **存在下界**是同一条件联合排除区域，用于固定大小的存在性查询，不附加冻结承诺。**指数变化**指一次原子插入可使极大解族出现 2^Ω(n) 个新解，n 计顶点数。只有显式输出才须逐项付费。插入指加入一条边、弧、时间记录或超边。
- **证据**栏列出归约路径。L 表示有可复用的 Lean 引理，P 表示本页的纸笔推导，R 表示使用已发表分类。有限步模拟有 Lean 证明，复杂度类和渐近 RAM 时间推论为纸笔论证。

**只返回一位的加强。** 对普通核、三角形支撑和蝴蝶支撑，即使更新后只需返回是否有旧标签变化，仍排除上述更新界，无需另计查询。三角形版还可限制每次实际插入只新增两个极大团且所有核数恒为 4。若极大团变化至多一个，旧边变化标志恒为否。模型与证明见[在线归约](docs/ONLINE.md)。四个构造共用[有限字长模拟器](docs/WORDRAM.md)，已验证逐次操作、装载写入、跨轮隔离及整段在线时间和读写上界。

**改号的不同分界。** [单边改号定理](docs/RESIGN.md)在签名更新时保留边的身份。极大平衡团恰有两项变化时，除改号边外的全部平衡 Truss 层号固定，判断改号边层号变化在 TC⁰ 且不在 AC⁰。恰好一失二生时，判断有无层号变化 P 完全，单独问非改号边也成立。即使所有点的正负度双下限标签恒定，还有同样的在线零变条件下界。

<a name="peeling"></a>

## Monotone peeling

| 图型与对象 | 静态成员判定 | 动态维护 | 并行 | 证据 |
|---|---|---|---|---|
| 无向 Core | 2 为 L 完全，3 为 P 完全 | 2 有多对数算法，3 有零变下界 | 2 在 NC²，3 有 P 障碍 | R1，L SilentCore，[二核证明](docs/BIPARTITE.md) |
| 无向 Truss | [支撑 ≥2，P 完全](docs/HUBS.md#hard) | [零变下界与低参数算法](docs/HUB-ONLINE.md) | [支撑 2 的 L 与 P 分界](docs/HUBS.md#boundary) | L [ThreeHub](Lean/Peeling/ThreeHub.lean)、[TriangleCap](Lean/Peeling/TriangleCap.lean)、[TwoBirthHost](Lean/Online/TwoBirthOnline.lean) |
| 有向 D-Core | [(1,1) NL 完全](docs/GAP.md#three)，(3,3) P 完全 | [(1,1) 目标下界](docs/GAP.md#cost)，(3,3) 零变下界 | (1,1) 在 NC²，(3,3) 有 P 障碍 | L DirectedFreeze，P A |
| 有向 D-Truss | [所有固定正阈值对，P 完全](docs/HUB-TRANSFER.md#directed) | [单弧零变下界](docs/HUB-ONLINE.md#hard) | 从 (1,1) 起有 P 障碍 | L [HubOrientation](Lean/Peeling/HubOrientation.lean)、DirectedFreeze，P A |
| 二部 Bi-Core | 一岸 1 在 AC⁰，(2,2) 为 L 完全，其余固定正阈值对 P 完全 | (2,2) 多对数，其余双坐标≥2 有零变下界，D=2 | (2,2) 在 NC²，高阈值 P 障碍 | [归约](docs/BIPARTITE.md)，L BiCoreBoundary、BiLadder |
| 二部 Bitruss | 蝴蝶 1 在 AC⁰，固定 k≥2 为 P 完全 | k≥2 有零变下界。k=1 有第 1 层变化位下界 | k≥2 有 P 障碍 | [归约](docs/BIPARTITE.md)，L BiEndpoint、BiGap、BiTwo |
| 多部 Multi-Core | [全 1 三部 NL 完全，四部起 P 完全](docs/GAP.md#core)。[三部起其余固定正向量 P 完全](docs/QUOTA.md#vertex) | [全 1 目标下界](docs/GAP.md#cost)，全正向量零变下界 | 三部全 1 在 NC²，其余所列有 P 障碍 | [GapCore](Lean/Multipartite/GapCore.lean)，P C，L [PartCircuit](Lean/Multipartite/PartCircuit.lean)、[PartOnline](Lean/Multipartite/PartOnline.lean) |
| 多部 Motif-Truss | [至少四部的每个正向量 P 完全](docs/PART-BUDGET.md#result) · [单团](docs/ONE-BIRTH.md#static) | [任意目标的零变下界](docs/PART-BUDGET.md#cost) · [单团](docs/ONE-BIRTH.md#online) | [变化位随阈值从 AC⁰ 至 P 完全](docs/ONE-BIRTH.md#classification) | P C，L [PartFaces](Lean/Multipartite/PartFaces.lean)、[PartCone](Lean/Multipartite/PartCone.lean)、[PartProbe](Lean/Multipartite/PartProbe.lean) |
| 时序 Core | 交图 3 为 P 完全。事件半径 1 下 2 为 NL 完全，3 为 P 完全 | 交图与事件全尺度零变下界 | 事件 2 在 NC²，3 有 P 障碍 | P D，L [TimeOnline](Lean/Temporal/TimeOnline.lean) |
| 时序 Truss | 交图支撑 3、事件半径 2 支撑 2 均 P 完全 | 交图与事件全尺度零变下界 | P 障碍 | P D，L [TimeTiles](Lean/Temporal/TimeTiles.lean) |
| 符号 Core | 正负度 (3,1)，P 完全 | 零变下界 | P 障碍 | L SignedPair，P E |
| 符号 Balanced Truss | [平衡三角形 ≥2，P 完全](docs/HUB-TRANSFER.md#other) | [零变下界](docs/HUB-ONLINE.md#hard) | P 障碍 | L SignCover，P E，[三点宿主](docs/HUBS.md#host) |
| r 均匀 Hypercore | 诱导超边度 k≥2，P 完全 | 零变下界，D=1 | P 障碍 | P F，[门归约](docs/UNIFORM.md)，L GateFamily |
| r 均匀 Hypertruss，单纯形 | 完整 r+1 点支撑 k≥2，P 完全 | 零变下界，D=2 | P 障碍 | P G，[锚点归约](docs/UNIFORM.md)，L RankLift |
| r 均匀 Hypertruss，交集三角形 | 无三者共点的两两相交支撑 k≥2，P 完全 | 零变下界，D=1 | P 障碍 | [标记归约](docs/UNIFORM.md)，L HyperTriangle |

<a name="peeling-cost"></a>

**共同上界。** 固定元数下枚举全部候选 motif。每个对象、每种需求分别存放计数和反向关联表。删除不合格对象时，每个失效 motif 只向其余对象扣一次。若预建清单含 M 条关联、对象数为 B、需求种类为常数，则单阈值的串行剥离为 O(B+M)，另计清单构建。同步版本每轮用多项式规模、O(log N) 深度的加法树并行重算，至多 B 次严格删除轮。固定维度的参数可在多项式范围内并行穷举。逐次重算给出更新上界，保存答案后查询 O(1)。这并未给出最优的动态时间。

### 归约细节

**同一行列关系的多个读数。** [三角形覆盖定理](docs/HUBS.md)从每行恰用三列、每列至少要两个存活行的关系出发，导出 (3,2)-core、任意固定 $k\ge3$ 的普通核和任意固定 $k\ge2$ 的三角形支撑。用两种行方向又可实现[无反向弧的正阈值对](docs/HUB-TRANSFER.md#directed)。下面保留其他归约及其独立的形式化入口。

<a name="core-hardness"></a>

**R1，指定点与分解。** 起点为 [Anderson–Mayr 指定点 3-core](https://yancouto.github.io/p-completeness-compendium/problems/kcore/)，已知 Core、Truss 复杂度结果参见 [Couto–Fernandes](https://arxiv.org/pdf/2509.13584)。只要能并行求出全部核数，就能比较指定点的核数是否至少为 3。由指定点问题的 P 完全性，一致 NC 分解将推出 P=NC。相同论证适用于下文每个以指定对象为输出的 P 完全问题。阈值 2 的判定和动态算法见[二核证明](docs/BIPARTITE.md#low)。

<a name="directed"></a>

**A，有向提升。** 用互逆双弧表示一条无向边。D-Core 对输入和输出邻居分别计数。D-Truss 对一条弧分别计能补成定向环和传递三角形的第三点，流式的多个位置按并集计一次。[mirrorCore 和 mirrorTruss](Lean/Directed/DirectedFreeze.lean) 把两个阈值变成最大值。每条插入拆成两次，单调性保证旧弧在相同端点标签间不变。第一条新弧在中间快照后也变成旧弧。因此还要验证新弧在第二步不升层。

**单弧中间态的限定。** 对支撑块，新边只出现于自己的第一层块，块内其他边在最后粘的完整块中已获全部支撑。故第一条新弧在插入时就达到 (3,3)，反向弧加入后由端点标签上界可知不会再升。D-Core 只计顶点，无新增对象。[Batch.frozen](Lean/Multipartite/ProfileAxis.lean) 形式化了这一论证的抽象条件。

<a name="oriented"></a>

**A 的无反向弧加强。** 对 D-Core，用三个副本沿三色有向圈连接，每条原边在相邻两层间按颜色方向复制两个交叉连接。每个点在前一层、后一层各有原邻居的一份副本，故入出阈值 (a,b) 逐轮等价于 max(a,b)。对 D-Truss，改用[七层提升](Lean/Directed/Layers.lean)。原边层号 t 对应全部 c≤2t、f≤3t 的阈值对，见 [Layers.maximal](Lean/Directed/Maximal.lean)。因此无反向弧实例在 (6,9) 已有 P 完全性。每个新开关弧首次出现时，原支撑块中三个私有公共邻居各在七层中提供 2 个环式和 3 个流式见证。见证的另外两条弧都来自永久边，其自身由最后粘的完整块提升后支撑。故单条新弧即已满足 (6,9)，余下新弧不会再改变它的完整标签。整批共 42 条弧，规模与更新时间仅增常数因子。

**B。** 将每个点复制到左右两岸，xy 变为 x₀y₁ 和 y₀x₁。同步剥离时两份邻居逐点对应，所以二部 (3,3) 判定 P 困难。动态负例直接使用 SilentCore 的二部图，不经复制。该图每点度至少 2，负例无 3-core。非对角阈值会改变结论，见下方完整向量定理。

**B 的加强。** [二部图定理](docs/BIPARTITE.md)用闭合二部团的新生数 B 和失效数 L 区分以下情况。

- B=1 时二部核变化由端点度数决定。B=2、L=0 时，双坐标至少为 2 且有一项至少 3 的每个固定阈值对都能编码电路，全部旧蝴蝶层号不变。
- B=1、L=0 时，从旧图和插入位置判定蝴蝶第 k 层有无变化，固定 k≤8 或 k=10 在 AC⁰，k=9 或 k≥11 为 P 完全。问任一层号变化也是 P 完全。k=2、L=0 时，B≤3 仍在 AC⁰，B=4 已 P 完全。
- 在线只报完整旧层号变化位，B=1 在全负序列上有 [O(1) 更新时间](scripts/bipartite_updates.py)。B=2、L=0 已有 OMv 零变下界。两者均以每步的结构条件为承诺。
- 单独问旧单元的**支撑 2 成员位**是否改变，L=0 时分界移到 B=4。B≤3 可维护整个第 2 层，单步至多一个旧成员位改变，任意成员查询 O(1)，更新摊还时间为 [O(N^(35/72) log N)](docs/BISTREAM.md)，包括正例。B=4 已有 [OMv 条件下界](docs/BIPARTITE.md#switch)。
- 若改问**新边是否存活**，最坏时间分界提前到三新生，摊还仍为四新生。三新生下旧层号与对角核可全部冻结，要求所有双阈值核冻结则整层最坏 O(1)。[证明与归属](docs/BITRUSS-PEAK.md#result)

<a name="multipartite"></a>

**高阶多部团。** [三个门槛](docs/PART-LINK.md#result)区分新对象存活、旧对象晋升与给旧表的变化位。[一般边界定理](docs/KEYED.md#port)只依赖支撑图。[具体证明](docs/PART-LINK.md#host)另用完全多部块和真实插边。

**任意正 Truss 向量。** [多团新生定理](docs/PART-BUDGET.md#result)允许同时冻结全部逐部正 Core、其他正 Truss 向量和所有标量阶。其[三种复杂度归约](docs/PART-BUDGET.md#cost)均以真实插边为单位。

**C。** 固定部数 p≥3。每点复制到每一部，原边在不同部间复制全部 p(p−1) 次。每个点在每一异部都有一份原邻居，每条边在每个第三部都有一份原公共邻居。对相等阈值逐轮归纳即得静态等价。动态可固定三部。完整参数模型中每个部 j 有一个阈值，顶点只检查自身以外的部，边只检查两个端点部以外的部。

<a name="intersection"></a>

**D。** 取显式离散时间，指定非空区间 I。交图保留在 I 内每一时刻都出现的边。可并行对各时刻做 AND 后应用普通算法。固定两时刻，第一时刻预置候选图，第二时刻执行更新，交图逐步等于目标图。仅维护指定窗口。滑窗过期、跨时有序 motif 和最长持续区间是不同问题。

**D 的事件模型。** [时序分界与实体构造](docs/TEMPORAL.md)以带时间的单条记录为对象。Core 在两端各数半径内事件，含自己。Truss 数跨度不超过半径的三角形。一次插入后，Core 第二层变化判定 NL 完全，第三层与完整标签变化判定 P 完全。Truss 第二层与完整标签变化判定 P 完全。两者均能在所有半径、所有阈值上构造在线零变下界，只返回一位也成立。Truss 实例可保持所有事件 Core 层号为 8，每次恰生两个宽窗极大团，无失效。

<a name="signed"></a>

**E。** 负边记 1。正负度核分别限制两类邻居，平衡三角形的符号异或为 0。对符号核，复制两份正边图，以负完美匹配连接对应点。负阈值 b>1 时无解。b≤1 时，两份普通 k-core 一起给出见证，任意可行解限制到一层也给出普通 k-core 见证，见 [SignedPair.profile](Lean/Multipartite/ProfileAxis.lean)。每次正边插入拆成两次，旧点在整批端点间单调冻结。对平衡支撑，全正实例直接给出下界。也可按任意顶点二染色将异色边置负，这样每个三角形仍然平衡。一般符号下 [SignCover](Lean/Signed/SignCover.lean) 还给出双覆盖的逐轮支撑对应，覆盖中每个点有两个带标记副本。

**F。** 每条候选边 xy 配一个私有点 z，开关超边为 xyz。将 z 与三个新点放进完整三均匀四点超图，四点的内部度均为 3。阈值至多 3 时辅助点永存，原点的剥离等于普通核。阈值 4 时三个新点先消失，z 随后至多有一个关联超边，最后原点也消失。故原点标签为截断到 3 的核数，辅助点固定为 3。

**G。** 令 F 为三角形支撑实例，增加点 a，每条边 xy 用超边 axy 表示。对候选图的每个三角形 xyz 永久加入 xyz，并用三个新私有点将其补成完整三均匀六点超图。每条背景超边至少有 3 个四面体支撑。阈值≤3 时，包含 a 的四面体与当前三角形一一对应，逐轮模拟成立。阈值≥4 时，包含 a 的任何可行超边族投影为相同阈值的普通 truss。动态采用加强四的无三角形候选底图及私有块，故此投影必空。去除含 a 的超边后背景超图恒定，所有更高标签也固定。动态规模仍为线性，因为三角形只来自常数大小的块及每条底边与查询点形成的三角形。静态一般图允许多项式规模。此处 Hypertruss 是超边参与完整四点三均匀子图的次数。

**超图的统一加强。** 表中 r≥3 和 k 均固定，D 计极大超团新生与失效的总数。F、G 是早先的三均匀特例。[统一归约](docs/UNIFORM.md)同时把静态成员判定和旧对象第 k 层变化判定的分界推进到 k=2，k≤1 时两者在 AC⁰。三种构造在所列 D 下都没有失效，且有只问是否存在旧层号变化的在线条件下界。单纯形支撑在 D=1 时恒定，见 [UniformChange.freeze](Lean/Hypergraph/UniformChange.lean)。单步归约可以冻结另两类层号。在线归约中单纯形一行只保证同时冻结 Hypercore，另两行仍可冻结其余两类。

### 标量层号与完整向量的分离

B、C 的复制只直接保证对角阈值。[二部核的独立归约](docs/BIPARTITE.md)还覆盖任意固定的内部阈值域，只要两坐标都至少为 2 且域中含有 (2,2) 以外的一对。多部 Truss 的对角归约中，开关块的新边副本在每个第三部都有 K 个已接好的共同邻居，其他所需边由永久块支撑，故新副本一出现就有最终对角层号。

**统一归约。** [带去重的支撑系统](docs/KEYED.md)可归约到[四部宿主](docs/ONE-BIRTH.md#host)，每个正输入位只需插一条边。支撑表展开的成本须单独核算。对任意固定 $r\ge 2$ 和 $p\ge r+2$，同一结论适用于所有 $r$ 点团按缺部计数的模型。

**全正域加强。** [多部图中的标签冻结与变化判定](docs/POSITIVE.md)给出了独立的非对角归约。三部核查询 (1,1,2)，三部 Truss 查询 (2,2,2)，四部 Truss 查询 (1,1,2,1)。负例每步所有旧对象的完整正向量都冻结。每个固定的更大部数可用单点部推广。只要求判断有无旧标签变化也有同一更新下界，省去指定查询。

**完整向量定理。** 在同一顶点集上，若每步插入后所有旧对象的完整向量不变，则有以下限制。

| 模型 | 一次允许的插入 | 读出理由 |
|---|---|---|
| 二部核，全部正阈值对 | 无 | (a,1) 从左岸读出度数，见 [BiFreeze.degreeSlice 和 noInsertion](Lean/Bipartite/BiFreeze.lean) |
| 二部核，两坐标均至少为 2 | 恰生两个闭合解且无失效时可能冻结或解冻 | 变化位 P 完全，可只改变 (2,3) 这一坐标，见 [BiThreshold.pin](Lean/Bipartite/BiCoreBoundary.lean) |
| 多部核，p≥3，全正 | 即使新边恰为唯一新生团也可能冻结或解冻 | 变化位 P 完全，见 [PartCircuit.flag](Lean/Multipartite/PartCircuit.lean) |
| 多部核，允许零坐标 | 无 | 只打开部 j 的阈值，部 j 的点自身无条件保留，能从异部点直接读出到 j 的邻居数 |
| 三部三角形支撑，全正 | 恰好是不形成三角形的插入 | 侧边只需一个见证，见 [Part.rigid](Lean/Multipartite/PartProfile.lean) |
| 多部三角形支撑，p≥4，全正 | 即使只生一个极大团也可能冻结或解冻 | [单团新生变化位 P 完全](docs/ONE-BIRTH.md#static)，早期归约见 [PartCircuit.edgeFlag](Lean/Multipartite/PartCircuit.lean) |
| 多部三角形支撑，允许零坐标 | 恰好是不形成三角形的插入 | 只打开第三部 j 的阈值，见证的另两条边都接触 j，免于该要求，故可读出原始分部支撑 |

证明最后一行的必要性时，若插入 xy 形成 xyz，则旧边 xz 对 y 所在部的支撑增加，完整向量必须变化。反过来，没有新增三角形时，任何旧边的见证表都完全不变，新边也无法参与旧见证，因此每种阈值下的旧解都相同。其一般原理是，若某坐标上的每个见证仅依赖免于此坐标约束的对象，就可单独开启该坐标测得原始支撑。对固定候选见证清单，在单调插入下连见证集合本身也被冻结，见 [ProfileAxis.slice 和 rigid](Lean/Multipartite/ProfileAxis.lean)。三部全正和任意部数非负的 Truss 变化位均在 AC⁰，可在线 O(√N) 摊还维护，OMv 下指数匹配。

<a name="dimension"></a>

### 部数也作为输入

对于全正阈值，固定部数的 P 上界依赖于穷举所有向量。[维度与极大边界](docs/DIMENSION.md)给出不同的分类，适用于多部核及多部 Truss。下表的变化只计更新前已经存在的对象。

| 任务 | 固定 p≥4 | 可变 p |
|---|---|---|
| 指定一个向量及对象，判断是否存活 | P 完全 | P 完全 |
| 补一条边后，指定对象或全图有无完整标签变化 | P 完全 | NP 完全，以 p 参数化为 W[P] 完全 |
| 所有旧标签是否冻结 | P 完全 | coNP 完全 |
| 数新增的阈值向量、极大向量的新生或失效 | 多项式时间 | 各 #P 完全 |

即使最多一个对象改变，搜索发生变化的阈值仍然困难。三部以上、部数可变的核实例中，一次插边只新增一个极大团，某一点却可以新增 2^k 个极大向量并失去 k·2^(k−1) 个，p=4k+2。Lean 核验见 [ProfileLogic](Lean/Multipartite/ProfileLogic.lean)、[ProfileCode](Lean/Multipartite/ProfileCode.lean)、[ProfileSAT](Lean/Multipartite/ProfileSAT.lean)、[ProfileFront](Lean/Multipartite/ProfileFront.lean)。

## 符号图的负支撑上限

[非单调符号图定理与核验](docs/SIGNED.md)保留正支撑下限 k，给负度或非平衡三角形数设置上限 r。Core 选点，Truss 选边。允许不连通。以下为固定 k≥2、r≥0，动态输入是一张图与一条正边插入，包括预处理时间。极大性按包含关系。

| 图型与对象 | 静态 | 一次更新 | 并行 |
|---|---|---|---|
| 负度受限 Core | 非空 NP 完全，极大性 coNP 完全 | 新生存在、失效存在均 Σ₂ᴾ 完全 | 可行性 AC⁰，左列困难判定进入 NC 将推出 P=NP |
| 非平衡支撑受限 Truss | 非空 NP 完全，极大性 coNP 完全 | 新生存在 NP 完全，失效存在 Σ₂ᴾ 完全 | 同上 |

两行中指定对象的可能成员位变化均 DP 完全，失效极大解数均 #·DP 完全。每个新生解至多包含一个旧极大解，因此失效数不超过新生数。下界的 Core 宿主保持全部正负度双下限标签，只生一个极大平衡团。Truss 宿主保持旧边的平衡支撑层号，只生 k 个极大平衡团。k≤1 时非空、可能成员和极大性验证均在 AC⁰。Lean 入口见 [SignedRing](Lean/Signed/SignedRing.lean)、[SignedSeal](Lean/Signed/SignedSeal.lean)、[SignedCNF](Lean/Signed/SignedCNF.lean)、[SignedQuant](Lean/Signed/SignedQuant.lean)、[SignedBranches](Lean/Signed/SignedBranches.lean)。

**负见证参数。** b 计负边数或非平衡三角形数。按 b 枚举排除对象给出 FPT 算法。r=0、k≥1 时，在一般输入上静态极大解数以及一次正边插入的新生数、失效数的精确最大值为 Core 的 2^b、Truss 的 3^b。两种变化数可以同时达到上界。k≥2 时加上前述冻结限制仍可同时达到，唯一例外是 b=0 的 Core，此时极大解不变。见[极值证明](docs/SIGNED.md#7-以负见证数为参数的算法和精确极值)、[形式化上界](Lean/Signed/SignedBudget.lean)及[实现](scripts/signed_enum.py)。

<a name="cliques"></a>

## Hereditary structures 与动态解族

| 图型与对象 | 静态存在性 | 动态存在性与枚举 | 并行存在性 | 证据 |
|---|---|---|---|---|
| 无向 Clique | NP 完全 | 三角形存在下界，指数变化 | 固定 AC⁰ | R2，P H |
| 有向双向团、传递锦标赛 | 各 NP 完全 | 三点存在下界，指数变化 | 固定 AC⁰ | P H |
| 二部 (p,q)-Biclique | NP 完全 | (2,2) 存在下界，指数变化 | 固定 AC⁰ | R3，P I |
| 多部团 | 部数可变时 NP 完全 | 三部三点存在下界，指数变化需部数可变 | 固定 AC⁰ | P H |
| 时序团 | 指定交图与每窗频次区间团均 NP 完全 | 三点存在下界，指数变化 | 固定大小和频次 AC⁰ | P D、H，L [SpanDelta](Lean/Temporal/SpanDelta.lean) |
| 平衡团 | NP 完全 | 三点存在下界，指数变化 | 固定 AC⁰ | L SignedMax，P H |
| r 均匀超团 | NP 完全 | r+1 点存在下界，三重冻结下指数变化 | 固定 AC⁰ | P J，[冻结证明](docs/UNIFORM-SEAL.md)，L UniformParts |

<a name="fixed-size"></a>

**共同上界。** 给定顶点集合可在多项式时间验证，平衡性可猜测两色标记，传递性可猜测线性序。固定大小时对所有不同顶点元组和标记、次序做 OR，每项只需 AND 检查所需关系及禁止关系。枚举全部极大解的朴素算法检查所有子集并尝试单点扩张。这里各族均遗传，故没有单点扩张就已极大。二部团按闭合双岸计，允许空岸。用相同方法比较两快照可在 2^n·poly(N) 时间报告对称差。对固定部数 p 的多部图，枚举至多 (n+1)^p 种选择即可。

<a name="clique-transfer"></a>

**R2 与 H。** 由 [Karp 的 CLIQUE 归约](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/karp.pdf) 出发。互逆双弧编码双向团，按固定全序从小到大定向编码诱导传递锦标赛。全正边编码平衡团，每点独占一部编码可变部数的多部团，时间复制见 D。以上变换逐集合保留可行性与极大性。动态存在性用矩阵的行、列和一点 z 组成三部图。Mᵢⱼ=1 时连行列，向量置位时连接 z 与相应行、列。存在三角形恰当 uᵀMv=1。每对至多 O(d) 次插入，答案读出后按[分离三](docs/MATRIX.md)回滚，N=O(d²)。这里要求每个输入都有时间保证。指数变化取 r 个三点独立部和两个单点部，跨部全连但缺两个单点间的边。补边后新生 3^r 个极大团。双向团可预置一向弧，只补反向弧。原论文更强的双插入冻结极值也传至双向团的双弧批次、全正平衡团及指定交图，按允许的编码快照计预算。

<a name="biclique"></a>

**R3 与 I。** 令 p=q 即包含 [Balanced Complete Bipartite Subgraph](https://cgi.di.uoa.gr/~vassilis/co/biclique.pdf) 的 NP 完全特例。该文引言回顾平衡判定，正文的优化目标是边数。

**静态直接归约。** 取 [CLIQUE](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/karp.pdf) 实例 (G,k)，有 n 个点。只需考虑 2≤k<n，其余情况可直接判定。左岸放 G 的点，右岸放 G 的边，点与边不关联时连线。取 p=n−k、q=k(k−1)/2。若有 k 点团，左选团外全部点，右选团内全部边，得到 p×q 矩形。反向看，所选的 q 条边必须全部落在未选的 k 个点上，故恰好填满所有点对。令 h=max(p,q)，左岸补 h−p 个全邻接点，右岸补 h−q 个全邻接点，两组新点也跨岸全连。原矩形能扩成 h×h，任一 h×h 矩形至少留下 p 个原左点和 q 个原右点。由此平衡情形同样 NP 困难。构造可按编号用对数空间输出，猜两岸后逐对检查给出 NP 上界。

**动态与输出。** 从 H 的三部矩阵图出发，将每条行列边细分一次，z 与细分点同岸。任意两个细分点至多共享一个邻居，故四圈必含 z，恰对应原三角形。指数变化用 r 对顶点的皇冠图（完全二部图去掉完美匹配），再加一对互不相邻但与其余异岸点全连的顶点。补上这一对后，每个闭合解含两新端点，并从每对旧顶点中恰选一个，共 2^r 个新解。

<a name="hyperclique"></a>

**J。** 先看 r=3。 对目标大小至少 3 的 CLIQUE 实例，把每个三角形写成超边。一个至少三点的集合是超团当且仅当每对点相邻。动态另用四部 {a}、{z}、行、列。对 Mᵢⱼ=1 预置 aij 和 zij，向量开关分别插入 azi、azj。四点完整超图必须每部一点，故答案为 uᵀMv。

对任意固定秩 r≥3，静态把普通图所有 r 点团写成超边。目标大小小于 r 的 CLIQUE 实例可直接判定。动态给上述四部再加 r−3 个单点部。原三元组都加上全部新点，另对每个 Mᵢⱼ=1 放入 {a,z,i,j} 加全部新点后去掉任一新点的 r 元组。每次向量开关仍只插入一条超边。所有边跨部，r+1 点解必每部一点，逐面检查得同一布尔积。

[三重冻结](docs/UNIFORM-SEAL.md)下，令 b 个部各有三点，另 r 个部中 j 个只有一点，其余各两点。对充分大的 b，单步可有 3ᵇ 个新生、j·3ᵇ 个失效，0≤j≤r。该构造的三类层号全都不变。一般插入在扩大点域后能原样保留全部变化并冻结三类层号，当且仅当不存在大小为 r 的失效解。

<a name="enumeration"></a>

**枚举与单侧分离。** [一次更新的枚举定理与证明](docs/ENUMERATION.md)区分静态枚举、只报新生、只报失效与联合报告。一次放宽禁止集合 E 后，每个失效解唯一对应一个新生解删去 E 中一点。因此联合报告只需在每个新生解旁检查 |E| 个候选。下表给出单次编辑、从显式输入起算的界。逆操作交换新生与失效。精确计数的 #P 完全性按多项式时间 Turing 归约。

| 图型 | 静态、新生和联合枚举 | 只报失效 | 失效存在性 | 静态数、新生数、失效数、变化总数 |
|---|---|---|---|---|
| 无向 | 多项式延迟 | 输出多项式将推出 P=NP | NP 完全，即使核与旧边层号都冻结 | #P 完全 |
| 有向双向团、诱导传递锦标赛 | 多项式延迟 | 同上 | NP 完全 | #P 完全 |
| 闭合二部，允许空岸 | 多项式延迟 | 多项式延迟 | AC⁰ | #P 完全 |
| 多部，部数可变 | 多项式延迟 | 输出多项式将推出 P=NP | NP 完全 | #P 完全 |
| 指定交图 | 多项式延迟 | 同上 | NP 完全 | #P 完全 |
| 平衡团 | 多项式延迟 | 同上 | NP 完全 | #P 完全 |
| 三均匀超团 | 前 k 项累计 poly(N)·(k+1)² | 同上 | NP 完全 | #P 完全 |

上述多项式延迟算法均用多项式空间。三均匀算法保存已见解。固定秩超团的单次联合枚举与有界秩极小横截集枚举在多项式延迟上等价，见[定理 6](docs/ENUMERATION.md#超团与有界秩横截集)。所有行验证给定极大解的变化都在 AC⁰。四均匀及以上的多项式延迟将推出[一般 CNF 的时间界](docs/RANK4.md)。[逐块选择测试](docs/FIBER-RANK.md#result)进一步把条件下界推进到秩三。固定 $r\ge3$ 的前 $k$ 项累计时间为 $\operatorname{poly}(N)(k+1)^{r-1}$，在任意宽度 CNF 弱 SETH 下，输出总数的指数也不能降到 $r-1$ 以下。[冻结单次插入](docs/FIBER-RANK.md#transfer)同样适用。

**普通图与三均匀超图取交。** [两参数定理](docs/MASKED-PAIRS.md#result)把累计输出指数和并行预算界推广到不同大小的禁止集。只补一组不相交的点对也能使失效数等于满足赋值数，同时[冻结两种三角形支撑层号与核层号](docs/MASKED-PAIRS.md#freeze)。[文献对照](docs/PRIORITY.md#masked-pairs)

**有界编辑度的混合增删。** 固定均匀秩 $r\ge3$ 和单点编辑度上限，允许批次任意长。由[跨秩重叠引理](docs/EDIT-OVERLAP.md#overlap)，前 $k$ 项联合报告[累计时间](docs/EDIT-OVERLAP.md#prefix)为 $\operatorname{poly}(N)(k+1)^{r-1}$，空间为 $\operatorname{poly}(N)(k+1)$。下界沿用单条插入。[文献对照](docs/PRIORITY.md#edit-overlap)

**混合批次与两侧报告。** [扩张弧定理](docs/NET-ROUTE.md)在任意两份快照间以多项式延迟和空间联合报告普通团、平衡团、诱导传递锦标赛及区间团的净差。[并行预算查询](docs/NET-CAP.md)给闭合二部团 NC²，传递锦标赛 NC⁴，其余上述模型 NC³。见 [NetRoute](Lean/Enumeration/NetRoute.lean) 和 [NetSpan](Lean/Enumeration/NetSpan.lean)。对固定秩至少三的超团，[三重冻结下的向日葵批次](docs/SUN-BATCH.md)恰有一个新生，失效数可编码满足赋值数。二部闭合双岸允许空岸时，任意批次两侧各自都有多项式延迟和 AC⁰ 非空判定。单弧反转的传递锦标赛失效存在为 NP 完全。单边改号的平衡团失效存在在 AC⁰，失效数是否大于 1 为 NP 完全，双重冻结下仍成立。Lean 入口见 [NetDelta](Lean/Enumeration/NetDelta.lean)、[BiBatch](Lean/Enumeration/BiBatch.lean)、[SignEdit](Lean/Signed/SignEdit.lean)、[FlipSAT](Lean/Signed/FlipSAT.lean)、[FlipPeel](Lean/Signed/FlipPeel.lean) 和 [DenseSchedule](Lean/Enumeration/DenseSchedule.lean)。

**极大区间团。** [时序定理第 5 节](docs/TEMPORAL.md)另要求在每个连续 W 个时刻内各点对至少出现 γ 次，解的身份含区间。静态、新生与联合枚举均有多项式延迟和空间。一次插入的新生数 B 与失效数 L 满足精确界 L≤(3+min(γ,W−γ+1))B。即使旧事件 Core 和 Truss 的全部标签冻结且失效只因时间延长，失效存在仍为 NP 完全，计数为 #P 完全。任意 γ 可用 TC⁰ 验证，固定 γ 时在 AC⁰。见 [SpanSAT](Lean/Temporal/SpanSAT.lean) 和 [TimeGaps](Lean/Temporal/TimeGaps.lean)。

## 跨阶统一结论

[有限局部优化](docs/FACE-BRANCH.md#result)与[跨阶隔离定理](docs/RANK-ISOLATION.md#theorem)同时覆盖 $\omega\le s$ 的普通图、任意均匀秩及多部限制，包含顶点对象。普通二核有 L 算法。其余固定 $k\ge2$ 的目标在首次晋升预算上即有单步 P 完全和在线条件下界。支撑二时还能[同时达到每阶最小新增量](docs/RANK-ISOLATION.md#profile)，并[冻结其他坐标](docs/RANK-ISOLATION.md#freeze)。相邻阶有[覆盖数和支撑上限](docs/FACE-BRANCH.md#width)的联合限制。[两点独立覆盖的在线分界](docs/HUB-ONLINE.md#history)解决了每步至多一次失效、每边至多两个三角形、只在全冻结历程计时的问题。第二层变化位最坏 O(1)，完整层号变化位有 OMv 条件平方根障碍。

<a name="open"></a>

## 仍需闭合的缺口

[顶层见证的最优预算](docs/FACE-BRANCH.md#local)已有有限精确刻画。[普通图](docs/FACE-GROWTH.md#result)已得到所有固定支撑的最终增长率。最早稳定起点、部分小阶精确值和 $q\ge3$ 时[两段区间](docs/FACE-GROWTH.md#closed)以外的一般闭式仍有缺口。[多部稳定定理](docs/FACE-KERNEL.md#result)的最早起点和 $t>p$ 时常数的一般闭式未知。仍需形式化物理截面和粘合构造，推广[二项式支撑的逐阶新增量](docs/FACE-PACKING.md#rigid)。同一见证阶的更大对象已有[任意阶差的冻结证明](docs/FACE-COPIES.md#compression)。支撑三、阶差至少二时，[全秩公式](docs/FACE-CRITICAL.md#result)已闭合。[一般秩分量计数](docs/FACE-COMPONENTS.md#lean)已形式化。[相邻阶](docs/FACE-PACKING.md#rigid)已得到 $w\ge d+2$ 的一般公式。对 $2\le w\le p$，[替换定理](docs/FACE-SWAPS.md#result)给出任意支撑下的均匀增长率及 $w-1\mid d+1$ 时的精确值。尚需求 $2<w<d+2$ 且 $w-1\nmid d+1$ 时的一般精确值、传递锦标赛奇数支撑下的[精确增长率](docs/FACE-LEVELS.md#rate)，并检验[填充压缩](docs/FACE-PACKING.md#audit)能否越过密度条件。[同步点集](docs/FACE-HISTORY.md#mask)已处理多时刻见证的去重。对要求连续多窗满足频次或按有向角色去重的规则，仍需找出可保留真实更新代价的局部构造。

1. [有限字长归约](Lean/Online/WordDriver.lean)已覆盖普通 Core、三角形 Truss、蝴蝶 Bitruss 和恰生两个极大团的 Truss。仍需验证从矩阵一致生成源表的时间、通用机器编译，以及其余图型的操作布局。表格中的复杂度类与 OMv 条件排除仍属纸笔结论。
2. 形式化时序网格粘合与区间枚举器到抽象调度的对应，[多槽滑窗](docs/WINDOW-FOLD.md#cost)已给出多项式半径和速率的联合条件指数，还需匹配低速率的上界，分类对数至次多项式带宽间的并行复杂度。符号图负上限模型仍需形式化圆柱几何，区分连通与不连通解，以及分析已给出旧解表的更新成本。
3. 缩小更新与查询上界和条件排除区域的间隙，包括进一步优化二部蝴蝶支撑 2 的次平方根摊还上界。三新生、零失效的整层维护已[条件排除次平方根最坏单步时间](docs/BITRUSS-PEAK.md#lower)，稀疏图的最坏指数能否降到 1/2 仍待解决。静态和单条插入的[累计输出指数](docs/FIBER-RANK.md#result)在一般 CNF 弱 SETH 下已匹配。[有界编辑度混合批次](docs/EDIT-OVERLAP.md#prefix)已达到累计指数 $r-1$，空间关于已报告数量线性。对[不同大小的禁止集](docs/MASKED-PAIRS.md#threshold)，[多项式空间重放与遮蔽乘积](docs/RANK-STREAM.md)给出候选改进，按一般 CNF 弱 SETH 匹配最坏底数。还需独立复核两参数的联合紧性、输入规模多项式次数对编辑度的依赖，形式化渐近空间与延迟分析。[增长编辑度](docs/EDIT-GROWTH.md#transfer)已在一般 CNF 弱 SETH 下得到常数与无界的分界。只用 SH 时，还需处理低于任意对数正幂的增长。固定预算已降至[常数深度](docs/KNOWN-GAP.md#apply)，多项式预算仍待优化。
