# Proof notes · 专题证明

[English matrix](../README.md) · [中文矩阵](../README.zh.md) · [完整总表](../ATLAS.md) · [论文来源](REFERENCES.md) · [Lean](../Lean/README.md) · [复验](../scripts/README.md)

[输入空间、重放与遮蔽代价](RANK-STREAM.md) · [验证套件](../artifacts/README.zh.md)

The [manuscript](../paper/main.pdf) establishes a separation between label changes and solution counts. The notes here extend that question to decision, maintenance and enumeration. Start with a row below. The two proof columns separate general mechanisms from their applications.

[原稿](../paper/main.pdf)研究标签变化与解族变化的分离。这里进一步区分从显式输入做一次判定、预处理后连续维护、逐项枚举变化三种任务。每行给出一个问题和对应证明的阅读顺序。

| Question · 问题 | First argument · 起点 | Extensions · 延伸 |
|---|---|---|
| Independent probes · 独立位 | [分类表](CUBE-DEPTH.md#result) · [正公式](CUBE-DEPTH.md#formula) · [七种宿主](CUBE-DEPTH.md#hosts) | [范围](CUBE-DEPTH.md#scope) · [核查](PRIORITY.md#cube-depth) |
| Adaptive depth · 不限轮数 | [阈值](CHAIN-DEPTH.md#gate) · [精确深度](CHAIN-DEPTH.md#cost) · [同图](CHAIN-DEPTH.md#host) | [范围](CHAIN-DEPTH.md#scope) · [核查](PRIORITY.md#chain-depth) |
| Core forests · 核层森林 | [充要性](CORE-FOREST.md#image) · [限轮](CORE-FOREST.md#clock) · [同图](CORE-FOREST.md#lift) | [范围](CORE-FOREST.md#scope) · [核查](PRIORITY.md#core-forest) |
| Shared inputs · 共用记录 | [四路实现](MENU-SHIFT.md#four) · [单记录](MENU-SHIFT.md#degree) | [证明范围](MENU-SHIFT.md#scope) · [核查](PRIORITY.md#menu-shift) |
| Rounds · 限轮查询 | [层级与记录数](BATCH-GAME.md#result) · [顺序](BATCH-GAME.md#slots) | [证明范围](BATCH-GAME.md#scope) · [核查](PRIORITY.md#batch-game) |
| Exact recovery · 精确恢复 | [团开关](EXACT-PROBES.md#result) · [轮数](EXACT-PROBES.md#rounds) | [代价](EXACT-PROBES.md#depth) · [核查](PRIORITY.md#exact-probes) |
| Layer selection · 选层 | [七图型](PROBE-COVER.md#result) · [核层报警](PROBE-COVER.md#alarm) | [代价](PROBE-COVER.md#cover) · [核查](PRIORITY.md#probe-cover) |
| Three counts · 三份计数 | [编码](THREE-PROFILES.md#code) · [端点](THREE-PROFILES.md#support) | [结论](THREE-PROFILES.md#result) · [核查](PRIORITY.md#three-profiles) |
| Directed · 弧预算 | [下界](ARC-BUDGET.md#merge) · [上界](ARC-BUDGET.md#degree) | [结论](ARC-BUDGET.md#result) · [核查](PRIORITY.md#arc-budget) |
| Record overlap · 超边交叠 | [下界](TRACE-BUDGET.md#cells) · [上界](TRACE-BUDGET.md#layout) | [精确区间](TRACE-BUDGET.md#result) · [核查](PRIORITY.md#trace-budget) |
| One record per input · 逐位一条 | [符号](SINGLE-INPUT.md#signed) · [双日期](SINGLE-INPUT.md#time) · [二部](SINGLE-INPUT.md#quota) | [判定与在线](SINGLE-INPUT.md#patterns) · [核查](PRIORITY.md#single-input) |
| Shared input cost · 总边数 | [上界](HIGH-CORE.md#lift) · [下界](HIGH-CORE.md#merge) | [事件转移](HIGH-CORE.md#time) · [核查](PRIORITY.md#high-core) |
| Full prior tables · 旧表是否冻结 | [两条边](STAR-PAIR.md#result) · [下界](STAR-PAIR.md#barrier) | [八种组合](STAR-PAIR.md#patterns) · [在线](STAR-PAIR.md#online) · [核查](PRIORITY.md#star-pair) |
| One edit list, three answers · 同图三路 | [同时实现](CAUSES.md#shared) · [七类图](CAUSES.md#models) | [小表](CAUSES.md#result) · [在线](CAUSES.md#online) · [核查](PRIORITY.md#causes) |
| Which peer labels suffice? 标签与方向 | [逐项判据](TAG-CHANNELS.md#result) · [远端指定查询](TAG-CHANNELS.md#remote) | [任意正环流配额](ROLE-CONE.md#result) · [完整旧表](ROLE-CONE.md#table) |
| Which rank matters? 冻结哪一阶？ | [两种读数](FROZEN-RANK.md#result) · [升秩](FROZEN-RANK.md#lift) | [索引](FROZEN-RANK.md#index) · [任意阶差的剥离界](FROZEN-RANK.md#peel) |
| Seven Core thresholds · 七类核 | [同邻点](CORE-CHANNELS.md#result) · [静态与并行](CORE-CHANNELS.md#one) | [多需求](CORE-CHANNELS.md#typed) · [时序](CORE-CHANNELS.md#time) · [English](../THEOREMS.md#channels) |
| One lower bound for three families? 三种结构共用一个下界？ | [路径矩阵](PATH-MATRIX.md#result) · [负例](PATH-MATRIX.md#proof) | [Core](PATH-MATRIX.md#core) · [Truss](PATH-MATRIX.md#peel) · [Clique](PATH-MATRIX.md#birth) · [English](../THEOREMS.md#oracle) |
| Can all higher ranks replace edges? 冻结高阶能替代边吗？ | [分界](PATH-PEEL.md#result) · [路径](PATH-PEEL.md#tree) | [静态快照归约](PATH-PEEL.md#snapshot) · [English proof](../THEOREMS.md#path) |
| Which supports matter? 冻结哪类团支撑有用？ | [一条不等式](FROZEN-ORDER.md#cut) · [共用剥离顺序](FROZEN-ORDER.md#reserve) | [多阶联合冻结](FROZEN-ORDER.md#hub) · [变阶下界](FROZEN-ORDER.md#growth) · [English](../THEOREMS.md#order) |
| What changes at budget one? 冻结哪一层才能加速？ | [单端传递](FROZEN-FLAG.md#trace) · [两种禁形](FROZEN-FLAG.md#dense) | [常数索引](FROZEN-FLAG.md#index) · [下界](FROZEN-FLAG.md#lower) · [English](../THEOREMS.md#flag) |
| Are there more than q births? 新生数是否超限？ | [链接](LINK-INDEX.md#link) · [极大面表剥离](LINK-INDEX.md#peel) | [常数延迟](LINK-INDEX.md#height) · [完整冻结](LINK-INDEX.md#freeze) · [English](../THEOREMS.md#links) |
| What survives repeated edits? 连续更新需要多少副本？ | [点名合成](TWIN-STREAM.md#copy) · [两道门槛](TWIN-STREAM.md#result) | [矩阵构造](TWIN-STREAM.md#matrix) · [全冻结与新生数](TWIN-STREAM.md#birth) · [English](../THEOREMS.md#stream) |
| Do other levels reveal the answer? 其他旧层会泄露答案吗？ | [完整旧表](PINS.md#result) · [蝴蝶](PINS.md#wing) · [交集](PINS.md#intersection) | [双需求](PINS.md#directed) · [English](../THEOREMS.md#pins) |
| How many twins suffice? 同邻点何时足够？ | [七类输入](CLONES.md#models) · [判定分界](CLONES.md#result) | [全层号冻结与计数](CLONES.md#facets) · [English](../THEOREMS.md#clones) |
| When does one old bit suffice? 一次查表何时足够？ | [同键替代](TAGGED.md#read) · [在线计数](TAGGED.md#online) | [二部 Core 到按键 Truss](TAGGED.md#hard) · [English](../THEOREMS.md#tags) |
| When does local support suffice? 局部支撑何时足够？ | [真实晋升](FACE-LIFT.md#result) · [旧支撑上限](FACE-LIFT.md#host) | [模型比较](FACE-LIFT.md#models) · [English](../THEOREMS.md#lift) |
| Can parts change the threshold exponentially? 分部会引起指数差距吗？ | [五圈乘积](FACE-PROFILE.md#separation) | [Lean](../Lean/Incidence/FacePentagons.lean) · [复验](../scripts/check_face_profile.py) |
| Which gaps share a constant? 哪些阶差共用常数？ | [支撑剖面](FACE-PROFILE.md#test) · [多项式起点](FACE-PROFILE.md#onset) | [双五圈分离](FACE-PROFILE.md#cycles) · [English](../THEOREMS.md#profile) |
| One arc, three ranks · 一条弧如何同时达到三个门槛？ | [宽度三的计数](FACE-LEVELS.md#uniform) · [中点引理](FACE-LEVELS.md#middle) | [有序乘积](FACE-LEVELS.md#rate) · [English](../THEOREMS.md#levels) |
| Why do equal widths separate? 同宽度为何指数分离？ | [替换下界](FACE-SWAPS.md#lower) · [取等结构](FACE-SWAPS.md#rigid) | [方向限制](FACE-SWAPS.md#directed) · [English](../THEOREMS.md#swaps) |
| Must ordinary graphs stabilize? 普通图何时也有固定增长倍数？ | [冲突组](FACE-GROWTH.md#groups) · [有限优化](FACE-GROWTH.md#kernel) | [阶差二](FACE-GROWTH.md#two) · [English](../THEOREMS.md#growth) |
| What if $d=1$? 单点支撑需要多少行？ | [交换](FACE-BALANCE.md#exchange) · [一般宽度下界](FACE-BALANCE.md#width) | [取等条件](FACE-BALANCE.md#two) · [English](../THEOREMS.md#balance) |
| Does width alone suffice? 宽度相同为何仍会分开？ | [支撑四跨图型表](FACE-FOUR.md#result) · [方向障碍](FACE-FOUR.md#gap) | [七点锦标赛](FACE-FOUR.md#seven) · [English](../THEOREMS.md#four) |
| How many rows can we omit? 最多能删多少行？ | [逐阶刚性](FACE-PACKING.md#rigid) · [集合填充](FACE-PACKING.md#packing) · [三种图型](FACE-PACKING.md#models) | [复杂度](FACE-PACKING.md#cost) · [English](../THEOREMS.md#packing) · [Lean](../Lean/Incidence/FacePacking.lean) |
| When does the minimum jump? 首次晋升的最少新生数何时跳变？ | [宽度分界](FACE-JUMP.md#result) · [四圈结构](FACE-JUMP.md#parity) | [Fano 构造](FACE-JUMP.md#plane) · [English](../THEOREMS.md#jump) · [Lean](../Lean/Incidence/FaceExact.lean) |
| What determines the minimum record arity? 哪种局部结构决定最小记录阶？ | [局部宽度](FACE-WIDTH.md#result) · [换秩](FACE-WIDTH.md#transfer) | [判据](FACE-WIDTH.md#test) · [接线](FACE-WIDTH.md#cost) · [English](../THEOREMS.md#width) |
| Why can support three save one birth? 支撑三何时可以少新生一个极大面？ | [临界计数与圈构造](FACE-CRITICAL.md#result) · [宽度三](FACE-ODD.md#columns) | [列合并与分量乘法](FACE-COMPONENTS.md#quotient) · [English](../THEOREMS.md#critical) |
| Same edit, different thresholds · 一次插入为何有四种门槛？ | [固定点集与定向图](FACE-ANCHOR.md#cut) · [三点冲突](FACE-ANCHOR.md#width) | [历史时刻](FACE-HISTORY.md#result) · [单事件归约](FACE-HISTORY.md#host) · [English](../THEOREMS.md#history) |
| When does the birth threshold follow a formula? 最小新生量何时可直接算出？ | [冲突对分支](FACE-CUBE.md#proof) · [6、7、8](FACE-CUBE.md#three) | [固定维数](FACE-KERNEL.md#pins) · [闭式](FACE-KERNEL.md#formula) · [English](../THEOREMS.md#kernel) |
| What if every color group has its own quota? 每组缺色的配额不同时怎么办？ | [两遍判据](QUOTA.md#test) · [替补](QUOTA.md#common) · [隔离](QUOTA.md#isolate) | [无界分离](QUOTA-COUNT.md#jump) · [重数投影](QUOTA-COUNT.md#star) · [English](../THEOREMS.md#quota) |
| Which maximal faces matter? 哪些极大面决定计算？ | [任意阶差的全 1 定理](GAP.md#result) · [不同阶的隔离](GAP.md#freeze) | [无全色新生](GAP-SHORT.md#result) · [图型分离](GAP-SHORT.md#cycle) · [English](../THEOREMS.md#gap) |
| Why do higher ranks freeze? 高阶对象为什么不会跟着晋升？ | [严格增长](FACE-COPIES.md#drop) · [共享替身](FACE-COPIES.md#compression) | [接线证明](FACE-COPIES.md#port) · [English](../THEOREMS.md#copies) |
| Can a single rank pair carry the computation? 其他阶全部冻结时，哪一阶可以计算？ | [顶点到高阶对象](RANK-ISOLATION.md#host) · [同时冻结](RANK-ISOLATION.md#freeze) | [每阶新增量](RANK-ISOLATION.md#profile) · [English](../THEOREMS.md#isolation) |
| When is the first promotion already P-complete? 首次晋升与计算困难何时重合？ | [局部最小值](FACE-BRANCH.md#local) · [指数界](FACE-BRANCH.md#count) | [最优预算接线](FACE-BRANCH.md#host) · [English](../THEOREMS.md#branch) |
| How many vertices meet every triangle? 覆盖全部三角形需要几个点？ | [两点与三点](HUBS.md) | [在线分界](HUB-ONLINE.md) · [单弧与跨图归约](HUB-TRANSFER.md) · [English](../THEOREMS.md#hubs) |
| When does an old table suffice? 何时只需查旧表？ | [带键边界](KEYED.md#port) · [三个门槛](PART-LINK.md#result) | [有限搜索](PART-LINK.md#examples) · [有向差距](PART-LINK.md#gap) · [English](../THEOREMS.md#part-link) |
| Can any positive Truss vector carry the computation? 能否任意指定目标向量？ | [新生预算](PART-BUDGET.md#result) · [三角形线路](PART-BUDGET.md#circuit) | [同时冻结](PART-BUDGET.md#freeze) · [English](../THEOREMS.md#part-budget) |
| Can one edit encode an entire support system? 一条插边能表达哪些支撑系统？ | [多需求、去重与接口](KEYED.md) | [一团新生的精确分界](ONE-BIRTH.md) · [English](../THEOREMS.md#universal) |
| What links peeling and maximal solutions? 几个新生极大面才可能打破冻结？ | [面关联图与分界定理](INCIDENCE.md) | [端口归约](PORTS.md) · [证明路线](INCIDENCE.md#plan) |
| How do types change the boundary? 同色替补为什么重要？ | [多项需求与整层重算](COLOR.md#pins) | [图与超图区别](COLOR.md#graph) · [匹配构造与归约](COLOR-HARD.md) |
| Which births matter? 首次解冻与局部判据失效有何区别？ | [三条分界与闭星](SHARP.md) | [匹配构造](ATTAIN.md) · [并行判据](SHARP.md#parallel) |
| Can Core simulate other peeling problems? 核怎样转移到边支撑？ | [Core → triangle / butterfly](MATRIX.md) | [有向与符号提升](../ATLAS.md#directed) |
| Can a zero-change sequence be hard? 零变序列为什么仍有下界？ | [向量开关、变化位和回滚](ONLINE.md) | [有限字长、读写与超时](WORDRAM.md) |
| When is a biclique change informative? 闭合二部团变化能限制哪些更新？ | [阈值分类与归约](BIPARTITE.md) | [支撑 2 的在线上界](BISTREAM.md) |
| What changes with dimension? 部数如何影响判定？ | [固定部数与全正标签](POSITIVE.md) | [可变维数与极大向量](DIMENSION.md) |
| How does the signed model matter? 正负号如何进入约束？ | [双下限](../ATLAS.md#signed) · [负支撑上限](SIGNED.md) | [单边改号](RESIGN.md) |
| When does time matter? 怎样保留事件或区间身份？ | [事件 Core 与 Truss](TEMPORAL.md) | [每窗频次区间团](TEMPORAL.md#clique) |
| What can one hyperedge change? 单条超边能改变多少解？ | [三种剥离](UNIFORM.md) | [三重冻结与极大超团](UNIFORM-SEAL.md) |
| Can losses be listed separately? 单侧报告与联合报告有什么差别？ | [一次编辑、枚举与计数](ENUMERATION.md) | [混合批次](NET.md) · [四均匀超团](RANK4.md) |
