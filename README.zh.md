# 凝聚子图复杂度理论

[English](README.md) · **中文版**　|　[核](#core) · [Truss](#truss) · [团](#clique) · [枚举](#enumeration) · [论文](#papers) · [专题证明](docs/README.md) · [复验](#verify)

如果每个点的核数和每条旧边的 Truss 层号都保持不变，极大团族还能变化多大？反过来，即使一整段更新都没有改变旧标签，**判定是否发生变化**需要多少时间？

[原稿](paper/main.pdf)从插边出发回答第一个问题。下面用**七种图型、三类结构、静态与动态及并行三个维度**组织后续研究。点击表格中的结论可直接跳转到证明。另有[定理与 Lean 对照表](THEOREMS.md)和[形式化源码目录](Lean/README.md)。

| 从问题出发 | 证明入口 |
|---|---|
| 两次插边能否达到双重冻结下的极值？ | [精确界与反向分离](#papers) · [Lean 证明](Lean/Extremal/SaturationExact.lean) |
| 零变化的更新为什么仍然可能很难？ | [在线归约](docs/ONLINE.md) · [有限字长 RAM](docs/WORDRAM.md) |
| 新生三个与四个闭合二部团有何差别？ | [支撑 2 的在线算法](docs/BISTREAM.md) · [四次新生的归约](docs/BIPARTITE.md#switch) |
| 如果只想知道哪些旧解失效？ | [失效与联合报告](docs/ENUMERATION.md#loss) · [混合批次](docs/NET.md) |

### 如何读表

- **静态与并行**针对同一判定问题。剥离类给定阈值，问指定对象是否存活。完整分解至少能回答这个问题。[P 障碍](ATLAS.md#models)表示若有一致 NC 算法则 P = NC。另见[剥离的通用工作量与深度上界](ATLAS.md#peeling-cost)。
- **动态**采用多项式预处理后的确定性精确在线插入模型。**零变下界**表示对任意固定 ε > 0，即使只在旧标签全程冻结的序列上要求速度，也不能同时达到更新 $O(N^{1/2-\varepsilon})$ 和末次查询 $O(N^{1-\varepsilon})$。**存在下界**用同一对指数排除小结构存在性查询，不加冻结条件。两者都以 [OMv 猜想及 OuMv 定理 2.7](https://arxiv.org/pdf/1511.06773#page=14) 为前提。N 计顶点与关系记录总数上界。**变化位**只问任一旧对象的成员位或标签有无变化。
- 每格链接给出证明或归约。最右列列出部分 Lean 引理及相关论文，文献有时只提供模型或出发问题。[详细总表](ATLAS.md)给出各项参数域、归约与[开放问题](ATLAS.md#open)。

<a name="core"></a>

## 1. 核 Core

顶点能否留下取决于有多少邻居也能留下。有向图和多部图同时检查多项要求。时序行把每次接触作为独立的剥离对象。

| 图型 | 静态成员判定 | 动态维护 | 并行 | Lean 与文献 |
|---|---|---|---|---|
| 无向 | [2 为 L 完全](docs/BIPARTITE.md#low) · [3 为 P 完全](ATLAS.md#core-hardness) | [2 多对数](docs/BIPARTITE.md#low) · [3 零变下界](docs/ONLINE.md#hosts) | [2 在 NC²](docs/BIPARTITE.md#low) · [3 有 P 障碍](ATLAS.md#core-hardness) | [Lean](Lean/Peeling/SilentCore.lean) · [Anderson–Mayr][am] · [Couto–Fernandes][cf] |
| 有向 | [入出 (3,3) 为 P 完全](ATLAS.md#directed) | [零变下界](ATLAS.md#directed) | [P 障碍](ATLAS.md#directed) | [Lean](Lean/Directed/DirectedFreeze.lean) · [出发问题][cf] |
| 二部 | [一岸为 1 在 AC⁰，(2,2) 为 L 完全](docs/BIPARTITE.md#low) · [其余正阈值对 P 完全](docs/BIPARTITE.md#core) | [(2,2) 多对数](docs/BIPARTITE.md#low) · [高阈值对零变下界](docs/BIPARTITE.md#core) | [低阈值在 NC²](docs/BIPARTITE.md#low) · [高阈值有 P 障碍](docs/BIPARTITE.md#core) | [Lean](Lean/Bipartite/BiCoreBoundary.lean) · [命题 6][cf] |
| 多部 | [三部 (1,1,2) 为 P 完全](docs/POSITIVE.md#core) | [全正标签零变下界](docs/POSITIVE.md#time) | [P 障碍](docs/POSITIVE.md#core) | [Lean](Lean/Multipartite/PartCircuit.lean) · [电路问题][cvp] |
| 时序 | [半径 ≥1 时第 2 层 NL 完全](docs/TEMPORAL.md#reachability) · [≥3 为 P 完全](docs/TEMPORAL.md#core) | [全半径零变下界](docs/TEMPORAL.md#time) | [2 在 NC²](docs/TEMPORAL.md#reachability) · [≥3 有 P 障碍](docs/TEMPORAL.md#core) | [Lean](Lean/Temporal/TimeWire.lean) · [事件模型][events] |
| 符号 | [正负度双下限 (3,1) 为 P 完全](ATLAS.md#signed) | [零变下界](ATLAS.md#signed) | [P 障碍](ATLAS.md#signed) | [Lean](Lean/Multipartite/ProfileAxis.lean) · [另见负度上限][caps] |
| 均匀超图 | [诱导超边度 ≥2 为 P 完全](docs/UNIFORM.md#core) | [仅新生一个超团时的零变下界](docs/UNIFORM.md#time) | [P 障碍](docs/UNIFORM.md#results) | [Lean](Lean/Peeling/GateFamily.lean) · [电路问题][cvp] |

<a name="truss"></a>

## 2. 边支撑 Truss

一条边存活需要足够多的完整局部结构，参与支撑的其他边也必须存活。表中直接用支撑数作阈值。例如三角形支撑 3 对应加二惯例中的 5-Truss。

| 图型 | 静态成员判定 | 动态维护 | 并行 | Lean 与文献 |
|---|---|---|---|---|
| 无向 | [三角形支撑 3 为 P 完全](docs/MATRIX.md#triangle) | [每步只生两个团，变化位仍有零变下界](docs/ONLINE.md#two) | [P 障碍](docs/MATRIX.md#triangle) | [Lean](Lean/Online/TwoBirthOnline.lean) · [命题 4][cf] |
| 有向 | [环流 (3,3) 为 P 完全](ATLAS.md#directed) | [零变下界](ATLAS.md#directed) · [无反向弧版本](ATLAS.md#oriented) | [P 障碍](ATLAS.md#directed) | [Lean](Lean/Directed/Layers.lean) · [D-Truss 模型][directed] |
| 二部 | [蝴蝶 1 在 AC⁰](docs/BIPARTITE.md#one) · [≥2 为 P 完全](docs/BIPARTITE.md#ladder) | [零变下界](docs/BIPARTITE.md#switch) · [第 2 层变化位分界](docs/BISTREAM.md) | [1 在 AC⁰](docs/BIPARTITE.md#one) · [≥2 有 P 障碍](docs/BIPARTITE.md#ladder) | [Lean](Lean/Bipartite/BiStreamReplay.lean) · [OMv][omv] |
| 多部 | [四部 (1,1,2,1) 为 P 完全](docs/POSITIVE.md#truss) | [零变下界](docs/POSITIVE.md#time) · [三部变化位 O(√N)](docs/POSITIVE.md#flag) | [成员判定有 P 障碍](docs/POSITIVE.md#truss) · [三部变化位在 AC⁰](docs/POSITIVE.md) | [Lean](Lean/Multipartite/PartCone.lean) · [电路问题][cvp] |
| 时序 | [半径 ≥2、支撑 ≥2 为 P 完全](docs/TEMPORAL.md#truss) | [全半径零变下界](docs/TEMPORAL.md#time) | [P 障碍](docs/TEMPORAL.md#truss) | [Lean](Lean/Temporal/TimeTiles.lean) · [事件模型][events] |
| 符号 | [平衡三角形支撑 3 为 P 完全](ATLAS.md#signed) | [零变下界](ATLAS.md#signed) · [单边改号](docs/RESIGN.md#three) | [P 障碍](ATLAS.md#signed) | [Lean](Lean/Signed/SignCover.lean) · [出发问题][cf] |
| 均匀超图 | [单纯形](docs/UNIFORM.md#simplex)与[交集三角形](docs/UNIFORM.md#intersection)在支撑 ≥2 时均 P 完全 | [仅新生两个或一个超团时的零变下界](docs/UNIFORM.md#time) | [均有 P 障碍](docs/UNIFORM.md#results) | [Lean](Lean/Hypergraph/RankLift.lean) · [交集模型][hyper] |

**同一结构，任务不同，分界也不同。** 每步至多新生三个闭合二部团且无失效时，[支撑 2 的变化位](docs/BISTREAM.md)在所有合法序列上可用摊还 $O(N^{35/72}\log N)$ 时间维护。[四次新生](docs/BIPARTITE.md#switch)已足以触发条件平方根下界。如果问的是**任意层号**有无变化，两次新生就够了。见[参考实现](scripts/bitruss_stream.py)。

<a name="clique"></a>

## 3. 团 Clique

静态列问是否存在达到目标大小的团，大小是输入的一部分。并行列固定目标大小。动态列问指定的**小结构**是否存在，单独计算极大解的输出代价。

| 图型 | 静态存在性 | 动态存在下界 | 并行存在性 | 归约起点与相关工作 |
|---|---|---|---|---|
| 无向 | [团 NP 完全](ATLAS.md#clique-transfer) | [三角形](ATLAS.md#clique-transfer) | [固定大小在 AC⁰](ATLAS.md#fixed-size) | [Karp][karp] · [动态维护][mc] |
| 有向 | [双向团、诱导传递锦标赛均 NP 完全](ATLAS.md#clique-transfer) | [三点](ATLAS.md#clique-transfer) | [固定大小在 AC⁰](ATLAS.md#fixed-size) | [Karp][karp] · [枚举](docs/ENUMERATION.md#delay) |
| 二部 | [(p,q) 二部团 NP 完全](ATLAS.md#biclique) | [四圈](ATLAS.md#biclique) | [固定双岸大小在 AC⁰](ATLAS.md#fixed-size) | [平衡二部团][bi] · [动态维护][mb] |
| 多部 | [部数可变时 NP 完全](ATLAS.md#clique-transfer) | [三部三角形](ATLAS.md#clique-transfer) | [固定大小在 AC⁰](ATLAS.md#fixed-size) | [Karp][karp] |
| 时序 | [指定交图](ATLAS.md#intersection)与[每窗频次区间团](docs/TEMPORAL.md#clique)均 NP 完全 | [三角形](ATLAS.md#clique-transfer) | [固定大小与频次在 AC⁰](docs/TEMPORAL.md#clique) | [Lean](Lean/Temporal/SpanDelta.lean) · [窗口模型][window] |
| 符号 | [平衡团 NP 完全](ATLAS.md#clique-transfer) | [平衡三角形](ATLAS.md#clique-transfer) | [固定大小在 AC⁰](ATLAS.md#fixed-size) | [Lean](Lean/Signed/SignedMax.lean) · [Karp][karp] |
| 均匀超图 | [固定秩 r ≥ 3 时 NP 完全](ATLAS.md#hyperclique) | [r+1 点](ATLAS.md#hyperclique) | [固定大小在 AC⁰](ATLAS.md#fixed-size) | [Karp][karp] · [三重冻结](docs/UNIFORM-SEAL.md#exponential) |

<a name="enumeration"></a>

## 4. 极大解、计数与模型变体

**极大**指不能再扩张，**最大**指规模达到最优。一次插入可能带来指数多个极大解。枚举延迟要同时控制首次输出、相邻输出和结束等待的时间。

| 问题 | 结论与证明 | 代码或论文 |
|---|---|---|
| 同时报新生与失效 | 上述普通图类有[多项式延迟](docs/ENUMERATION.md#delay)。[三均匀超团](docs/ENUMERATION.md#rank-three)已有累计时间界，多项式延迟仍开放。 | [代码](scripts/enumerate_delta.py) · [Cohen–Sagiv][enum] |
| 只报失效 | 无向图双重冻结下，[失效存在仍为 NP 完全](docs/ENUMERATION.md#loss)。[允许空岸的闭合二部团](docs/ENUMERATION.md#biclique)可用 AC⁰ 判定、多项式延迟枚举。 | [Lean](Lean/Enumeration/FrozenLoss.lean) · [二部团][mb] |
| 比较混合批次或时间区间 | [闭合二部团任一侧都有多项式延迟](docs/NET.md#biclique)。[区间团](docs/TEMPORAL.md#delay)有联合多项式延迟。 | [批次代码](scripts/net_delta.py) · [区间代码](scripts/time_clique.py) |
| 统计变化数 | [多项式时间图灵归约下的 #P 完全性](docs/ENUMERATION.md#count) · [高秩超团的延迟推论](docs/RANK4.md) | [Lean](Lean/Enumeration/SelectorPadding.lean) |
| 改变模型 | [可变部数](docs/DIMENSION.md) · [负支撑上限](docs/SIGNED.md) · [单边改号](docs/RESIGN.md) | [Lean](Lean/Multipartite/ProfileSAT.lean) · [符号模型][caps] |

<a name="papers"></a>

## 论文与证明范围

**[Two Edges Suffice — Maximal-Clique Changes under Frozen Core and Truss Labels](paper/main.pdf)**<br>
Anxin Tian、Huiwen Yang · 香港科技大学<br>
[LaTeX 源码](paper/main.tex) · [逐定理 Lean 链接](THEOREMS.md) · [按主题查阅外部文献](docs/REFERENCES.md)

当 n ≥ 9 且允许至少两次插边时，双重冻结下的精确极值是 **5g(n−3)**，其中 g 是 Moon–Moser 极值函数。[两条相邻插边可达到极值](Lean/Extremal/Tight.lean)。反向看，单次插边只改变一个极大团时，[所有旧边层号保持不变](Lean/Separation/JointThreshold.lean)。两个团变化就能在核数冻结时伴随平方量级的旧边升层，包括[两增零失](Lean/Separation/TwoNew.lean)和[一增一失](Lean/Separation/CascadeCount.lean)。

PDF 还涵盖二部图编辑和有向图七层构造。更广的复杂度分类收录于专题研究笔记。Lean 核验给定前提下的有限定理，复杂度类、渐近代价和外部假设须结合对应论证阅读。本项目使用 AI 辅助研究和写作，尚未经同行评议，不作优先权声明。

<a name="verify"></a>

## 复验

安装 [elan](https://github.com/leanprover/elan)、Bash 和 Python 3 后，在仓库根目录运行以下命令。

```sh
bash scripts/check.sh
python3 -B scripts/check_guide.py
python3 -B scripts/check_bitruss_stream.py
```

[Lean 4.19.0](lean-toolchain) · [154 个模块](lakefile.toml) · [441 个审计入口](Audit.lean) · [全部复验与论文构建](scripts/README.md)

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
