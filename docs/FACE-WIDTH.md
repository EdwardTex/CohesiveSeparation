# 编辑点数与局部冲突宽度可以分开

[English](../THEOREMS.md#width) · [面关联图](INCIDENCE.md#model) · [支撑三公式](FACE-CRITICAL.md#result) · [Lean 换秩](../Lean/Incidence/FaceRecode.lean) · [复算](../scripts/check_face_width.py)

<a name="result"></a>

## 1. 同一种图、同一对阶，三个分界

固定简单 $p$ 均匀超图，插入一条缺失记录 $E$。可行面要求全部内部 $p$ 元组都存在。旧 $r$ 面进入第 $k$ 层，指它第一次能在每个对象都有至少 $k$ 个存活 $s$ 面作见证的最大集合中存活。见证要求其全部 $r$ 子面都在集合内。$B$ 数全部新生极大面，短面也计，$L$ 数失效。以下按点集计数。

把插入后的面族记为 $P$。固定 $E$ 后，只看能与 $E$ 同时出现的外部点集

$$F_E=\{U: U\cap E=\varnothing,\ E\cup U\in P\}.$$

这就是面复形中 $E$ 的链接。**局部冲突宽度**至多 $w$ 指每个不属于 $F_E$ 的外部点集，都含有一个至多 $w$ 点且不属于 $F_E$ 的子集。等价地，按包含极小的不可行集至多有 $w$ 点。与 $E$ 不相容的单点也允许存在。

固定 $p=4,r=5,s=7,k=3$，要求含 $E$ 的面至多七点。每行最小化满足该宽度上限的全部实例中的 $B$。

| 局部宽度上限 | 最少新生数 | 达到时的外部极大面 |
|---|---:|---|
| 2 | **7** | 七圈补图中的七个三角形 |
| 3 | **5** | 五圈的五个连续三点集 |
| 4 | **4** | 四点上的所有三点集 |

[复验](../scripts/check_face_width.py)分别从 76,796、61,056 和 48,734 条四元记录重建快照。每例只补一条四元记录，指定旧对象晋升且 $L=0$。这是三条最小预算的实现。单个实例达到预算时是否晋升，仍取决于外部支撑。

<a name="transfer"></a>

## 2. 任意支撑、任意阶差的换秩定理

固定 $2\le w\le p\le r<s,\ d=r-p,\ q=s-r,\ k\ge2$。设 $\beta_{p,w}(d,q,k)$ 是上述首次晋升最小预算，限制局部宽度至多 $w$ 且 $F_E$ 的面大小至多 $d+q$。无分部限制。记 $\beta_w$ 为[一般均匀秩的局部最优值](RANK-ISOLATION.md#theorem)，记录阶为 $w$，对象阶为 $w+d$，见证阶为 $w+d+q$。则

$$\boxed{\beta_{p,w}(d,q,k)=\beta_w(w+d,w+d+q,k).}$$

左侧若再要求全图最大面至多 $s$ 并且 $L=0$，最小值仍相同。右侧每个实例的局部宽度自动至多 $w$。两侧保留的是相同外部点集上的整个可行族、每阶新生面按外部大小的分布、全部极大面以及局部支撑测试。旧层号、失效和接线须另证，见[第 5 节](#cost)。

**第一步，把局部测试写在 $F_E$ 上。** 新生极大面与 $F_E$ 的极大面按去掉或添回 $E$ 一一对应。若旧对象晋升，[局部抽取](FACE-BRANCH.md#local)给出非空的活见证族。去掉 $E$ 后，每行有 $d+q$ 点，出现过的每个 $d$ 点子集至少有 $k$ 行覆盖。反向加回 $E$ 正好恢复只检查新对象的局部证书。这里双向等价的是证书，充分实现晋升需要接线。[Lean 计数与证书](../Lean/Incidence/FaceLink.lean)

**第二步，宽度给出最小记录阶。** 若原始记录阶是 $p$，对任意外部非面 $U$，$E\cup U$ 必含一条缺失的 $p$ 元组。去掉其中的锚点就得到至多 $p$ 点的外部非面。因此若要完整保留链接且只用一种秩的超边，记录阶至少为最大极小冲突的大小。若约定记录阶至少为 2，且没有外部冲突时宽度取 0，则最小记录阶为 2 与实际宽度的较大者。下面给出达到构造。

反向给定外部遗传族 $F$，宽度至多 $w$。任选 $a\ge w$ 和 $a$ 个不在外部面中的锚点 $A$。对所有 $a$ 元组 $T$，恰在 $T\setminus A\in F$ 时保留记录。最终插入的记录是 $A$。对任何 $|X|\ge a$，

$$X\text{ 成面}\quad\Longleftrightarrow\quad X\setminus A\in F.$$

右推左由遗传性给出。反向若有外部冲突，取其中至多 $w$ 点的证据，在 $X$ 内补足为 $a$ 元组。它必缺失。特别地，链接恰为 $F$，所有面大小至多 $a+d+q$，且满长面必含全部锚点。缩阶时可用原锚点的任意所需大小的子集，其余原锚点在链接中保持禁用。升阶时可预留孤立点作新锚点，等价于把外部点集和新锚点取不交并。[Lean 编码与最小阶](../Lean/Incidence/FaceRecode.lean)

**第三步，取最小值。** 任一晋升实例的外部证书均能按上一步用 $w$ 元记录实现，给出左侧下界。反向在 $w$ 均匀最优局部实例上取链接，用 $p$ 元记录实现，保持同一证书和相同的全部极大面数。得到的 $p$ 均匀实例在宽度限制内局部最优。[第 5 节](#cost)说明如何达到此预算。换秩只用于最优值比较和构造固定参数的局部块，无需在在线输入上批量改写记录。

<a name="formula"></a>

## 3. 可直接代入的公式

记 $R_w(n)=w^{\lfloor n/(w-1)\rfloor}(1+n\bmod(w-1))$。

| 条件 | 精确值 | 来源 |
|---|---|---|
| $d=1,\ m=q+1,\ n=\min\{j:\binom{j-1}q\ge k\},\ w\ge m+1$ | $\lceil nk/m\rceil$ | [平衡构造](FACE-BALANCE.md#exchange) · [两点余量的宽度分界](FACE-BALANCE.md#two) |
| $w=3,\ k=R_3(q),\ q$ 为奇数或 $d\ge q+6$ | $R_3(d+q)$，其中 $R_3(n)=3^{\lfloor n/2\rfloor}(1+n\bmod 2)$ | [奇偶增长](FACE-PERIOD.md#result) |
| $w=2,\ q=2,\ k=5$ | $5\cdot3^d$ | [普通图五圈](FACE-GROWTH.md#closed) |
| $w=2,\ k=c^q,\ c\ge2$ | $c^{d+q}$ | [全阶乘积](FACE-GROWTH.md#closed) · [Lean](../Lean/Incidence/FaceBand.lean) |
| $w=3,\ d+q=3,\ (d,k)=(2,3),(1,9),(0,21)$ | 依次为 18、21、21 | [三行定理](FACE-LEVELS.md#result) |
| $q=1,\ b=w-1,\ b\mid d+1$ | $\binom{k+b-1}{b}^{(d+1)/b}$ | [替换下界](FACE-SWAPS.md#lower) · [分组刻画](FACE-SWAPS.md#rigid) |
| $q=1,d\ge1,w\ge d+2$ | $\binom{d+k}{d+1}$ | [每阶计数与刚性](FACE-PACKING.md#rigid) |
| $m=d+q,\ w\ge m+1,\ K=\binom{q+a}q,\ \binom{q+a-1}q<k\le K,\ (a+1)(K-k)\le K$ | $\binom{m+a}m-P$，$P$ 为重数 $K-k$ 的最大填充数 | [压缩定理](FACE-PACKING.md#packing) |
| $d\ge1,k\ge3,w\ge d+k,q\ge k-1$ | $d+k$ | [单点缺席](FACE-JUMP.md#linear) |
| $d\ge1,k\ge3,c(2d+k)\le w<d+k,q\ge d+k-2$ | $2d+k$ | [宽度函数与取等条件](FACE-JUMP.md#result) |
| $d\ge1,k\ge3,2d+k=2w,w=2a+3,d+q\ge4+6a$ | $2d+k+1$ | [四圈排除](FACE-JUMP.md#parity) · [七行构造](FACE-JUMP.md#plane) |
| $k=2$ | $R_w(d+1)$ | [逐阶计数](RANK-ISOLATION.md#profile) |
| $k=3,\ q\ge2,\ w\ge3$ | $R_w(d+2)$，仅在 $d=w-2,\ q\ge w-1$ 时减一 | [临界计数](FACE-CRITICAL.md#deficit) · [分量乘法](FACE-COMPONENTS.md#count) |
| $k=3,\ q\ge2,\ w=2$ | $d=0,1$ 时分别为 3、7，$d\ge2$ 时为 $2^{d+2}$ | [普通图取整](FACE-CUBE.md#three) |
| $w=2,\ q=1$ | $k^{d+1}$ | [相邻阶](FACE-BRANCH.md#count) |

固定 $p\ge3$ 甚至能在同一均匀秩内得到指数分离。取 $k=3,q\ge2,d\ge2$，仅把允许的宽度从 2 增至 3，两条门槛之比为 $(4/3)^{\lfloor d/2\rfloor+1}$。在定向图中，物理编辑只有两个端点，外部冲突却可达三点。[定向构造](FACE-ANCHOR.md#three)使它也达到宽度为 3 的曲线。定向图是另证达到性的模型，换秩定理的超图方向要求 $w\le p$。

<a name="test"></a>

## 4. 从原始记录或新生清单判定宽度

固定 $p,w$，对每个至多 $p$ 点的外部集合 $U$，若 $E\cup U$ 不可行，检查是否存在 $Y\subseteq U,\ |Y|\le w$ 使 $E\cup Y$ 不可行。第 2 节的缺失记录论证说明这就够了。要核验上限 $d+q$，只需排除大小 $d+q+1$ 的外部面。固定全部参数、显式关系输入下均可用一致 AC⁰ 完成。[Lean 宽度判据](../Lean/Incidence/FaceWidth.lean)

若已给真实的完整新生清单，也可把 $E\cup U$ 的可行性替换为“存在一项包含 $E\cup U$”。这由有限可行面总能延伸到极大面得到。只给活见证会漏掉其他极大面，因而不能自动采用同一判据。这里不假设清单生成免费。

<a name="cost"></a>

## 5. 从换秩回到一次物理编辑

**保留旧对象接口。** 取第 2 节得到的最优 $p$ 元实例。选最大局部可行族 $C$，其中至少两行，取只在部分行出现的外点 $v$。若含 $v$ 的子族仍可行，把 $F$ 改为满足 $U\cup\{v\}\in F$ 的所有 $U$。任何冲突仍可用至多 $w$ 点证明，只需从原冲突中去掉 $v$。新极大面恰是含 $v$ 的原极大面，数量严格下降。按第 2 节重新编码，违背最优性。于是[换点引理](FACE-BRANCH.md#local)给出一个旧 $r$ 面，它在 $C$ 内的支撑介于 1 和 $k-1$。同理，更大对象阶若仍能通过同一阈值的局部测试，把这个旧面和缺少的锚点补到该阶将产生矛盾。[Lean 在支撑三预算上的接口和严格增长](../Lean/Incidence/FaceWidthPort.lean)

**保留实际链接。** 依照[固定阶接线](RANK-ISOLATION.md#host)将最优块沿该旧面接入。每个外部附件都沿一个未含完整 $E$ 的旧面粘合。附件私有点与缺少的那个锚点不共记录，因此无法跟整个 $E$ 同时成面。即使其他开关状态改变也一样。复制锚点时，替身同样不与原点同时出现。已有点间的记录在交集内原本就存在。于是链接只多了不可用单点，宽度上限、新生清单和面大小上限都保留。用[替身与其他阶保护](RANK-ISOLATION.md#freeze)保证零失效及其他标量坐标的旧层号冻结。每个开关只补原来的一条 $p$ 元记录。

**三个复杂度维度。** 低于最优预算时，任一旧对象在目标第 $k$ 层的晋升位恒为否，即使允许失效。恰达预算且 $L=0$ 时，静态指定成员、一步指定或全局晋升判定 P 完全。一步可给旧层号表及新生清单。一致 NC 全分解将推出 P = NC。固定参数下的局部块大小为常数，原开关数和线性归约规模保持。按[在线模型及 OMv 假设](FACE-BRANCH.md#cost)，逐步报告晋升位排除摊还 $O(N^{1/2-\varepsilon})$，只要求在目标全部旧层号冻结的历程上达到计时界。宽度上限只约束每次实际插入后的编辑链接，图上其他链接可以有更高的宽度。

<a name="audit"></a>

## 6. 证据边界

* [FaceLink](../Lean/Incidence/FaceLink.lean) 与 [FaceRecode](../Lean/Incidence/FaceRecode.lean) 在给定有限域和可用锚点的条件下证明链接、支撑、极大面数、阶上限及最小可编码秩。
* [FaceThree](../Lean/Incidence/FaceThree.lean) 与 [FaceWidth](../Lean/Incidence/FaceWidth.lean) 证明从晋升到一般秩下界及只限制局部链接的版本。[FaceWidthPort](../Lean/Incidence/FaceWidthPort.lean) 在支撑三预算下证明接口与高阶排除。
* [FaceExact](../Lean/Incidence/FaceExact.lean) 给出支撑二、支撑三及[更高支撑的两个取等区间](FACE-JUMP.md#audit)的局部精确值和均匀记录构造。[FaceBudget.transfer 和 exact](../Lean/Incidence/FaceBudget.lean)已证明任意合法记录阶之间的最优预算等价和零失效晋升，详见[统一证明](FACE-LIFT.md#models)。电路接线与复杂度归约有纸笔证明。[有限复验](../scripts/check_face_width.py)遍历四个外点上的 167 个含空集的遗传族，测试秩 2 至 5，核对 613 次成功编码与 55 次低于所需秩的失败，再独立重建第 1 节三个完整实例。
