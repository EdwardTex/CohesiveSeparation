# 单点支撑的精确公式与宽度代价

[English](../THEOREMS.md#balance) · [集合填充定理](FACE-PACKING.md#packing) · [普通图增长](FACE-GROWTH.md#result) · [Lean](../Lean/Incidence/FaceOne.lean) · [复验](../scripts/check_face_growth.py)

<a name="result"></a>

## 1. 对所有支撑去掉密度条件的一种情形

沿用[编辑链接](FACE-WIDTH.md#result)的标量模型，插入缺失的 $p$ 元记录，限制最大面至多 $s$ 点。$d=r-p,\ q=s-r,\ m=d+q$。取无分部限制的简单均匀超图，$p\ge w\ge2$，编辑链接宽度至多 $w$。$\beta$ 计旧对象首次可能进入第 $k$ 层所需的全部极大新生数，包括短面。$k\ge2$。

**单点定理。** 取 $d=1$。令 $n$ 为使 $\binom{n-1}{q}\ge k$ 的最小整数，$a=n-m$。当 $w\ge m+1$ 时

$$\boxed{\beta=\left\lceil\frac{nk}{m}\right\rceil.}$$

这覆盖任意 $q,k$，不需要填充定理的密度假设。若 $n=m+2$ 且 $w=m$，仍取这个值的充要条件为 $2k\le m^2$。

例如 $q=3,m=4$。$k=5$ 时有 $n=6$，最优成本为 8，能在宽度 4 实现。此时 $K=\binom53=10$，$(a+1)(K-k)=15>K$。在同一记录阶 $p\ge5$ 下，$k=8$ 时宽度 4 已能达到 12，$k=9$ 时宽度 5 可达到 14，但宽度 4 需要至少 $\lceil7\cdot9/4\rceil=16$。最后一个值仅为下界。

<a name="exchange"></a>

## 2. 从任意行族到满足支撑的行族

抽取所有活的新生见证并去掉公共记录，每行恰有 $m$ 点。每个用过的外点至少出现 $k$ 次，故外点数至少 $n$，行数至少 $b=\lceil nk/m\rceil$。反向在 $n$ 点上任取 $b$ 个不同的 $m$ 集，因 $m\binom nm=n\binom{n-1}q$，这样的选择存在。

若 $y$ 的出现次数不足 $k$，总次数至少 $nk$ 保证有 $x$ 的次数大于 $k$。含 $x$ 不含 $y$ 的行比含 $y$ 不含 $x$ 的行多，故存在一行将 $x$ 换成 $y$ 后得到从未使用的行。交换后所有行仍互异，所有点的支撑缺额之和减一。反复交换直到缺额为零。[Lean 交换与终止](../Lean/Incidence/FaceBalance.lean)

把这些行向下封闭，所有极大面都是原行，极小冲突至多 $m+1$ 点。[换秩实现](FACE-WIDTH.md#transfer)给出原始记录。取全部未用的 $m$ 集正好得到[填充问题](FACE-PACKING.md#packing)中的最优删行族。于是该问题在 $d=1$ 时无条件取值 $\binom nm-b$。[Lean 单点精确值](../Lean/Incidence/FaceOne.lean)

<a name="width"></a>

## 3. 一般对象阶的宽度约束

恢复 $d\ge1$。令 $a$ 为使 $K=\binom{q+a}q\ge k$ 的最小正整数，$n=m+a$。任取 $m+1$ 个活点，它们因阶上限不可行，其中必含一个至多 $w$ 点的非面。落在这 $m+1$ 点中的每条活行必须漏掉该非面的一点，不同行漏掉不同点，所以至多有 $w$ 行。

设用了 $v$ 点，共 $M$ 行。每行能补入 $v-m$ 个外点。双计数得到

$$(v-m)M\le w\binom v{m+1},\qquad (m+1)M\le w\binom vm.$$

由[逐点下界](FACE-PACKING.md#count)有 $v\ge n,\ M\ge\binom nm k/K$。所以用最少点数 $v=n$ 必须满足 $(m+1)k\le wK$。当该式失败时，必须多用至少一个点。每点至少出现 $A_{d-1}$ 次，故

$$\beta\ge\left\lceil\frac{(n+1)A_{d-1}}m\right\rceil,\qquad A_0=k,\qquad A_i=\left\lceil\frac{(i+q+a)A_{i-1}}{i+q}\right\rceil.$$

[Lean 局部冲突、双计数和额外点数代价](../Lean/Incidence/FaceLocalDensity.lean)

<a name="two"></a>

## 4. 为什么多两个点时能给出充要条件？

取 $d=1,n=m+2$，即 $m<k\le\binom{m+1}2$。当 $w=m$ 时，第 3 节必要条件化为 $2k\le m^2$。一旦条件失败，因 $k>m$，多用一点已经严格改变最优值。

若条件成立，则 $b\le k+m$。第 2 节构造里，删去任一点后，完全避开它的行至多 $b-k\le m$ 条。因此每个 $m+1$ 点集的 $m+1$ 个不同 $m$ 点子集里至少有一个没被选中。向下封闭后，这个子集就是非面。于是每个较大的非面也含有至多 $m$ 点的非面，宽度至多 $m$。[Lean 取等条件](../Lean/Incidence/FaceTwoExtra.lean)

**复杂度与范围。** [零失效接线与三个维度的代价](FACE-WIDTH.md#cost)适用于上述精确值。低于门槛，晋升位恒为否。在门槛处，静态成员和一步晋升判定 P 完全，一致 NC 全分解推出 P = NC，在线时间排除以 OMv 为条件。Lean 覆盖局部下界和均匀记录证书，接线与复杂度归约为纸笔证明。[脚本](../scripts/check_face_growth.py)重做 225 组支撑平衡，在至多八点的情形还从记录恢复链接。一般 $d\ge2$ 的无条件填充压缩及 $d=1$ 更窄宽度的一般取值仍待解决。
