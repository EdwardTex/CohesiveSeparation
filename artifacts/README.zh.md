# 六组结果的验证入口

[English and detailed evidence](README.md) · [中文矩阵](../README.zh.md) · [声明索引](../THEOREMS.md) · [文献对照](../docs/PRIORITY.md) · [实测记录](checks.txt) · [105 节归类](RESULTS.md)

公开仓库带有提交历史和历史署名稿。双盲评审请使用按组生成的独立包。不要把这个页面或仓库地址直接填入匿名材料栏。公开代码和论文仍可能通过内容检索关联。

## 快速复验

Linux 下准备 Bash、Python 3.11 以上版本、[Lean 4.19.0](../lean-toolchain) 和 Lake。保持 Python 断言开启。数据本地生成，无第三方 Python 依赖。在仓库根目录执行。

```bash
python3 -B artifacts/verify.py --paper 01
python3 -B artifacts/verify.py --lean
python3 -B scripts/check_guide.py
python3 -B scripts/bench_interval.py
```

第一条只跑一组，第二条跑六组和全库声明审计。预期最后报告 3234 个声明通过。第三条检查中英矩阵和链接。第四条重做时序三角形[合成测试](interval.csv)，时间随机器而变。详细声明和脚本对应见[英文表](README.md)。

| 组 | 论文主张和验证入口 | 独立包中模块数 / 审计声明数 | 不能从运行通过推出的结论 |
|---|---|---:|---|
| 01 | [冻结标签极值](../THEOREMS.md#manuscript) · [重建](../scripts/check_saturation.py) | 47 / 14 | 小图构造只检验取等例。任意规模上界见 [Lean](../Lean/Extremal/SaturationExact.lean)。 |
| 02 | [枚举指数](../docs/FIBER-RANK.md) · [空间、重放和遮蔽底数](../docs/RANK-STREAM.md) · [前缀检查](../scripts/check_rank_stream.py) | 23 / 96 | 指数排除依赖任意宽度 CNF 弱 SETH，非无条件。 |
| 03 | [区间剥离](../docs/INTERVAL-PEEL.md) · [滑窗](../docs/SLIDE.md) · [直接重算](../scripts/check_band_peel.py) | 12 / 17 | 静态允许同刻多事件，滑窗常数界要求固定半径且每刻一条。 |
| 04 | [变化森林](../docs/CORE-FOREST.md) · [自适应深度](../docs/CHAIN-DEPTH.md) · [宿主](../scripts/check_chain_hosts.py) | 18 / 93 | 同向更新、单层全局变化位。复杂度归约含纸笔部分。 |
| 05 | [联合剥离](../docs/BLEND.md) · [支撑网络](../scripts/check_blend.py) | 10 / 27 | 端口和投影形式化不涵盖整个几何构造，含稿内另一种私有臂证明。 |
| 06 | [子树判空和三路读数](../docs/TREE-PROBES.md) · [地址和图检查](../scripts/check_tree_probes.py) | 9 / 17 | 查询读地址预定，更新可自适应。概率抽取仍为纸笔证明。 |

## 导出独立复现包

运行 `bash artifacts/check_packages.sh` 可在独立临时目录重建、校验并执行全部六包。以下示例单独解压第三组。

```bash
out=$(mktemp -d)
python3 -B artifacts/package.py "$out"
python3 -m zipfile -e "$out/review-03.zip" "$out/extracted"
cd "$out/extracted"
sha256sum -c SHA256SUMS
bash run.sh
bash scripts/check.sh
```

[导出器](package.py)只带所选脚本、导入闭包、工具链、声明清单、运行说明与校验和。每包使用自己的 `Audit.lean`，与[全库清单](../Audit.lean)区分。审计仅允许命题外延、经典选择与商类型可靠性。导出不上传材料。盲审前仍须复核许可证、必要归属、注释和匿名托管设置。
