# Reproducing results · 复验指南

[English](../README.md) · [中文](../README.zh.md) · [Lean guide](../Lean/README.md) · [Proof map](../THEOREMS.md)

[Six reproducible suites and standalone exports](../artifacts/README.md) · [六组复验](../artifacts/README.zh.md)

Use [elan](https://github.com/leanprover/elan), Bash and Python 3 from the repository root. The [toolchain](../lean-toolchain) pins Lean 4.19.0. The [audit script](check.sh) builds every registered module, checks for unfinished proofs and verifies the axiom dependencies of the declarations in [Audit.lean](../Audit.lean).

在仓库根目录运行。第一组核验构建、声明依赖、双语矩阵链接和机器模拟。第二组执行全部 Python 回归。也可只运行下表对应脚本。回归对小实例重新计算，不能替代一般证明。

```sh
bash scripts/check.sh
python3 -B scripts/check_guide.py
lake env lean --run scripts/check_word.lean
```

```sh
for test in scripts/check_*.py; do
  python3 -B "$test" || exit 1
done
```

The [three-readout example](../docs/TREE-PROBES.md#graph) below marks point 4. Each line independently recovers its ancestor path. In the frozen version the first two sets are empty and the last set is unchanged.

在[同图三问](../docs/TREE-PROBES.md#graph)中标记点 4。三行各自重算一次祖先路径。改用冻结版，前两个变化集为空，最后一个仍是原路径。

```sh
PYTHONPATH=scripts python3 -B - <<'PYTHON'
from check_caps import labels, triangle_motifs
from check_tree_probes import maximal
from three_readouts import TreeHost, edge
def read(host, marks):
    edges = host.graph(marks)
    core = labels(range(host.n), map(set, edges))
    truss = labels(edges, triangle_motifs(edges))
    adj = [set() for _ in range(host.n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    cliques = maximal(adj)
    return ([core[v] for v in host.points],
            [truss[edge(host.hub, v)] for v in host.points],
            [sum(a in c for c in cliques) for a in host.observers])
for frozen in (False, True):
    g = TreeHost([None, 0, 0, 1, 1, 2, 2], frozen)
    for before, after in zip(read(g, []), read(g, [4])):
        print([i for i in range(7) if before[i] < after[i]])
PYTHON
```

Try the [mixed example](../docs/MIXED-PORTS.md#result) from the home page. The first five entries give static membership, raw global and designated promotion, then the two supplied-table tasks. The last two indicate worst-case constant time for online global reporting and membership. `None` records the unresolved tree case. For a general paired-port `Rule` use `Cover(rule).model`.

[首页混合例子](../docs/MIXED-PORTS.md#result)的前五项依次为静态成员、原图全局与指定晋升、给旧表全局与指定晋升。最后两项表示在线全局和成员是否能保证最坏常数时间。`None` 表示固定树问题未决。一般端口表可用 `Cover(rule).model` 转成简单类型图。

```sh
PYTHONPATH=scripts python3 -B - <<'PYTHON'
from mixed_ports import Matrix
s = Matrix([[0, 2, 1, 0], [2, 0, 0, 0], [0, 0, 0, 5], [0]*4])
assert s.classify(2) == ('L', 'AC0', 'L', 'AC0', 'L', True, False)
print(s.classify(2))
PYTHON
```

For the three-type path in the [four-case theorem](../docs/PORT-STATES.md#example), the following prints AC0, NL and P. The classifier handles general ports with `Rule(src, rev, k)`. The three arrays give source types, reverse indices and quotas. `Rule.matrix` creates a port for each ordered pair of types.

```sh
PYTHONPATH=scripts python3 -B - <<'PYTHON'
from port_states import Rule
for p in (1, 2, 3):
    rule = Rule.matrix([[0, p, 0], [1, 0, 1], [0, 2, 0]])
    print(rule.classify())
PYTHON
```

| Topic · 主题 | Theory · 证明 | Checks · 脚本 |
|---|---|---|
| Matching updates · 匹配插入 | [Proof](../docs/MASKED-PAIRS.md#result) · [Review](../docs/PRIORITY.md#masked-pairs) | [python3 -B scripts/check_masked_pairs.py](check_masked_pairs.py) · [Code](masked_pairs.py) |
| Mixed batches · 混合批次 | [Proof](../docs/EDIT-OVERLAP.md#result) · [Review](../docs/PRIORITY.md#edit-overlap) | [python3 -B scripts/check_edit_overlap.py](check_edit_overlap.py) · [Algorithm](edit_overlap.py) |
| Transversal enumeration · 横截集枚举 | [Proof](../docs/FIBER-RANK.md#result) · [Review](../docs/PRIORITY.md#fiber-rank) | [python3 -B scripts/check_fiber_rank.py](check_fiber_rank.py) · [Algorithm](fiber_rank.py) |
| Edit degree · 编辑度 | [Proof](../docs/EDIT-GROWTH.md#result) · [Review](../docs/PRIORITY.md#edit-growth) | [python3 -B scripts/check_edit_growth.py](check_edit_growth.py) · [Capped lists](rank_cap.py) |
| Radius and rate · 半径和速率 | [Proof](../docs/WINDOW-FOLD.md#result) · [Review](../docs/PRIORITY.md#window-fold) | [python3 -B scripts/check_window_fold.py](check_window_fold.py) · [Generator](window_fold.py) |
| Interval peeling · 区间剥离 | [Proof](../docs/INTERVAL-PEEL.md#result) · [Review](../docs/PRIORITY.md#interval-peel) | [python3 -B scripts/check_interval_peel.py](check_interval_peel.py) · [Algorithm](interval_peel.py) |
| Bitruss updates · 支撑二最坏时间 | [Proof](../docs/BITRUSS-PEAK.md#result) · [Review](../docs/PRIORITY.md#bitruss-peak) | [python3 -B scripts/check_bitruss_peak.py](check_bitruss_peak.py) |
| Independent probes · 独立位 | [Proof](../docs/CUBE-DEPTH.md#result) · [Review](../docs/PRIORITY.md#cube-depth) | [python3 -B scripts/check_cube_depth.py](check_cube_depth.py) · [python3 -B scripts/check_cube_rank.py](check_cube_rank.py) |
| Adaptive depth · 不限轮数 | [Proof](../docs/CHAIN-DEPTH.md#result) · [Review](../docs/PRIORITY.md#chain-depth) | [python3 -B scripts/check_chain_depth.py](check_chain_depth.py) · [python3 -B scripts/check_chain_hosts.py](check_chain_hosts.py) |
| Core forests · 核层森林 | [Proof](../docs/CORE-FOREST.md#result) · [Review](../docs/PRIORITY.md#core-forest) | [python3 -B scripts/check_core_forest.py](check_core_forest.py) · [python3 -B scripts/check_forest_clock.py](check_forest_clock.py) · [python3 -B scripts/check_forest_lift.py](check_forest_lift.py) |
| Shared inputs · 共用记录 | [Proof](../docs/MENU-SHIFT.md#result) · [Review](../docs/PRIORITY.md#menu-shift) | [python3 -B scripts/check_menu_shift.py](check_menu_shift.py) · [python3 -B scripts/check_menu_hosts.py](check_menu_hosts.py) |
| Rounds · 限轮查询 | [Proof](../docs/BATCH-GAME.md#result) · [Review](../docs/PRIORITY.md#batch-game) | [python3 -B scripts/check_batch_game.py](check_batch_game.py) · [python3 -B scripts/check_batch_parts.py](check_batch_parts.py) |
| Exact recovery · 精确恢复 | [Proof](../docs/EXACT-PROBES.md#result) · [Review](../docs/PRIORITY.md#exact-probes) | [python3 -B scripts/check_exact_probes.py](check_exact_probes.py) · [Physical host](check_probe_channels.py) |
| Layer selection · 选层 | [Proof](../docs/PROBE-COVER.md#result) · [Review](../docs/PRIORITY.md#probe-cover) | [Program](probe_program.py) · [python3 -B scripts/check_probe_cover.py](check_probe_cover.py) · [python3 -B scripts/check_probe_channels.py](check_probe_channels.py) |
| Three counts · 三份计数 | [Proof](../docs/THREE-PROFILES.md#result) · [Review](../docs/PRIORITY.md#three-profiles) | [Construction](three_profiles.py) · [python3 -B scripts/check_three_profiles.py](check_three_profiles.py) |
| Directed · 弧预算 | [Proof](../docs/ARC-BUDGET.md#result) · [Review](../docs/PRIORITY.md#arc-budget) | [python3 -B scripts/check_arc_budget.py](check_arc_budget.py) |
| Overlap · 超边交叠 | [Proof](../docs/TRACE-BUDGET.md#result) · [Review](../docs/PRIORITY.md#trace-budget) | [Construction](trace_budget.py) · [python3 -B scripts/check_trace_budget.py](check_trace_budget.py) |
| One record · 逐位一条 | [Proof](../docs/SINGLE-INPUT.md#result) · [Review](../docs/PRIORITY.md#single-input) | [Signed and temporal](single_input.py) · [python3 -B scripts/check_single_input.py](check_single_input.py) · [Bipartite](one_cell.py) · [python3 -B scripts/check_one_cell.py](check_one_cell.py) |
| Input cost · 总边数 | [Proof](../docs/HIGH-CORE.md#result) · [Review](../docs/PRIORITY.md#high-core) | [Construction](high_core.py) · [python3 -B scripts/check_high_core.py](check_high_core.py) |
| Full prior tables · 完整旧表 | [Proof](../docs/STAR-PAIR.md#result) · [Review](../docs/PRIORITY.md#star-pair) | [Construction](star_pair.py) · [python3 -B scripts/check_star_pair.py](check_star_pair.py) |
| Shared edits · 同一批编辑 | [Proof](../docs/CAUSES.md#result) · [Review](../docs/PRIORITY.md#causes) | [Construction](causes.py) · [python3 -B scripts/check_causes.py](check_causes.py) · [python3 -B scripts/check_cause_models.py](check_cause_models.py) |
| Multiple completions · 失效门槛 | [Proof](../docs/FAN.md#result) · [Review](../docs/PRIORITY.md#fan) | [Decision](fan.py) · [Transfer](five_certificate.py) · [python3 -B scripts/check_fan.py](check_fan.py) |
| Rank boundary · 六阶补全 | [Proof](../docs/SIX.md#result) · [Review](../docs/PRIORITY.md#six) | [Construction](quiet.py) · [python3 -B scripts/check_six.py](check_six.py) |
| Five-uniform readouts · 五阶判据 | [Proof](../docs/FIVE.md#result) · [Review](../docs/PRIORITY.md#five) | [Construction](five.py) · [Trace certificate](five_certificate.py) · [python3 -B scripts/check_five.py](check_five.py) |
| Global promotions · 全局晋升 | [Proof](../docs/QUIET.md#result) · [Review](../docs/PRIORITY.md#quiet) | [Construction](quiet.py) · [python3 -B scripts/check_quiet.py](check_quiet.py) |
| Frozen unit thresholds · 冻结与秩界 | [Proof](../docs/RANK-SWITCH.md#result) · [Review](../docs/PRIORITY.md#rank-switch) | [Construction](rank_switch.py) · [python3 -B scripts/check_rank_switch.py](check_rank_switch.py) |
| Joint peeling · 联合剥离 | [Proof](../docs/BLEND.md#result) · [Review](../docs/PRIORITY.md#blend) | [Construction](blend.py) · [python3 -B scripts/check_blend.py](check_blend.py) |
| Batched updates · 分批更新 | [Proof](../docs/TENSOR-BATCH.md#result) · [Review](../docs/PRIORITY.md#tensor-batch) | [Reference](tensor_batch.py) · [python3 -B scripts/check_tensor_batch.py](check_tensor_batch.py) |
| Induced subgraphs · 诱导子图 | [Proof](../docs/WINDOWS.md#result) · [Review](../docs/PRIORITY.md#windows) | [Decoder](window_index.py) · [python3 -B scripts/check_windows.py](check_windows.py) |
| Vertex activation · 固定图激活 | [Proof](../docs/COUPLES.md#result) · [Review](../docs/PRIORITY.md#couples) | [Index](couple_index.py) · [Graphs](couple_host.py) · [python3 -B scripts/check_couples.py](check_couples.py) |
| Sections · 低阶共现 | [Proof](../docs/SECTIONS.md#result) · [Review](../docs/PRIORITY.md#sections) | [Index](section_index.py) · [Graphs](section_host.py) · [python3 -B scripts/check_sections.py](check_sections.py) |
| Third birth · 第三个新解 | [Proof](../docs/FORK.md#result) · [Review](../docs/PRIORITY.md#fork) | [Index](fork_index.py) · [Graphs](fork_host.py) · [python3 -B scripts/check_fork.py](check_fork.py) |
| Ridge incidence · 在线长度 | [Proof](../docs/RIDGE-STREAM.md#result) · [Review](../docs/PRIORITY.md#ridge-stream) | [Indexes and hosts](ridge_index.py) · [python3 -B scripts/check_ridge_index.py](check_ridge_index.py) |
| Local counts · 编辑历史 | [Proof](../docs/SPARSE-STREAM.md#result) · [Review](../docs/PRIORITY.md#sparse-stream) | [Index](sparse_stream.py) · [Hosts](sparse_hosts.py) · [python3 -B scripts/check_sparse_stream.py](check_sparse_stream.py) |
| Intersection shapes · 交集形状 | [Proof](../docs/CONTACT-FILTERS.md#result) · [Review](../docs/PRIORITY.md#contact-filters) | [Counts and graphs](contact_filters.py) · [python3 -B scripts/check_contact_filters.py](check_contact_filters.py) |
| Local participation · 逐点参与数 | [Proof](../docs/FACET-ROWS.md#result) · [Review](../docs/PRIORITY.md#facet-rows) | [Index and graphs](facet_rows.py) · [python3 -B scripts/check_facet_rows.py](check_facet_rows.py) |
| Tree queries · 树查询 | [Proof](../docs/TREE-PROBES.md#result) · [Review](../docs/PRIORITY.md#tree-probes) | [Index](tree_probes.py) · [Graph families](three_readouts.py) · [python3 -B scripts/check_tree_probes.py](check_tree_probes.py) |
| Mixed ports · 混合端口 | [Proof](../docs/MIXED-PORTS.md#result) · [Review](../docs/PRIORITY.md#mixed-ports) | [Index](mixed_ports.py) · [Wiring](mixed_wires.py) · [Forest](two_core_stream.py) · [python3 -B scripts/check_mixed_ports.py](check_mixed_ports.py) |
| Connected templates · 连通模板 | [Proof](../docs/TYPE-KERNEL.md#result) · [Review](../docs/PRIORITY.md#type-kernel) | [Index and cliques](type_kernel.py) · [Wiring](kernel_wires.py) · [python3 -B scripts/check_type_kernel.py](check_type_kernel.py) |
| Incidence stars · 关联星 | [Proof](../docs/STAR-QUOTAS.md#result) · [Review](../docs/PRIORITY.md#star-quotas) | [Index and enumerator](star_quotas.py) · [python3 -B scripts/check_star_quotas.py](check_star_quotas.py) |
| Two-ended records · 双端配额 | [Proof](../docs/PORT-STATES.md#result) · [Review](../docs/PRIORITY.md#port-states) | [Classifier](port_states.py) · [python3 -B scripts/check_port_states.py](check_port_states.py) |
| Mutual support · 双向单位需求 | [Proof](../docs/MUTUAL.md#result) · [Review](../docs/PRIORITY.md#mutual) | [Algorithms](mutual_support.py) · [python3 -B scripts/check_mutual_support.py](check_mutual_support.py) |
| One-way quotas · 单向配额 | [Proof](../docs/QUOTA-FLOW.md#result) · [Review](../docs/PRIORITY.md#quota-flow) | [Analyzer and index](quota_flow.py) · [python3 -B scripts/check_quota_flow.py](check_quota_flow.py) |
| Parallel and online · 两道门槛 | [Proof](../docs/PEER-LAYERS.md#result) · [Review](../docs/PRIORITY.md#peer-layers) | [Host and analyzer](peer_layers.py) · [python3 -B scripts/check_peer_layers.py](check_peer_layers.py) |
| Total quotas · 总配额 | [Proof](../docs/TOTAL-QUOTA.md#result) · [Review](../docs/PRIORITY.md#total-quota) | [Host](total_quota.py) · [python3 -B scripts/check_total_quota.py](check_total_quota.py) |
| Overlapping roles · 重叠配额 | [Proof](../docs/COVER-FAMILY.md#result) · [Review](../docs/PRIORITY.md#cover-family) | [Host](cover_family.py) · [python3 -B scripts/check_cover_family.py](check_cover_family.py) |
| Multiple quotas · 多配额 | [Proof](../docs/ROLE-PRODUCT.md#result) · [Review](../docs/PRIORITY.md#role-product) | [Host](role_product.py) · [python3 -B scripts/check_role_product.py](check_role_product.py) |
| Event history · 事件历史 | [Index proof](../docs/EVENT-INDEX.md#algorithm) · [Review](../docs/PRIORITY.md#index) | [Index](event_index.py) · [Physical and stream checks](check_event_index.py) |
| Full event triples · 事件三元组 | [Thresholds](../docs/EVENT-PRODUCT.md#result) · [Review](../docs/PRIORITY.md#events) | [Physical hosts](event_product.py) · [Exhaustive edits, circuits and streams](check_event_product.py) |
| Fixed graph histories · 全程冻结 | [Thresholds](../docs/FROZEN-PRODUCT.md#result) · [Review](../docs/PRIORITY.md#online) | [Physical hosts](frozen_product.py) · [Prefix and probe tests](check_frozen_product.py) |
| Selective triangles · 支撑二与冻结 | [Classification](../docs/PAIR-CLASSES.md#result) · [Frozen graph](../THEOREMS.md#pair-classes) | [Classifier](pair_classes.py) · [Physical checks](check_pair_classes.py) |
| Receiver rules · 选择性支撑 | [Classification](../docs/ROOTED.md#result) · [One birth](../THEOREMS.md#rooted) | [Tables and hosts](rooted.py) · [Fixed points and physical checks](check_rooted.py) |
| Typed records · 兼容表 | [Classification](../docs/TIME-KEYS.md#result) · [Time and peers](../THEOREMS.md#time-keys) | [Constructions](time_keys.py) · [Physical checks](check_time_keys.py) |
| Keys and direction · 去重与环流 | [Sample criterion](../docs/TAG-CHANNELS.md#result) · [Role projection](../docs/ROLE-CONE.md#projection) | [Tag models](tag_channels.py) · [Physical tests](check_tag_channels.py) · [D-Truss profiles](check_role_cone.py) |
| Rank transfer · 升秩与记录冻结 | [Proof](../docs/FROZEN-RANK.md#result) | [Index and lift](frozen_rank.py) · [Histories and recomputed levels](check_frozen_rank.py) |
| Core thresholds · 七类核 | [Physical gates](../docs/CORE-CHANNELS.md#typed) · [Event stars](../docs/CORE-CHANNELS.md#time) | [Degree switches](check_scalar_ports.py) · [Hosts](demand_cycle.py) · [Full profiles](check_demand_cycle.py) · [Window index](star_window.py) · [Window tests](check_star_window.py) |
| Path matrix · 统一在线下界 | [Negative histories](../docs/PATH-MATRIX.md#proof) | [Reachability, transfers and readouts](check_path_matrix.py) |
| Path criterion · 全阶冻结 | [Predecessor reduction](../docs/PATH-PEEL.md#signal) | [Host and index](path_index.py) · [Tree and support certificates](check_path_index.py) |
| Higher clique supports · 多阶冻结 | [Counting and deletion order](../docs/FROZEN-ORDER.md#cut) | [Index](frozen_flag.py) · [Patterns, histories and simultaneous tests](check_frozen_order.py) |
| Budget one · 冻结与预算一 | [Two obstructions](../docs/FROZEN-FLAG.md#dense) | [Ordinary and signed indices](frozen_flag.py) · [Histories and lower bounds](check_frozen_flag.py) |
| Birth budgets · 在线计数 | [Seven models](../docs/LINK-INDEX.md#models) | [Three indices](link_index.py) · [Regression](check_link_index.py) · [Heavy pairs](triangle_flag.py) |
| Online twins · 连续复制 | [Queries and assumptions](../docs/TWIN-STREAM.md#result) | [Indices](twin_stream.py) · [Streams, matrix, frozen births, switches, neighbourhoods](check_twin_stream.py) |
| Full old tables · 全部旧层号 | [Queries and reductions](../docs/PINS.md#result) | [Bitruss, intersection, directed grids](check_pins.py) · [Old levels and leakage](check_clones.py) |
| Twin thresholds · 同邻点 | [Old tables](../docs/CLONES.md#result) · [Full labels](../docs/CLONES.md#facets) | [Single and mixed edits, maximal cliques](check_clones.py) |
| Fixed rank · 固定秩 | [Projections](../docs/RANK-CAP.md) · [Edit degree](../docs/EDIT-DEGREE.md) | [Tables](rank_cap.py) · [Rank and budgets](check_rank_cap.py) · [Single center](check_star_batch.py) |
| Known lists and defects · 已知表与缺陷 | [Fixed budgets](../docs/KNOWN-GAP.md) | [Completion](constant_cap.py) · [Tests](check_constant_cap.py) · [Defects](defect_delta.py) · [Tests](check_defect_delta.py) |
| Net changes · 联合净差 | [Regions](../docs/NET-ROUTE.md) · [Budget](../docs/NET-CAP.md) | [Snapshot and prefix checks](check_net_route.py) · [Sequential budget simulation](net_cap.py) |
| Uniform batches · 均匀超图批次 | [Sunflowers](../docs/SUN-BATCH.md) | [Physical records and SAT](check_sun_batch.py) |
| Unit-rate windows · 单位速率滑窗 | [SLIDE](../docs/SLIDE.md) · [Core](../docs/SLIDE-CORE.md) | [Boundary tables](check_band_peel.py) · [Truss](check_slide.py) · [Core](check_slide_core.py) |
| Sign batches · 批量改号 | [BATCH-CAP](../docs/BATCH-CAP.md) | [Incidence and sign batches](check_batch_cap.py) |
| Mixed edits · 等计数交换 | [EXCHANGE](../docs/EXCHANGE.md) | [Physical switches and saturated layers](check_exchange.py) |
| Face incidence · 面关联图 | [INCIDENCE](../docs/INCIDENCE.md) · [PORTS](../docs/PORTS.md) | [All families on five vertices](check_faces.py) · [Port checks](check_incidence.py) · 加 `--full` 覆盖至 r=5 的双端开关与至 r=3 的单点开关 |
| Typed faces · 带类型的面 | [COLOR](../docs/COLOR.md) · [COLOR-HARD](../docs/COLOR-HARD.md) | [Multi-demand peeling](check_color_layer.py) · [Uniform edges and switches](check_colored.py) |
| Sharp thresholds · 三条分界 | [SHARP](../docs/SHARP.md) · [ATTAIN](../docs/ATTAIN.md) | [闭星、反馈与固定秩实现](check_color_star.py) |
| Physical hosts and online simulation · 实体图与在线归约 | [MATRIX](../docs/MATRIX.md) · [ONLINE](../docs/ONLINE.md) · [WORDRAM](../docs/WORDRAM.md) | [caps](check_caps.py) · [online](check_online.py) · [machine](check_word.lean) |
| Bipartite · 二部 | [BIPARTITE](../docs/BIPARTITE.md) · [BISTREAM](../docs/BISTREAM.md) | [boundary](check_biboundary.py) · [gates](check_bipartite.py) · [level 1](check_bione.py) · [level 2](check_bitruss_stream.py) |
| Keyed updates · 同键替代 | [Lookup](../docs/TAGGED.md#read) · [Counts](../docs/TAGGED.md#online) | [Index](tag_index.py) · [Peeling, products, histories and circuit tests](check_tagged.py) |
| Local to global · 从局部到全图 | [Stars and projection](../docs/FACE-LIFT.md#star) · [Records](../docs/FACE-LIFT.md#models) | [Rebuild uniform and oriented snapshots from scratch](check_face_lift.py) |
| Three ranks · 三个对象阶 | [Middle vertex](../docs/FACE-LEVELS.md#middle) · [Growth](../docs/FACE-LEVELS.md#rate) | [Check the regular tournaments, all nine cells and two ordered blocks](check_face_series.py) |
| Adjacent ranks · 相邻阶替换 | [Equality](../docs/FACE-SWAPS.md#rigid) · [Orientation](../docs/FACE-SWAPS.md#directed) | [Recover groups, enumerate five-point orientations and reconstruct three edits](check_face_swaps.py) |
| Growth by width · 宽度与增长率 | [Odd depth](../docs/FACE-PERIOD.md#induction) · [Models](../docs/FACE-PERIOD.md#cost) | [Enumerate links, compare block capacities and reconstruct both edits](check_face_period.py) |
| Support profiles · 支撑剖面 | [Reduction](../docs/FACE-PROFILE.md#reduce) · [Two pentagons](../docs/FACE-PROFILE.md#cycles) | [Enumerate the third range, check pentagon products and rebuild seven edits](check_face_profile.py) |
| Ordinary graph growth and balancing · 普通图增长与单点平衡 | [Groups](../docs/FACE-GROWTH.md#groups) · [Exchange](../docs/FACE-BALANCE.md#exchange) | [Enumerate conflicts, test rank extensions and reconstruct two graph edits](check_face_growth.py) |
| Packing · 集合填充 | [Compression](../docs/FACE-PACKING.md#packing) · [Orientations](../docs/FACE-PACKING.md#models) | [Exhaust active families, optimize omissions and reconstruct promotions](check_face_packing.py) |
| Support four · 支撑四 | [Directions and short gaps](../docs/FACE-FOUR.md#gap) | [Tournaments and pair edits](check_face_jump.py) |
| Width thresholds · 宽度分界 | [Square condition](../docs/FACE-JUMP.md#parity) · [Fano example](../docs/FACE-JUMP.md#plane) | [Enumerate covers and reconstruct a support-four promotion](check_face_jump.py) |
| Edited link · 编辑链接 | [Width and arity](../docs/FACE-WIDTH.md#transfer) | [Exhaustive four-point links and three physical rank-four promotions](check_face_width.py) |
| Support three · 支撑三 | [Critical depth](../docs/FACE-CRITICAL.md) · [Components](../docs/FACE-COMPONENTS.md) · [Width three](../docs/FACE-ODD.md) | [Cycle covers, products, components and recurrence](check_face_odd.py) · [18 births](check_face_thresholds.py) |
| Pair edits · 二元记录编辑 | [Anchors](../docs/FACE-ANCHOR.md) · [Repeated pairs](../docs/FACE-HISTORY.md) | [Orientations and triples](check_face_anchor.py) · [Temporal controls](check_face_history.py) · [Six old-object promotions](check_face_thresholds.py) |
| Birth thresholds · 新生门槛 | [Conflicts](../docs/FACE-CUBE.md#proof) · [Stabilization](../docs/FACE-KERNEL.md#result) | [Graph links](check_face_cube.py) · [Finite kernels and records](check_face_kernel.py) |
| Shared replacements · 共享替身 | [Exact projection and counterexamples](../docs/FACE-COPIES.md#example) | [Compare compressed support with physical peeling](check_face_copies.py) |
| Rank isolation · 跨阶冻结 | [Sharp profile and isolation](../docs/RANK-ISOLATION.md) | [Physical records, all other ranks](check_face_shadow.py) · [Five local optima](check_face_port.py) |
| Top faces and frozen histories · 顶层面与冻结历程 | [Face budget](../docs/FACE-BRANCH.md) · [history](../docs/HUB-ONLINE.md#history) | [rank product](check_face_branch.py) · [local port](check_face_port.py) · [history](check_hub_history.py) |
| Triangle transversals · 覆盖数 | [HUBS](../docs/HUBS.md) · [online](../docs/HUB-ONLINE.md) · [transfer](../docs/HUB-TRANSFER.md) | [boundary](check_hub_boundary.py) · [host](check_hub_truss.py) · [higher levels](check_hub_lifts.py) · [direction](check_hub_direction.py) |
| Arbitrary positive quotas · 逐组配额 | [Scope](../docs/QUOTA.md#audit) · [Commands](../docs/QUOTA-COUNT.md#verify) | [Search and cover](check_quota_cone.py) · [Physical instances](check_quota_hosts.py) · [Projection](check_quota_star.py) |
| Unit demands at arbitrary gaps · 任意阶差 | [Proof scope](../docs/GAP.md#audit) · [Finite search](../docs/GAP-SHORT.md#verify) | [36 physical hosts](check_part_gap.py) · [Vertex cases](check_gap_core.py) · [Six optima and cycle families](check_gap_budget.py) |
| Signs, time and directions · 三类投影 | [Transfer](../docs/PART-LINK.md#transfer) | [Five-vertex inputs and directed circuits](check_local_flag.py) |
| Higher ranks · 高阶多部团 | [Budget search](../docs/PART-LINK.md#examples) · [Scope](../docs/PART-LINK.md#audit) | [Search, local tests and physical circuits](check_part_link.py) |
| Positive profiles · 任意逐部正向量 | [Isolation and counts](../docs/PART-BUDGET.md#audit) | [Physical circuits, old tables and scalar ranks](check_part_budget.py) |
| One birth · 单团新生 | [KEYED](../docs/KEYED.md) · [ONE-BIRTH](../docs/ONE-BIRTH.md) | [compiler](check_keyed.py) · [physical graphs](check_one_birth.py) · [online](check_one_stream.py) |
| Multipartite · 多部 | [POSITIVE](../docs/POSITIVE.md) · [DIMENSION](../docs/DIMENSION.md) | [parts](check_parts.py) · [profiles](check_profiles.py) |
| Enumeration · 枚举 | [ENUMERATION](../docs/ENUMERATION.md) · [NET](../docs/NET.md) · [RANK4](../docs/RANK4.md) | [single](check_delta.py) · [batches](check_net_delta.py) · [padding](check_padding.py) |
| Signed · 符号 | [SIGNED](../docs/SIGNED.md) · [RESIGN](../docs/RESIGN.md) | [hosts](check_signed.py) · [changes](check_signed_delta.py) · [enumeration](check_signed_enum.py) · [flips](check_sign_edit.py) |
| Temporal · 时序 | [TEMPORAL](../docs/TEMPORAL.md) | [events](check_time_events.py) · [cliques](check_time_clique.py) · [SAT](check_span_sat.py) |
| Uniform hypergraphs · 均匀超图 | [UNIFORM](../docs/UNIFORM.md) · [UNIFORM-SEAL](../docs/UNIFORM-SEAL.md) | [gates](check_uniform.py) · [freezing](check_uniform_seal.py) · [dense](check_uniform_dense.py) |

### Build the manuscript · 构建论文

For the [separate enumeration draft](../paper/fiber-rank.pdf), run `pdflatex -halt-on-error fiber-rank.tex` twice from `paper/`. [Source](../paper/fiber-rank.tex)

With a full TeX Live installation, build [main.tex](../paper/main.tex) twice to resolve references. The [checked-in PDF](../paper/main.pdf) covers the manuscript results in [THEOREMS](../THEOREMS.md).

```sh
cd paper
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```
