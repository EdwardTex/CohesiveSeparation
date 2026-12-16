# Lean proof guide · 形式化证明目录

[English](../README.md) · [中文](../README.zh.md) · [Theorem map](../THEOREMS.md) · [Audit](../Audit.lean)

The folder groups are for navigation. Imports keep their original module names. For example, [BiStreamReplay](Bipartite/BiStreamReplay.lean) imports `BiStreamIndex`. The library source directories are set in [lakefile.toml](../lakefile.toml). Run commands at the repository root.

文件按研究主题归档，原有导入名不变。在[审计入口](../Audit.lean)中搜索下表给出的命名空间或定理。完整前提以对应声明为准。阅读分类时，还要检查论文或专题证明中的图实现、归约代价与模型假设。

| Folder · 主题 | Start here · 推荐入口 | Argument · 对应证明 |
|---|---|---|
| Local participation · 逐点参与数 | [FacetDebt](Incidence/FacetDebt.lean) · [FacetGate](Incidence/FacetGate.lean) · [FacetBlocks](Incidence/FacetBlocks.lean) · [FacetFreeze](Incidence/FacetFreeze.lean) · [FacetPeer](Incidence/FacetPeer.lean) | [空名字、缺口传播、联合规则与失效单射](../docs/FACET-ROWS.md#scope) |
| Tree queries · 树查询 | [ProbeRanks](Incidence/ProbeRanks.lean) · [ProbeCount](Incidence/ProbeCount.lean) · [ProbeBlocks](Incidence/ProbeBlocks.lean) · [ProbeFaces](Incidence/ProbeFaces.lean) · [ProbeRows](Incidence/ProbeRows.lean) | [秩命中、计数、分块、极大团和缺角](../docs/TREE-PROBES.md#scope) |
| Mixed ports · 混合端口 | [MixedCover](Incidence/MixedCover.lean) · [MixedBlock](Incidence/MixedBlock.lean) · [MixedReach](Incidence/MixedReach.lean) · [MixedHull](Incidence/MixedHull.lean) | [覆盖、分块、接入和树上判据](../docs/MIXED-PORTS.md#scope) |
| Connected templates · 连通模板 | [KernelPeel](Incidence/KernelPeel.lean) · [KernelCut](Incidence/KernelCut.lean) · [KernelEntry](Incidence/KernelEntry.lean) · [KernelGate](Incidence/KernelGate.lean) | [底部、根、入选与双向门](../docs/TYPE-KERNEL.md#scope) |
| Incidence stars · 关联星 | [StarLayers](Incidence/StarLayers.lean) · [StarEdit](Incidence/StarEdit.lean) · [StarCache](Incidence/StarCache.lean) · [StarTrace](Incidence/StarTrace.lean) | [投影、端点、分数与名单](../docs/STAR-QUOTAS.md#scope) |
| Two-ended records · 双端配额 | [PortMessages](Incidence/PortMessages.lean) · [PortDepth](Incidence/PortDepth.lean) · [PortShape](Incidence/PortShape.lean) · [PortWitness](Incidence/PortWitness.lean) | [父点删补、分量和树赋值](../docs/PORT-STATES.md#scope) |
| Mutual support · 双向单位需求 | [MutualSupport](Incidence/MutualSupport.lean) · [MutualEdit](Incidence/MutualEdit.lean) · [MutualGap](Incidence/MutualGap.lean) · [MutualMatrix](Incidence/MutualMatrix.lean) | [消息重建、树证书、同态、冻结与矩阵](../docs/MUTUAL.md#scope) |
| One-way quotas · 单向配额 | [QuotaCuts](Incidence/QuotaCuts.lean) · [QuotaUpdate](Incidence/QuotaUpdate.lean) · [QuotaForest](Incidence/QuotaForest.lean) · [QuotaPorts](Incidence/QuotaPorts.lean) · [QuotaGate](Incidence/QuotaGate.lean) | [Thresholds, updates, contacts and feedback · 门槛、更新、接触及反馈](../docs/QUOTA-FLOW.md#scope) |
| Parallel and online · 两道门槛 | [PeerSupport](Incidence/PeerSupport.lean) · [PeerLayers](Incidence/PeerLayers.lean) · [PeerQuota](Incidence/PeerQuota.lean) · [PeerMatrix](Incidence/PeerMatrix.lean) | [Dependencies, recovery and first hit · 依赖、恢复与首次命中](../docs/PEER-LAYERS.md#scope) |
| Total quotas · 总配额 | [RecipeCap](Incidence/RecipeCap.lean) · [TotalBand](Incidence/TotalBand.lean) · [TotalBridge](Incidence/TotalBridge.lean) | [Minimal bags, clipping and dependencies · 极小向量、截断和依赖](../docs/TOTAL-QUOTA.md#scope) |
| Overlapping roles · 重叠配额 | [CoverPad](Incidence/CoverPad.lean) · [CoverProbe](Incidence/CoverProbe.lean) · [CoverFamily](Incidence/CoverFamily.lean) · [CoverMatching](Incidence/CoverMatching.lean) · [CoverStar](Incidence/CoverStar.lean) | [Single probe, matching and local test · 单探针、匹配和局部判定](../docs/COVER-FAMILY.md#scope) |
| Multiple quotas · 多配额 | [RoleBridge](Incidence/RoleBridge.lean) · [RoleParity](Incidence/RoleParity.lean) · [ParityStar](Incidence/ParityStar.lean) | [Strict steps, XOR obstruction and star test · 严格步、异或与局部判据](../docs/ROLE-PRODUCT.md#scope) |
| Event history · 事件历史 | [EventRollback](Incidence/EventRollback.lean) · [EventHistory](Incidence/EventHistory.lean) · [EventBand](Incidence/EventBand.lean) · [EventStream](Incidence/EventStream.lean) | [回退、唯一键、临界值、任意长度轨迹](../docs/EVENT-INDEX.md#scope) |
| Full event triples · 事件三元组 | [EventStar](Incidence/EventStar.lean) · [EventGate](Incidence/EventGate.lean) | [全局判据、局部配额和整组强制](../docs/EVENT-PRODUCT.md#scope) |
| Fixed graph histories · 全程冻结 | [UnitSwitch](Incidence/UnitSwitch.lean) · [SplitHub](Incidence/SplitHub.lean) · [FrozenSwitch](Incidence/FrozenSwitch.lean) | [单位配额、整格强制与复制开关](../docs/FROZEN-PRODUCT.md#scope) |
| Selective triangles · 支撑二与冻结 | [FirstRise](Incidence/FirstRise.lean) · [PairLift](Incidence/PairLift.lean) · [PairWalk](Incidence/PairWalk.lean) · [PairClass](Incidence/PairClass.lean) · [PairRelay](Incidence/PairRelay.lean) · [PairShadow](Incidence/PairShadow.lean) | [最低晋升层、局部核、游走、反馈和冻结](../docs/PAIR-CLASSES.md#scope) |
| Receiver rules · 选择性支撑 | [RootPeel](Incidence/RootPeel.lean) · [RootSlice](Incidence/RootSlice.lean) · [RootWire](Incidence/RootWire.lean) · [RootBudget](Incidence/RootBudget.lean) | [类型递归、试算、接线与新生下界](../docs/ROOTED.md#scope) |
| Typed records · 兼容表 | [EventLink](Incidence/EventLink.lean) · [KeyChain](Incidence/KeyChain.lean) · [SlotClock](Temporal/SlotClock.lean) · [PortWalk](Temporal/PortWalk.lean) · [RoleTile](Temporal/RoleTile.lean) | [判据与形式化范围](../docs/TIME-KEYS.md#scope) |
| Tags and roles · 标签与方向 | [TagOrbit](Incidence/TagOrbit.lean) · [TagCone](Incidence/TagCone.lean) · [TagWalk](Incidence/TagWalk.lean) · [TagWire](Incidence/TagWire.lean) · [RoleCone](Incidence/RoleCone.lean) | [标签与路径](../docs/TAG-CHANNELS.md#scope) · [方向](../docs/ROLE-CONE.md#scope) |
| Rank transfer · 跨秩投影 | [FrozenSlots](Incidence/FrozenSlots.lean) · [AnchorSpectrum](Incidence/AnchorSpectrum.lean) | [混用引理](../docs/FROZEN-RANK.md#trace) · [联合判定](../docs/FROZEN-RANK.md#lift) · [范围](../docs/FROZEN-RANK.md#scope) |
| Core thresholds · 七类核 | [DemandCycle](Incidence/DemandCycle.lean) · [StarWindow](Incidence/StarWindow.lean) | [精确扣减](../docs/CORE-CHANNELS.md#typed) · [时间窗](../docs/CORE-CHANNELS.md#time) · [审计范围](../docs/CORE-CHANNELS.md#scope) |
| Path criterion · 路径判据 | [PathPeel](Incidence/PathPeel.lean) · [PathGain](Incidence/PathGain.lean) · [ProbeSnapshot](Incidence/ProbeSnapshot.lean) | [路径](../docs/PATH-PEEL.md#tree) · [摊还快照](../docs/PATH-PEEL.md#snapshot) · [负例与超时](../docs/PATH-MATRIX.md#scope) · [审计范围](../docs/PATH-PEEL.md#scope) |
| Higher supports · 多阶冻结 | [FrozenOrder](Incidence/FrozenOrder.lean) · [FrozenPattern](Incidence/FrozenPattern.lean) · [FrozenSpectrum](Incidence/FrozenSpectrum.lean) | [组合计数](../docs/FROZEN-ORDER.md#cut) · [联合判定](../docs/FROZEN-ORDER.md#reserve) · [审计](../docs/FROZEN-ORDER.md#audit) |
| Frozen levels · 冻结与预算一 | [FrozenDense](Incidence/FrozenDense.lean) · [FrozenFlag](Incidence/FrozenFlag.lean) | [两种支撑证书](../docs/FROZEN-FLAG.md#dense) · [审计范围](../docs/FROZEN-FLAG.md#audit) |
| Birth budgets · 在线计数 | [LinkCopy](Incidence/LinkCopy.lean) · [LinkRows](Incidence/LinkRows.lean) · [LinkKernel](Incidence/LinkKernel.lean) · [LinkQuery](Incidence/LinkQuery.lean) · [LinkLift](Incidence/LinkLift.lean) · [LinkPeel](Incidence/LinkPeel.lean) · [LinkFibre](Incidence/LinkFibre.lean) · [LinkMatrix](Incidence/LinkMatrix.lean) | [31 个审计声明与形式化范围](../docs/LINK-INDEX.md#audit) |
| Online twins · 连续复制 | [Cache](Incidence/TwinCache.lean) · [Wings](Incidence/WingHistory.lean) · [Pairs](Incidence/TwinThreshold.lean) · [Stars](Incidence/StarHistory.lean) · [Matrix](Incidence/TwinProduct.lean) · [Projection](Incidence/TwinLocal.lean) · [Births](Incidence/TwinBirth.lean) | [22 个声明与纸笔部分](../docs/TWIN-STREAM.md#audit) |
| Old decompositions · 完整旧分解 | [PinRead](Incidence/PinRead.lean) · [TwinWing](Incidence/TwinWing.lean) · [Raw](Incidence/TwinWingRaw.lean) · [LostIndex](Incidence/LostIndex.lean) · [TwinSink](Incidence/TwinSink.lean) | [全局与指定](../docs/PINS.md#result) |
| Twins · 同邻点 | [Replacement](Incidence/CloneSupport.lean) · [Core](Incidence/CloneCore.lean) · [Cone](Incidence/CloneCone.lean) · [Flow](Incidence/CloneFlow.lean) · [Facets](Incidence/CloneFacet.lean) | [读表分界与完全冻结](../docs/CLONES.md#result) |
| Row keys · 按行计键 | [RowKeys](Incidence/RowKeys.lean) · [Product](Incidence/TagProduct.lean) · [Cut](Incidence/TagCut.lean) · [Host](Incidence/TagHost.lean) | [乘积与触发](../docs/TAGGED.md#product) |
| Substitution · 替代与查表 | [Twin](Incidence/TagTwin.lean) · [Lookup](Incidence/TagLookup.lean) · [Count](Incidence/TagCount.lean) · [Partner](Incidence/TagPartner.lean) · [Lift](Incidence/TagLift.lean) | [三个计数](../docs/TAGGED.md#online) |
| Sharpness · 取等 | [Copy](Incidence/TagCopy.lean) · [Budget](Incidence/TagBudget.lean) · [Sharp](Incidence/TagSharp.lean) | [极值取等](../docs/TAGGED.md#budget) |
| Local to global · 从局部到全图 | [Thin](Incidence/FaceThin.lean) · [Adjoin](Incidence/FaceAdjoin.lean) · [Insert](Incidence/FaceInsert.lean) | [支撑与投影](../docs/FACE-LIFT.md#host) |
| Physical edits · 真实插入 | [Global](Incidence/FaceGlobal.lean) · [Oriented](Incidence/FaceOriented.lean) · [Budget](Incidence/FaceBudget.lean) · [Joint](Incidence/FaceJoint.lean) | [跨模型比较](../docs/FACE-LIFT.md#models) |
| Prescribed parts · 分部代价 | [Pentagons](Incidence/FacePentagons.lean) | [指数分离](../docs/FACE-PROFILE.md#separation) |
| Support profiles · 支撑剖面 | [Shortage](Incidence/FaceShortage.lean) · [ProfileCore](Incidence/FaceProfileCore.lean) · [Isolated](Incidence/FaceIsolated.lean) · [Onset](Incidence/FaceOnset.lean) | [剖面与证明范围](../docs/FACE-PROFILE.md#audit) |
| Ordinary and uniform · 普通与均匀 | [Band](Incidence/FaceBand.lean) · [EighteenWidth](Incidence/FaceEighteenWidth.lean) | [18 的证明](../docs/FACE-LEVELS.md#uniform) |
| Ordered triples · 有序三元组 | [Middle](Incidence/FaceMiddle.lean) · [TwentyOne](Incidence/FaceTwentyOne.lean) · [Paley](Incidence/FacePaley.lean) | [21 的证明](../docs/FACE-LEVELS.md#middle) |
| Three ranks · 三阶支撑 | [Integer](Incidence/FaceInteger.lean) · [Series](Incidence/FaceSeries.lean) · [ThreeLevels](Incidence/FaceThreeLevels.lean) | [乘积与证据边界](../docs/FACE-LEVELS.md#audit) |
| Exchange product · 替换乘积 | [Mean](Incidence/FaceMean.lean) · [Weight](Incidence/FaceWeight.lean) · [Returns](Incidence/FaceReturns.lean) · [Volume](Incidence/FaceVolume.lean) · [Swaps](Incidence/FaceSwaps.lean) | [一般下界](../docs/FACE-SWAPS.md#lower) |
| All supports · 任意支撑 | [Complete](Incidence/FaceComplete.lean) · [Layers](Incidence/FaceLayers.lean) | [构造与整除](../docs/FACE-SWAPS.md#build) |
| Directed exchanges · 定向替换 | [Route](Incidence/FaceRoute.lean) · [Charge](Incidence/FaceCharge.lean) · [Double](Incidence/FaceDouble.lean) · [Reveal](Incidence/FaceReveal.lean) | [计数](../docs/FACE-SWAPS.md#directed) |
| Insertion order · 插入位置 | [Slot](Incidence/FaceSlot.lean) · [Order](Incidence/FaceOrder.lean) · [Ridge](Incidence/FaceRidge.lean) · [DirectedRate](Incidence/FaceDirectedRate.lean) | [补弧下界](../docs/FACE-SWAPS.md#directed) |
| Conflict width · 冲突宽度 | [FaceCapacity](Incidence/FaceCapacity.lean) · [FaceTernary](Incidence/FaceTernary.lean) | [证明](../docs/FACE-PERIOD.md#blocks) |
| Odd depth · 奇数阶 | [FaceTight](Incidence/FaceTight.lean) · [FaceFork](Incidence/FaceFork.lean) · [FacePeriod](Incidence/FacePeriod.lean) | [证明](../docs/FACE-PERIOD.md#induction) |
| Conflict groups · 冲突组 | [FaceConflict](Incidence/FaceConflict.lean) · [FacePrivate](Incidence/FacePrivate.lean) · [FaceScarce](Incidence/FaceScarce.lean) | [证明](../docs/FACE-GROWTH.md#scarce) |
| Interactions · 组间干扰 | [FaceFacetGrowth](Incidence/FaceFacetGrowth.lean) · [FaceSelect](Incidence/FaceSelect.lean) · [FaceTouch](Incidence/FaceTouch.lean) | [证明](../docs/FACE-GROWTH.md#groups) |
| Stabilization · 稳定性 | [FaceResidue](Incidence/FaceResidue.lean) · [FaceEventual](Incidence/FaceEventual.lean) | [证明](../docs/FACE-GROWTH.md#kernel) |
| Point support · 单点支撑 | [FaceBalance](Incidence/FaceBalance.lean) · [FaceOne](Incidence/FaceOne.lean) | [证明](../docs/FACE-BALANCE.md#exchange) |
| Width cost · 宽度代价 | [FaceLocalDensity](Incidence/FaceLocalDensity.lean) · [FaceTwoExtra](Incidence/FaceTwoExtra.lean) | [证明](../docs/FACE-BALANCE.md#two) |
| Incidence counting · 关联计数 | [FaceSlice](Incidence/FaceSlice.lean) · [FaceMass](Incidence/FaceMass.lean) · [FaceFront](Incidence/FaceFront.lean) · [FaceShadowSize](Incidence/FaceShadowSize.lean) | [证明](../docs/FACE-PACKING.md#count) |
| Equality · 取等 | [FaceComplete](Incidence/FaceComplete.lean) · [FaceSpread](Incidence/FaceSpread.lean) · [FaceBinomial](Incidence/FaceBinomial.lean) | [证明](../docs/FACE-PACKING.md#rigid) |
| Packing · 集合填充 | [FacePack](Incidence/FacePack.lean) · [FaceCompress](Incidence/FaceCompress.lean) · [FacePacking](Incidence/FacePacking.lean) | [证明](../docs/FACE-PACKING.md#packing) |
| Finite certificates · 有限证书 | [FaceRowCheck](Incidence/FaceRowCheck.lean) · [FaceOmissions](Incidence/FaceOmissions.lean) | [九个支撑值](../docs/FACE-PACKING.md#examples) |
| Orientation · 方向约束 | [FaceSides](Incidence/FaceSides.lean) · [FaceOrientation](Incidence/FaceOrientation.lean) · [FaceCycleHost](Incidence/FaceCycleHost.lean) · [FaceCyclic](Incidence/FaceCyclic.lean) | [证明](../docs/FACE-PACKING.md#models) |
| Support four · 支撑四 | [FaceSeven](Incidence/FaceSeven.lean) | [七点锦标赛与两类下界](../docs/FACE-FOUR.md#seven) |
| Width thresholds · 宽度分界 | [FaceExact](Incidence/FaceExact.lean) · [FaceJump](Incidence/FaceJump.lean) · [FaceParity](Incidence/FaceParity.lean) · [FaceBuild](Incidence/FaceBuild.lean) · [FaceCycles](Incidence/FaceCycles.lean) | [取等条件与记录构造](../docs/FACE-JUMP.md#audit) |
| Edited link · 编辑链接 | [FaceLink](Incidence/FaceLink.lean) · [FaceRecode](Incidence/FaceRecode.lean) · [FaceWidth](Incidence/FaceWidth.lean) · [FaceWidthPort](Incidence/FaceWidthPort.lean) | [换秩与支撑等价](../docs/FACE-WIDTH.md#transfer) · [数值门槛与接口](../docs/FACE-WIDTH.md#audit) |
| All ranks · 一般秩 | [FaceRate](Incidence/FaceRate.lean) · [FaceRows](Incidence/FaceRows.lean) · [FaceCluster](Incidence/FaceCluster.lean) · [FaceComponents](Incidence/FaceComponents.lean) · [FaceThree](Incidence/FaceThree.lean) | [从旧对象晋升到实际新生数下界](../docs/FACE-COMPONENTS.md#lean) |
| Support three · 支撑三 | [FaceDeficit](Incidence/FaceDeficit.lean) · [FaceCritical](Incidence/FaceCritical.lean) · [FaceMix](Incidence/FaceMix.lean) · [FaceColumns](Incidence/FaceColumns.lean) · [FaceEighteen](Incidence/FaceEighteen.lean) · [FaceOdd](Incidence/FaceOdd.lean) | [临界计数](../docs/FACE-CRITICAL.md#deficit) · [宽度三的奇数阶下界](../docs/FACE-ODD.md#cost) · [分量乘法](../docs/FACE-COMPONENTS.md#lean) |
| Anchored faces · 固定点集 | [FaceAnchor](Incidence/FaceAnchor.lean) · [FaceLocal](Incidence/FaceLocal.lean) · [FaceTriple](Incidence/FaceTriple.lean) · [FaceHistory](Incidence/FaceHistory.lean) | [定向恢复](../docs/FACE-ANCHOR.md#cut) · [三点冲突](../docs/FACE-ANCHOR.md#three) · [历史截取](../docs/FACE-HISTORY.md#lower) · [去重](../docs/FACE-HISTORY.md#mask) |
| Birth thresholds · 新生门槛 | [FaceCube](Incidence/FaceCube.lean) · [FaceDyadic](Incidence/FaceDyadic.lean) · [FaceKernel](Incidence/FaceKernel.lean) | [冲突对取整](../docs/FACE-CUBE.md#proof) · [截面计数](../docs/FACE-KERNEL.md#pins) · [删行](../docs/FACE-KERNEL.md#formula) |
| Projections · 投影与编辑度 | [RankJoin](Enumeration/RankJoin.lean) · [RankCharge](Enumeration/RankCharge.lean) · [StarBatch](Enumeration/StarBatch.lean) | [降秩合并](../docs/RANK-CAP.md#split) · [分类计数](../docs/EDIT-DEGREE.md#charge) · [单中心归约](../docs/EDIT-DEGREE.md#star) |
| Missing answers · 已知表与缺陷 | [KnownGap](Enumeration/KnownGap.lean) · [DefectRegion](Enumeration/DefectRegion.lean) | [缺项](../docs/KNOWN-GAP.md#gap) · [扩张域](../docs/KNOWN-GAP.md#defect) |
| Net changes · 联合净差 | [NetRegion](Enumeration/NetRegion.lean) · [NetRoute](Enumeration/NetRoute.lean) · [NetSpan](Enumeration/NetSpan.lean) | [路径计数](../docs/NET-ROUTE.md#walk) · [区间](../docs/NET-ROUTE.md#time) |
| Merging and hardness · 合并与下界 | [NetMerge](Enumeration/NetMerge.lean) · [SunBatch](Enumeration/SunBatch.lean) | [切口](../docs/NET-CAP.md#pivot) · [赋值对应](../docs/SUN-BATCH.md#sat) |
| Sliding windows · 滑窗 | [BandPeel](Incidence/BandPeel.lean) · [SlideClock](Temporal/SlideClock.lean) | [边界表](../docs/SLIDE.md#band) · [时钟](../docs/SLIDE-CORE.md#guard) |
| Sign batches · 批量改号 | [BatchCap](Incidence/BatchCap.lean) | [多对象冻结判据](../docs/BATCH-CAP.md#test) |
| Mixed edits · 混合编辑 | [Exchange](Incidence/Exchange.lean) · [LiteralSwitch](Incidence/LiteralSwitch.lean) | [单层证全表与双向编辑](../docs/EXCHANGE.md#audit) |
| 共享替身与任意阶差 | [FaceCopies](Incidence/FaceCopies.lean) · [FaceReplica](Incidence/FaceReplica.lean) | [极小实例降阶](../docs/FACE-COPIES.md#drop) · [压缩与展开](../docs/FACE-COPIES.md#compression) · [接口保护](../docs/FACE-COPIES.md#port) |
| 局部极小性与跨阶冻结 | [FaceShadow](Incidence/FaceShadow.lean) · [FaceProduct](Incidence/FaceProduct.lean) · [FaceGuard](Incidence/FaceGuard.lean) | [记录过滤](../docs/RANK-ISOLATION.md#shadow) · [乘积下界](../docs/RANK-ISOLATION.md#profile) · [见证删除次序](../docs/RANK-ISOLATION.md#freeze) |
| 顶层见证与在线历程 | [FaceBranch](Incidence/FaceBranch.lean) · [HubHistory](Peeling/HubHistory.lean) | [分支与换点](../docs/FACE-BRANCH.md#local) · [限制二核](../docs/HUB-ONLINE.md#history) |
| 覆盖数与方向 | [HubTruss](Peeling/HubTruss.lean) · [ThreeHub](Peeling/ThreeHub.lean) · [HubOrientation](Peeling/HubOrientation.lean) | [三角形覆盖](../docs/HUBS.md) · [定向证明](../docs/HUB-TRANSFER.md#directed) |
| 任意正配额 | [KeyedDeficit](Incidence/KeyedDeficit.lean) · [QuotaTransfer](Incidence/QuotaTransfer.lean) · [QuotaCone](Multipartite/QuotaCone.lean) · [QuotaBlock](Multipartite/QuotaBlock.lean) | [两遍判据](../docs/QUOTA.md#test) · [全色互证](../docs/QUOTA.md#common) · [重数转移](../docs/QUOTA-COUNT.md#star) |
| 任意阶差的逐组需求 | [PartGap](Multipartite/PartGap.lean) · [GapCore](Multipartite/GapCore.lean) · [GapQuota](Multipartite/GapQuota.lean) · [GapStar](Multipartite/GapStar.lean) | [覆盖与等号](../docs/GAP.md#cover) · [顶点](../docs/GAP.md#core) · [换点](../docs/GAP.md#freeze) · [星投影](../docs/GAP-SHORT.md#star) |
| 符号与时序见证 | [LocalFlag](Incidence/LocalFlag.lean) | [局部相容性](../docs/PART-LINK.md#transfer) |
| 旧表判据与高阶门槛 | [KeyedPort](Incidence/KeyedPort.lean) · [PartLink](Multipartite/PartLink.lean) · [PartRigid](Multipartite/PartRigid.lean) | [边界](../docs/KEYED.md#port) · [等号与覆盖](../docs/PART-LINK.md#rigid) · [核验边界](../docs/PART-LINK.md#audit) |
| 任意逐部正向量 | [PartBudget](Multipartite/PartBudget.lean) · [PartProduct](Multipartite/PartProduct.lean) · [PartShield](Multipartite/PartShield.lean) · [PartStrip](Multipartite/PartStrip.lean) | [乘积](../docs/PART-BUDGET.md#count) · [线路](../docs/PART-BUDGET.md#circuit) · [核验边界](../docs/PART-BUDGET.md#audit) |
| 规则与多部支撑 | [Keyed](Incidence/Keyed.lean) · [PartFaces](Multipartite/PartFaces.lean) | [接口与根控制](../docs/KEYED.md) · [单团新生与低阈值](../docs/ONE-BIRTH.md#local) |
| [Incidence](Incidence/) · 统一理论 | [Incidence](Incidence/Incidence.lean) · [FaceCount](Incidence/FaceCount.lean) · [FaceBarrier](Incidence/FaceBarrier.lean) · [PortTransfer](Incidence/PortTransfer.lean) | [冻结侧](../docs/INCIDENCE.md) · [困难侧](../docs/PORTS.md) |
| [Incidence](Incidence/) · 带类型的面 | [ColorCount](Incidence/ColorCount.lean) · [ColorLayer](Incidence/ColorLayer.lean) · [ColorEdit](Incidence/ColorEdit.lean) · [ColorGraph](Incidence/ColorGraph.lean) | [多需求与图分界](../docs/COLOR.md) · [纸笔归约](../docs/COLOR-HARD.md) |
| [Incidence](Incidence/) · 最优预算 | [ColorSwap](Incidence/ColorSwap.lean) · [ColorCharge](Incidence/ColorCharge.lean) · [ColorSharp](Incidence/ColorSharp.lean) | [换点计数](../docs/SHARP.md#count) |
| [Incidence](Incidence/) · 闭星 | [ColorSelect](Incidence/ColorSelect.lean) · [ColorLocal](Incidence/ColorLocal.lean) | [局部重算](../docs/SHARP.md#star) |
| [Extremal](Extremal/) · 冻结极值 | [SaturationExact](Extremal/SaturationExact.lean) · [Tight](Extremal/Tight.lean) | [PDF §§2–3](../paper/main.pdf) |
| [Separation](Separation/) · 反向分离 | [JointThreshold](Separation/JointThreshold.lean) · [TwoNew](Separation/TwoNew.lean) | [PDF §4](../paper/main.pdf) |
| [Directed](Directed/) · 有向提升 | [Layers](Directed/Layers.lean) · [DirectedFreeze](Directed/DirectedFreeze.lean) | [PDF §5.2](../paper/main.pdf) · [directed reduction](../ATLAS.md#directed) |
| [Peeling](Peeling/) · 剥离与门 | [Cone](Peeling/Cone.lean) · [ButterflyCone](Peeling/ButterflyCone.lean) · [GateFamily](Peeling/GateFamily.lean) | [reductions](../docs/MATRIX.md) |
| [Online](Online/) · 在线归约 | [OnlineReduction](Online/OnlineReduction.lean) · [WordDriver](Online/WordDriver.lean) | [online](../docs/ONLINE.md) · [word RAM](../docs/WORDRAM.md) |
| [Bipartite](Bipartite/) · 二部 | [BiFreeze](Bipartite/BiFreeze.lean) · [BiTwo](Bipartite/BiTwo.lean) · [BiPrefix](Bipartite/BiPrefix.lean) · [BiTerminal](Bipartite/BiTerminal.lean) | [PDF §5.1](../paper/main.pdf) · [thresholds](../docs/BIPARTITE.md) · [stream](../docs/BISTREAM.md) |
| [Multipartite](Multipartite/) · 多部与标签 | [PartProfile](Multipartite/PartProfile.lean) · [ProfileAxis](Multipartite/ProfileAxis.lean) · [ProfileSAT](Multipartite/ProfileSAT.lean) | [fixed](../docs/POSITIVE.md) · [variable](../docs/DIMENSION.md) |
| [Temporal](Temporal/) · 时序 | [TimeWire](Temporal/TimeWire.lean) · [TimeTiles](Temporal/TimeTiles.lean) · [SpanDelta](Temporal/SpanDelta.lean) | [events and intervals](../docs/TEMPORAL.md) |
| [Signed](Signed/) · 符号 | [SignCover](Signed/SignCover.lean) · [SignedRing](Signed/SignedRing.lean) · [FlipPeel](Signed/FlipPeel.lean) | [caps](../docs/SIGNED.md) · [sign flips](../docs/RESIGN.md) |
| [Hypergraph](Hypergraph/) · 超图 | [RankLift](Hypergraph/RankLift.lean) · [HyperTriangle](Hypergraph/HyperTriangle.lean) · [UniformSeal](Hypergraph/UniformSeal.lean) | [three models](../docs/UNIFORM.md) · [freezing](../docs/UNIFORM-SEAL.md) |
| [Enumeration](Enumeration/) · 枚举与净差 | [DeltaFamily](Enumeration/DeltaFamily.lean) · [BiBatch](Enumeration/BiBatch.lean) · [SelectorPadding](Enumeration/SelectorPadding.lean) | [single edits](../docs/ENUMERATION.md) · [mixed batches](../docs/NET.md) · [rank four](../docs/RANK4.md) |

```sh
bash scripts/check.sh
lake env lean Lean/Bipartite/BiStreamReplay.lean
lake env lean Audit.lean
```
