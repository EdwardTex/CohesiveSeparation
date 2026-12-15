# Results and declaration map

Read each statement with its Lean hypotheses. In the undirected results, freezing means equality of threshold memberships for all vertices and all **old** edges. Write C, T, D for the vertex-label count, old-edge-label count and maximal-clique symmetric difference.

| Manuscript result | Formal entry points |
|---|---|
| Frozen upper bound for arbitrary comparable graphs of order at least 9 | [SaturationExact.upper](SaturationExact.lean) |
| Construction, attainment and budget equivalence | [Tight.sharp](Tight.lean), [SaturationExact.saturation](SaturationExact.lean), [Threshold.iff_budget](Threshold.lean) |
| Complement counting bounds | [Atoms.unrestricted](Atoms.lean), [PathBound.lowDegree](PathBound.lean), [Heavy.sideOrClosed](Heavy.lean), [LastCase.cluster](LastCase.lean) |
| One birth restricts levels, D = 1 implies T = 0 | [OneChange.oneLevel and frozen](OneChange.lean), [JointThreshold.necessary](JointThreshold.lean) |
| C = n or all old edges change under one insertion | [CoreTruss](CoreTruss.lean), [ExactChannels](ExactChannels.lean) |
| D = 2 with one birth and one loss, or two births | [JointThreshold.quadratic](JointThreshold.lean), [DoubleBirth.quadratic](TwoNew.lean) |
| Bicore preservation and the square-host bound for closed projections | [BiFreeze.noInsertion](BiFreeze.lean), [BiFreeze.allBudgets and sharpSquare](CrownCycle.lean) |
| Seven-layer rigidity and budget translation | [Cohesive.reduction](Cohesive.lean), [Cohesive.transfer](Transfer.lean) |

The biclique count uses the closed-pair convention, including empty shores. The transfer theorem uses layer capacities. Completing physical host representations and deriving complexity-class claims are separate tasks.

## Additional library results

| Scope | Entry points |
|---|---|
| Recover a loopless graph from all labelled maximal cliques | [CliqueReadout.recover](CliqueReadout.lean) |
| Symmetric directed lifting | [DirectedFreeze](DirectedFreeze.lean) |
| Round-by-round lifting and projection of supported witnesses | [Layers.exactRounds](Layers.lean), [Layers.maximal](Maximal.lean) |
| Reachability and a bipartite 3-core gadget | [SilentCore.query](SilentCore.lean) |
| Triangle and butterfly projection under realization or layout assumptions | [SilentAnchors.equivalence](SilentAnchors.lean), [SilentBitruss.transfer](SilentBitruss.lean) |
| Finite motif inventories and Boolean circuit readout under wiring assumptions | [TilePeel.query](TilePeel.lean), [TileGeometry.allLabels](TileGeometry.lean), [TileCircuit](TileCircuit.lean) |

The supplemental implications rely on their layout, realization, or wiring premises. The repository does not assert that every motif family satisfies them. Only declarations listed in [Audit.lean](Audit.lean) are included in the explicit per-declaration audit. The build checks all library modules.

## Matrix extensions

[Core to triangle support](MATRIX.md) · [Cone.exact, membership, edit, coreThree](Cone.lean)

[Core to butterfly support and silent negative instances](MATRIX.md) · [ButterflyCone](ButterflyCone.lean) · [SilentCones.query](SilentCones.lean)

[All-level certificate](Capped.lean) · [Physical regression checks](scripts/check_caps.py)

[Profile coordinates, signed matching and intermediate snapshots](ProfileAxis.lean) · [Matrix and scope](ATLAS.md)

[Physical triangle blocks](TriangleBlock.lean) · [TriangleCap.labels, edit, frozen, backQuery](TriangleCap.lean)

[Physical butterfly blocks](ButterflyBlock.lean) · [ButterflyCap.labels, edit, frozen, backQuery](ButterflyCap.lean)

## Online reductions

The [dynamic extension](ONLINE.md) is separate from the manuscript. The [finite word RAM reduction](WORDRAM.md) starts from a supplied program, heap and layout. Uniform preprocessing, general machine compilation and the asymptotic OMv corollary remain paper arguments.

| Finite statement | Entry points |
|---|---|
| Bilinear query, empty initial switches, and one insertion or idle slot | [Online.query, start, singleStep](OnlineDAG.lean) |
| Three physical hosts, exact edits, frozen thresholds | [Online.answers, edits, allFrozen](OnlineHosts.lean) |
| Quadratic list covers for physical vertices and edge records | [HostSize.quadratic](HostSize.lean) |
| Bounded execution, timeout, and exact memory restoration | [Rollback.accounting, outcome, cutoff](Rollback.lean) |
| Change flag, negative sequences, and online readout | [Online.flag, silence, transfer](OnlineReduction.lean) |
| Truss profile for overlapping five-vertex cliques | [TwoBirthHost.labels](TwoBirthHost.lean) |
| Classification of maximal-clique births and exclusion of losses | [TwoBirthHost.delta, noLoss](TwoBirthDelta.lean) |
| Constant cores, two births per insertion, physical size and rollback reduction | [TwoBirthHost.four, actual, frozen, flag, sparse, transfer](TwoBirthOnline.lean) |
| Word instructions, precise cutoff and tagged memory | [exactTime](WordRAM.lean), [replay, bounded](WordBanks.lean), [stream, safe](WordStream.lean) |
| Fixed switch table, four physical layouts, per-call interface | [physical](WordSchedule.lean), [names, promised](WordHosts.lean), [Layout.complete, transfer](WordAPI.lean) |
| Bank addressing, instruction decoding and installation | [disjoint, unpack_pack, installed](WordSpace.lean) |
| Online answers, traffic, finite speedup and setup bounds | [simulate, prefixBits, reduction, capacity, setup](WordDriver.lean) |
