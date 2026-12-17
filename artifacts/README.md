# Reproducing the six result groups

[中文指南](README.zh.md) · [Theory matrix](../README.md) · [Proof map](../THEOREMS.md) · [Related work](../docs/PRIORITY.md) · [Reference run](checks.txt) · [105 result sections](RESULTS.md)

This is the public development repository. Its URL, history and historical manuscripts identify contributors. Keep the public URL out of anonymous submissions. The exporter below builds independent source packages without the public guides, repository metadata or draft papers. Matching public code or results can still be found by search.

## Run from the repository root

Use Linux, Bash, Python 3.11 or newer with assertions enabled, Lean 4.19.0 and Lake. The [toolchain](../lean-toolchain) pins Lean. All Python dependencies are in the standard library. Inputs are generated locally. Our recorded run used CPython 3.12.3. No external data or accounts are required once tools are installed.

```bash
python3 -B artifacts/verify.py --paper 01
python3 -B artifacts/verify.py --lean
python3 -B scripts/check_guide.py
python3 -B scripts/bench_interval.py
python3 -B artifacts/package.py /tmp/results-review
```

The first command is a small example. The second runs all six finite suites and the full [audit](../scripts/check.sh), including the optional extensions in the research library. Expect `PASS 01 02 03 04 05 06` and `PASS. 3234 declarations checked.` The third validates bilingual navigation. The fourth reproduces a [synthetic timing table](interval.csv), which is excluded from correctness checks. The last writes one ZIP per row. Select one with `--paper 03`. See [suite selection](verify.py) and [module roots](package.py).

## Evidence by result

| ID | Claim and proof | Formal entry points | Independent check and scope |
|---|---|---|---|
| 01 | [Frozen saturation and one insertion](../THEOREMS.md#manuscript) | [Upper bound](../Lean/Extremal/SaturationExact.lean) · [budget](../Lean/Extremal/Threshold.lean) · [one birth](../Lean/Separation/JointThreshold.lean) · [two births](../Lean/Separation/TwoNew.lean) | [Rebuild extremizers](../scripts/check_saturation.py) for orders 9–14. Expect 45, 60, 90, 135, 180 and 270 changed sets. Only persistent edges enter the truss comparison. |
| 02 | [Transversal exponent](../THEOREMS.md#fiber-rank) · [mixed updates](../THEOREMS.md#masked-pairs) · [space and product](../docs/RANK-STREAM.md) | [Local codes](../Lean/Incidence/FiberCount.lean) · [history](../Lean/Incidence/RankStream.lean) · [exception bound](../Lean/Incidence/BlockTail.lean) · [reconstruction](../Lean/Incidence/MaskWeight.lean) · [digits](../Lean/Incidence/MaskDigits.lean) | [Prefix oracle](../scripts/check_rank_stream.py) and [CNFs](../scripts/check_mask_weight.py). Total output and exposure lower bounds require weak SETH for unrestricted CNF. General space and time are paper proofs. |
| 03 | [Distinct intervals](../THEOREMS.md#interval-peel) · [FIFO summaries](../docs/SLIDE.md#band) | [Level assignment](../Lean/Incidence/IntervalPeel.lean) · [cut and equality](../Lean/Incidence/BandPeel.lean) | [Direct peeling](../scripts/check_interval_peel.py) · [adjacent windows](../scripts/check_band_peel.py) · [benchmark](../scripts/bench_interval.py). Constant time requires fixed radius and one event per tick. The implementation and schedules are separate from the Lean checks. |
| 04 | [Core response forest](../THEOREMS.md#core-forest) · [adaptive decision depth](../THEOREMS.md#chain-depth) | [Insertions](../Lean/Incidence/CoreForest.lean) · [deletions](../Lean/Incidence/ForestLoss.lean) · [game](../Lean/Incidence/ChainGame.lean) | [All masks](../scripts/check_core_forest.py) · [small games](../scripts/check_chain_depth.py) · [hosts](../scripts/check_chain_hosts.py). One direction per batch. The circuit compiler and PSPACE classification are paper arguments. |
| 05 | [Joint simplex and intersection support](../THEOREMS.md#blend) | [Replacement](../Lean/Incidence/BlendUnit.lean) · [projection](../Lean/Incidence/BlendFlow.lean) · [payment](../Lean/Incidence/BlendScale.lean) | [Network checks](../scripts/check_blend.py) · [rank boundaries](../scripts/check_rank_switch.py). Port lemmas do not certify the full geometry, alternative private-arm construction or computational reductions. |
| 06 | [Nonadaptive subtree queries](../THEOREMS.md#tree-probes) | [Paths](../Lean/Incidence/ProbeBlocks.lean) · [ranks](../Lean/Incidence/ProbeRanks.lean) · [count](../Lean/Incidence/ProbeCount.lean) · [faces](../Lean/Incidence/ProbeFaces.lean) | [Tree and graph oracles](../scripts/check_tree_probes.py). Deterministic exact queries, fixed read addresses, adaptive writes. The probability extraction is outside Lean. |

## Verify a review archive

Run `bash artifacts/check_packages.sh` to rebuild and test all six archives outside the checkout. To inspect just one, follow the commands below.

```bash
out=$(mktemp -d)
python3 -B artifacts/package.py "$out" --paper 03
python3 -m zipfile -e "$out/review-03.zip" "$out/extracted"
cd "$out/extracted"
sha256sum -c SHA256SUMS
bash run.sh
bash scripts/check.sh
```

Each archive contains its own declaration list and dependency closure. Reference audit counts for 01 through 06 are 14, 96, 17, 93, 27 and 17 respectively. They need not sum to the library total. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The [full declaration list](../Audit.lean) defines the audit boundary. A passing build checks statements with their exact hypotheses. It cannot settle originality, completeness of the mathematical reduction, or performance claims. The exporter filters direct identifiers and uses fixed ZIP timestamps. Before external distribution inspect attribution requirements, comments, metadata and the hosting service's identity settings. No review service is contacted by these commands.
