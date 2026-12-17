"""Run deterministic finite checks. No Python packages outside the standard library."""
import argparse
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SUITES = {
    "01": "saturation",
    "02": "fiber_rank edit_overlap masked_pairs rank_stream mask_weight",
    "03": "interval_peel band_peel",
    "04": "core_forest chain_depth chain_hosts forest_lift",
    "05": "blend rank_switch",
    "06": "tree_probes",
}


def run(suites):
    for key, names in suites.items():
        for stem in names.split():
            name = "check_" + stem + ".py"
            print(f"[{key}] {name}", flush=True)
            subprocess.run([sys.executable, "-B", "scripts/" + name], cwd=ROOT, check=True)
    print("PASS", " ".join(suites), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper", choices=SUITES)
    parser.add_argument("--lean", action="store_true", help="also run the repository-wide Lean audit")
    args = parser.parse_args()
    run({args.paper: SUITES[args.paper]} if args.paper else SUITES)
    if args.lean:
        subprocess.run(["bash", "scripts/check.sh"], cwd=ROOT, check=True)
