"""Match the archived complexity evidence against current inputs, without running Lean.

The --index mode additionally checks the exact staged blobs. Use verify_complexity.py
and the separate block and price proof scripts for a new kernel run.
"""
import argparse
from pathlib import Path

import check_block_proof
import check_price_proof
import verify_complexity as cost
from verify_lr import require

lr = cost.lr
PIN = "6d3e5d7a9b4eedc8619ca20b26733b2b2ac1bd9a13bc6cbf9082b40357a220d4"
SUPPLEMENT = "0b27ccf60f6bce7110d91948621637027b15aa43271b0180ed078207bcbadcb1"


def inspect(report, roots):
    require(report["replay"] == "passed" and report["export"]["roots"] == roots
            and report["export"]["axioms"] == ["Classical.choice", "Quot.sound", "propext"],
            "Unexpected export closure")
    print("Matched", len(roots), "exported roots and",
          report["export"]["theorems"], "theorems with dependencies")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", action="store_true")
    args = parser.parse_args()
    archive = lr.LIB = lr.ROOT / "complexity-evidence"
    info = cost.plan()
    require(lr.fingerprint(info.hashes) == PIN == lr.sha(archive / "sources.json"),
            "Different verification inputs")
    require(lr.sha(archive / "supplement.json") == SUPPLEMENT, "Changed evidence index")
    extra = lr.load(archive / "supplement.json")
    for name, digest in extra.items():
        require(lr.sha(lr.ROOT / name) == digest, "Different file " + name)
    record = lr.load(archive / "passed.json")
    lr.check_compiler(record["lean"])
    require(record == cost.record(info, record["lean"]), "Different audit reports")
    require(set(lr.load(archive / "artifacts.json")) == set(info.files), "Incomplete receipts")
    primary = lr.load(archive / "export.json")
    require(primary["sources_sha256"] == PIN and primary["checker"] == "leanchecker-paranoid",
            "Different main replay")
    inspect(primary, cost.ROOTS)
    price = lr.load(archive / "cutoff.json")
    require(price["base"] == PIN and price["source_sha256"] == extra["checks/PriceLimit.lean"]
            and price["example_sha256"] == extra["checks/PriceExample.lean"], "Price sources")
    inspect(price, check_price_proof.ROOTS)
    words = lr.load(archive / "recurrence.json")
    require(words["source_sha256"] == extra["checks/BlockRecurrence.lean"], "Recurrence source")
    inspect(words, check_block_proof.ROOTS)
    for proof in (price, words):
        for field in ("checker_sha256", "exporter_sha256"):
            require(primary[field] == proof[field], "Different " + field)
        require(proof["compiler"] == record["lean"], "Different Lean version")
    if args.index:
        from verify_partition_record import check_index
        check_index({**info.hashes, **extra, **{lr.project.key(p): lr.sha(p) for p in
                     (archive / "supplement.json", Path(__file__).resolve())}})
    print("Matched", len(info.hashes), "pinned inputs and", len(info.files), "modules")
    print(*record["replay"], *record["bodies"], record["executable"], sep="\n")
    print("Archive consistency only. No proof objects were loaded.")


if __name__ == "__main__":
    main()
