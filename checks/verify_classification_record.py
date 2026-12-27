"""Read-only consistency check for the saved Grassmannian classification evidence.

Run python -B checks/verify_classification_record.py. No Lean installation is
needed. This detects stale records, not incorrect proofs. For proof checking
run the two fresh builds described in docs/ClassificationChecks.md.
"""
import json
import re

import verify_three_global as project
import verify_classification_export as selected


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def main():
    evidence = project.OUT
    sources = project.sources()
    modules = sorted(project.order(sources, ("ThreeGlobal",)))
    manifest = evidence / "sources.json"
    expected = json.loads(manifest.read_bytes())
    actual = project.fingerprints(sources)
    changed = [k for k in sorted(actual.keys() | expected.keys())
               if actual.get(k) != expected.get(k)]
    require(not changed, f"Changed build inputs {changed}")
    log = (evidence / "verification.txt").read_text(encoding="utf-8")
    compiled = re.findall(r"^check (\S+)$", log, re.M)
    replay = re.findall(r"^replayed (\S+) (\d+)$", log, re.M)
    total = sum(int(n) for _, n in replay)
    require(sorted(compiled) == modules, "Clean build does not cover the project")
    require(sorted(m for m, _ in replay) == modules, "Different replay coverage")
    require(log.strip().endswith(
        f"Passed {len(modules)} modules with {total} constant entries\n"
        f"Verified {len(modules)} modules and {len(actual)} fingerprints."),
        "Inconsistent build or replay totals")
    print(f"Matched {len(actual)} inputs, {len(modules)} modules and {total} replay entries.")

    raw = (evidence / "explicit.txt").read_text(encoding="utf-8")
    match = re.search(r"^Modules (\d+) unique safe (\d+) of which theorem (\d+) "
                      r"duplicates (\d+) excluded (\d+)", raw, re.M)
    require(match, "Missing full dependency counts")
    count, safe, thms, repeated, excluded = map(int, match.groups())
    require(count == len(modules) and safe + repeated + excluded == total,
            "Mismatch between raw declarations and replay")
    bodies = (evidence / "classification-bodies.txt").read_text(encoding="utf-8")
    for name in ("checks/ClassificationBodies.lean", "three-global-evidence/sources.json"):
        h = selected.digest(project.ROOT / name)
        require(f"{name} SHA256 {h}" in bodies, f"Stale body check for {name}")
    require(bodies.strip().endswith(
        f"Rechecked {thms + repeated} stored theorem bodies under distinct names"),
        "Mismatch in stored theorem count")

    record = json.loads((evidence / "classification.json").read_bytes())
    require(record["manifest"] == selected.digest(manifest), "Changed source manifest")
    require(record["modules"] == len(modules) and record["replay"] == "passed",
            "Missing export replay result")
    extra = {k: selected.digest(project.ROOT / k) for k in selected.EXTRA}
    require(record["extra"] == extra, "Changed specification or export inputs")
    export = record["export"]
    require(export["roots"] == selected.ROOTS, "Different exported theorem list")
    require(export["axioms"] == ["Classical.choice", "Quot.sound", "propext"],
            "Unexpected export axioms")
    require(re.fullmatch("[0-9a-f]{64}", export["sha256"]), "Missing proof file digest")
    trace = evidence / "classification-types.txt"
    require(record["types_sha256"] == selected.digest(trace), "Changed theorem type report")
    text = trace.read_text(encoding="utf-8")
    for root, type_rank, proof_rank in [
        ("ThreePlane.Place.schubert_full_of_rank", True, False),
        ("ThreePlane.Exchange.Realize.realize_both", False, False),
        ("ThreePlane.Place.schubert_full", False, True),
        ("ThreePlane.Place.schubert_classification", False, True),
        ("OrdinarySchubert.forward", False, True),
        ("OrdinarySchubert.classification", False, True),
        ("OrdinarySchubert.incidence", False, True),
        ("OrdinarySchubert.incidence_classification", False, True),
    ]:
        for only_type in [True, False]:
            proved = proof_rank and not only_type
            line = (f"{root}, type only {str(only_type).lower()}, reaches rank proposition "
                    f"{str(type_rank or proved).lower()}, reaches rank proof {str(proved).lower()}")
            require(line in text.splitlines(), f"Unexpected rank provenance at {root}")
    print(f"Matched the records for {thms + repeated} proof bodies and "
          f"{len(selected.ROOTS)} selected theorems. No Lean proofs were rerun.")


if __name__ == "__main__":
    main()
