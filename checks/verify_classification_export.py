"""Check the Mathlib-only specification and replay the exported proof closure.

From the checkout, with Mathlib cached, run
    lake env python -B checks/verify_classification_export.py --jobs 2

Uses a fresh project build. No network or prebuilt project modules are needed.
The export is about one GB and is discarded after replay. The normal project
verifier and its broader coverage are separate from this selected-root check.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import verify_three_global as project


ROOTS = [
    "ThreePlane.Exchange.rankConstruction",
    "ThreePlane.Exchange.Problem.full",
    "ThreePlane.Place.schubert_full",
    "ThreePlane.Place.schubert_occurs_iff",
    "ThreePlane.Place.schubert_classification",
    "ThreePlane.Exchange.Realize.realize_both",
    "ThreePlane.Place.schubert_recovery",
    "ThreePlane.Place.schubert_tower",
    "ThreePlane.Place.arithmetic_classification",
    "ThreePlane.Place.schubert_rank_queries",
    "ThreePlane.Place.schubert_unordered_iff",
    "ThreePlane.Place.schubert_solution_field",
    "ThreePlane.Place.schubert_rank_table",
    "ThreePlane.Place.arithmetic_regular_realization",
    "ThreePlane.Place.schubert_unordered_compare",
    "ExplicitFlagAudit.unrestricted",
    "ExplicitFlagAudit.exact_list",
    "IndependentPrimary.specific_both",
    "IndependentPrimary.all_incidence",
    "ExplicitDistanceAudit.raw_decode",
    "ExplicitArithmeticAudit.classification",
    "ExplicitUnorderedAudit.decode_none_iff_no_shape",
    "ExplicitFieldAudit.raw",
    "IndependentFieldAuto.independently",
    "OrdinarySchubert.every_choice",
    "OrdinarySchubert.forward",
    "OrdinarySchubert.classification",
    "OrdinarySchubert.incidence",
    "OrdinarySchubert.incidence_classification",
]
EXTRA = ("checks/ClassificationStatement.lean", "checks/ClassificationConsumer.lean",
         "checks/ClassificationTypes.lean", "checks/verify_classification_export.py")


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as src:
        for block in iter(lambda: src.read(2**20), b""):
            h.update(block)
    return h.hexdigest()


def inspect_export(path, roots):
    """Inspect the named theorem bodies and exact axioms before kernel replay."""
    # Keep numeric and string components distinct, including strings with dots.
    names = {0: ()}
    theorem_names, axioms = set(), set()
    with path.open("rb") as src:
        meta = json.loads(next(src))["meta"]
        if meta["format"]["version"] != "3.1.0":
            raise ValueError("Unexpected Lean export format")
        for line in src:
            if line.startswith(b'{"in":'):
                item = json.loads(line)
                key = item["in"]
                if "str" in item:
                    field = item["str"]
                    part = field["str"]
                else:
                    field = item["num"]
                    part = field["i"]
                parent = names[field["pre"]]
                names[key] = parent + (part,)
            elif line.startswith(b'{"axiom":'):
                decl = json.loads(line)["axiom"]
                axioms.add(names[decl["name"]])
            elif line.startswith(b'{"thm":'):
                decl = json.loads(line)["thm"]
                if not isinstance(decl["value"], int):
                    raise ValueError("Missing theorem body")
                theorem_names.add(names[decl["name"]])
    if axioms != {("propext",), ("Classical", "choice"), ("Quot", "sound")}:
        raise ValueError(f"Unexpected axioms {axioms}")
    if missing := {r for r in roots if tuple(r.split(".")) not in theorem_names}:
        raise ValueError(f"Missing theorem bodies {missing}")
    axiom_names = sorted(".".join(parts) for parts in axioms)
    return dict(lean=meta["lean"], theorems=len(theorem_names), axioms=axiom_names,
                roots=roots, sha256=digest(path))


def main():
    if sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or later")
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--checker", choices=["leanchecker", "leanchecker-paranoid"],
                        default="leanchecker")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("Use a positive job count")
    os.chdir(project.ROOT)
    lean = shutil.which("lean")
    if not lean or "LEAN_PATH" not in os.environ:
        raise SystemExit("Run inside lake env")
    sysroot = Path(subprocess.check_output([lean, "--print-prefix"], text=True).strip())
    bin_dir = sysroot / "bin"
    exporter = shutil.which("leanexport", path=str(bin_dir))
    checker = shutil.which(args.checker, path=str(bin_dir))
    if not exporter or not checker:
        raise SystemExit("Missing exporter or checker in the pinned toolchain")

    src = project.sources()
    names = project.order(src, ("ThreeGlobal",))
    manifest = project.OUT / "sources.json"

    def inputs():
        if json.loads(manifest.read_bytes()) != project.fingerprints(src):
            raise ValueError("Regenerate three-global-evidence before this check")
        return {"manifest": digest(manifest), "extra": {p: digest(Path(p)) for p in EXTRA}}

    before = inputs()
    expected = Path("lean-toolchain").read_text().strip().split(":v")[-1]
    if "version " + expected + "," not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError("Unexpected Lean version")
    work = project.ROOT / ".lake"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="classification-", dir=work) as tmp:
        other = [p for p in os.environ["LEAN_PATH"].split(os.pathsep)
                 if p and (not Path(p).resolve().is_relative_to(project.ROOT)
                           or Path(p).resolve().is_relative_to(work / "packages"))]
        env = dict(os.environ, LEAN_NUM_THREADS="1",
                   LEAN_PATH=os.pathsep.join([tmp, *other]))

        def build(name):
            base = name.replace(".", "/")
            out = Path(tmp) / (base + ".olean")
            out.parent.mkdir(exist_ok=True, parents=True)
            print("check", name, flush=True)
            result = subprocess.run([lean, "-j1", "-DwarningAsError=true", "-o",
                                     str(out), base + ".lean"], env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                    encoding="utf-8")
            if result.returncode:
                raise RuntimeError(result.stdout[-6000:])
            if name in {"checks.ClassificationConsumer", "checks.ClassificationTypes"}:
                print(result.stdout, flush=True)
                return result.stdout.strip()

        # These propositions and the independent-choice lemma must elaborate
        # before the first Schubert library module exists on this path.
        build("checks.ClassificationStatement")
        project.parallel_build(src, names, set(), build, args.jobs)
        build("checks.ThreeGlobalRaw")
        statements = build("checks.ClassificationConsumer")
        dependencies = build("checks.ClassificationTypes")
        data = Path(tmp) / "classification.ndjson"
        print("Exporting proof dependencies", flush=True)
        with data.open("wb") as out:
            subprocess.run([exporter, "checks.ClassificationConsumer", "--", *ROOTS],
                           env=env, check=True, stdout=out)
        report = inspect_export(data, ROOTS)
        if report["lean"]["version"] != expected:
            raise ValueError("Wrong version in proof export")
        print("Replaying from an empty environment", flush=True)
        subprocess.run([checker, "--from-export", str(data)], env=env, check=True)
        if inputs() != before or report["sha256"] != digest(data):
            raise RuntimeError("Changed input or proof export during verification")
        trace = project.OUT / "classification-types.txt"
        trace.write_text(statements + "\n\n" + dependencies + "\n", encoding="utf-8", newline="\n")
        record = dict(before, modules=len(names), export=report, checker=args.checker,
                      types_sha256=digest(trace), replay="passed")
        text = json.dumps(record, sort_keys=True, indent=2) + "\n"
        (project.OUT / "classification.json").write_text(text, encoding="utf-8", newline="\n")
        print(text)


if __name__ == "__main__":
    main()
