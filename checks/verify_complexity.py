"""Warning-as-error build, full kernel replay and dependency audit for the LR cost proofs.

Run with the pinned toolchain and packages, e.g. lake env python -B
checks/verify_complexity.py --work-dir .lake/complexity-check. Use
--import-base PATH only on a new build to copy the source-bound LR
baseline after verifying it. The copy is always revalidated by module.
--resume validates all receipts, then recompiles any changed dependencies.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import verify_lr as lr
from verify_classification_export import inspect_export

BASE = "6c1a80212f452ac47b58c9e705df9f714df6e7727b0594b6db16702b69f6cf42"
PREFIX = "ThreeGlobal.ExchangeComplexity"
CONSUMER = "checks.ComplexityConsumer"
NS = "ThreePlane.Compute.LR."
JOINT = NS + "Complexity.Joint."
INDEPENDENT = "OrdinarySchubert.Partitions.Complexity."
ROOTS = ([INDEPENDENT + n for n in (
    "all_inputs", "incidence", "incidence_unique", "positive_iff", "complexity")]
    + [JOINT + n for n in ("positive", "solve_eq", "bounds", "spent_le", "rank_agreement")]
    + [NS + n for n in ("Complexity.combined", "Fast.trace_degree",
                       "Product.Atlas.Exact.tensor", "Product.Atlas.Exact.step_eq",
                       "Packed.round_le_layer", "Product.Dyadic.degree_grade")])
SCREEN = NS + "Complexity.Screen."
AUDITED = "OrdinarySchubert.Partitions.Screen."
ROOTS += [AUDITED + n for n in ("all_inputs", "incidence", "incidence_unique",
                               "positive_iff", "complexity")]
ROOTS += [SCREEN + n for n in ("positive", "solve_eq", "bounds", "clear_bound", "speed")]
ROOTS += [NS + n for n in (
    "Product.Atlas.Det.tensor", "Product.Atlas.Det.tensor_bounds", "Product.Atlas.Det.step_eq",
    "Separation.compute_clear", "Separation.no_uniform_exponent", "Separation.actual",
    "Separation.Saving.Example.screen", "Separation.Saving.check_eq", "Separation.Saving.prefix_le")]
ROOTS += [JOINT + "charge_windows"] + [NS + "Separation." + n for n in (
    "Saving.paid", "Saving.read_rebate", "greedy_min", "greedy_max", "marks_force",
    "cuts_length", "cuts_complete", "orbit_cover", "trace_windows", "level_windows",
    "strengthened_eq", "quick_eq", "floors_eq")]
EXTRA = [JOINT + n for n in ("solve", "choose", "forecast")] + [NS + n for n in (
    "Complexity.Screen.solve", "Separation.Saving.check", "Separation.strengthened",
    "Separation.assisted", "Separation.greedy", "Separation.quick", "Separation.floors", "Separation.bestCuts",
    "Product.Atlas.Det.prep", "Product.Atlas.Det.build", "Packed.algorithm", "Packed.fromPartitions", "Packed.best",
    "Product.Atlas.Exact.prep", "Product.Atlas.Exact.build", "Product.Atlas.build",
    "Product.Dyadic.transitionWithCost", "Product.Dyadic.degreeWithCost",
    "Score.Dyadic.algorithm", "Score.algorithm")]
REQUIRED = {CONSUMER, *("checks.Complexity" + n for n in (
    "Score", "Tensor", "Ticket", "Exact", "Dyadic", "Routes", "Separation", "Windows"))}
ENTRIES = lr.ENTRIES + EXTRA


class Plan(lr.Plan):
    @property
    def old(self):
        return [n for n in self.order if not n.startswith((PREFIX, lr.TWO))]

    @property
    def executable_roots(self):
        mods = {n for n in self.order if n.startswith((PREFIX, lr.TWO))}
        return sorted(mods - {d for n in mods for d in self.deps[n]})


def plan():
    base = lr.plan(True)
    lr.require(lr.fingerprint(base.hashes) == BASE, "Recheck baseline before updating the pin")
    files, order, checks = base.files.copy(), base.order.copy(), base.checks.copy()
    more = {"ThreeGlobal." + p.stem: p for p in (lr.ROOT / "ThreeGlobal").glob("ExchangeComplexity*.lean")}
    more.update({"checks." + p.stem: p for p in lr.CHECKS.glob("Complexity*.lean")})
    lr.require(PREFIX in more and REQUIRED <= more.keys(), "Missing proof or consumer")
    deps = base.deps.copy()
    busy = set()

    def visit(name):
        if name in files:
            return
        lr.require(name in more and name not in busy, "Unexpected import or cycle " + name)
        busy.add(name)
        imports = sorted(lr.dependencies(more[name]))
        ds = [d for d in imports if d.split(".")[0] not in lr.PACKAGES]
        for d in ds:
            visit(d)
        files[name], deps[name] = more[name], set(ds)
        (checks if name.startswith("checks.") else order).append(name)
        busy.remove(name)

    for n in sorted(more):
        visit(n)
    roots = base.roots + sorted(set(more) - {d for n in more for d in deps[n]})
    lr.require(lr.closure(roots, deps) == set(files), "Incomplete graph")
    tools = [lr.CHECKS / "verify_classification_export.py", Path(__file__).resolve()]
    for pattern in ("verify_complexity_*.py", "run_complexity*.lean"):
        tools.extend(lr.CHECKS.glob(pattern))
    h = {lr.project.key(p): lr.sha(p) for p in [*more.values(), *tools]}
    return Plan(files, deps, order, checks, roots, base.hashes | h, True)


def seed(path):
    # Copy only known products and their receipts. Never compile in the seed.
    target = lr.LIB
    path = path.resolve()
    lr.require(not target.is_relative_to(path) and not path.is_relative_to(target),
               "Keep baseline and new build separate")
    lr.LIB = path
    try:
        lr.verify_record(BASE)
        info = lr.plan(True)
        for name in info.files:
            receipt = lr.receipt_path(name)
            products = [path / p for p in lr.load(receipt)["out"]]
            if name in info.checks:
                products.append(lr.report_path(name))
            for file in [*products, receipt]:
                out = target / file.relative_to(path)
                out.parent.mkdir(exist_ok=True, parents=True)
                shutil.copyfile(file, out)
    finally:
        lr.LIB = target

def standalone(info):
    # Add all public solvers to the *restricted* IR traversal as well.
    template = lr.executable_source(info, ENTRIES)
    return lr.replace_once(template, "let mut todoLR := #[",
                           "let mut todoLR := #[``" + JOINT + "solve,``" + SCREEN + "solve,\n"
                           "    ``ThreePlane.Compute.LR.Separation.strengthened,")


def record(info, version):
    text = (lr.LIB / "guard.txt").read_text(encoding="utf-8")
    lr.require((lr.LIB / "guard.lean").read_text(encoding="utf-8") == standalone(info),
               "Changed guarded IR checker")
    lr.executable_summary(ENTRIES, text)
    report = lr.report_path(CONSUMER).read_text(encoding="utf-8")
    for n in [s for s in ROOTS if s.startswith((INDEPENDENT, AUDITED))]:
        lr.require(f"'{n}' depends on axioms" in report, "Missing flag consumer " + n)
    lr.require("Checked both cost routes" in lr.report_path("checks.ComplexityRoutes").read_text(
        encoding="utf-8"), "Missing route checks")
    lr.require("Window controls passed" in lr.report_path("checks.ComplexityWindows").read_text(
        encoding="utf-8"), "Missing row certificates")
    return dict(lr.evidence(info, version, ENTRIES),
                guarded={n: lr.sha(lr.LIB / n) for n in ("guard.lean", "guard.txt")},
                baseline=BASE, added_modules=sum(n.startswith(PREFIX) for n in info.files))


def revalidate(info, tool):
    pin = lr.fingerprint(info.hashes)
    lr.require(lr.sha(lr.LIB / "sources.json") == pin, "Changed inputs")
    lr.require(lr.load(lr.LIB / "artifacts.json") == lr.verify_artifacts(info, tool),
               "Changed artifacts")
    lr.require(record(info, tool) == lr.load(lr.LIB / "passed.json"), "Changed reports")
    print("Matched all inputs, objects and reports", pin, flush=True)


def export(info, env, tool, check):
    system = Path(subprocess.check_output(["lean", "--print-prefix"], text=True, env=env).strip())
    exe = shutil.which("leanexport", path=str(system / "bin"))
    chk = shutil.which(check, path=str(system / "bin"))
    lr.require(exe and chk, "Missing exporter or checker")
    with tempfile.TemporaryDirectory(prefix="cost-export-", dir=lr.LIB) as tmp:
        data = Path(tmp) / "roots.ndjson"
        print("Exporting", len(ROOTS), "roots", flush=True)
        with data.open("wb") as out:
            subprocess.run([exe, CONSUMER, "--", *ROOTS], cwd=lr.ROOT, env=env,
                           stdout=out, check=True)
        print("Inspecting", data.stat().st_size, "bytes", flush=True)
        report = inspect_export(data, ROOTS)
        lr.require(report["lean"]["version"] == (lr.ROOT / "lean-toolchain").read_text()
                   .strip().split(":v")[-1], "Wrong toolchain")
        print("Independent kernel replay of", report["theorems"], "theorems", flush=True)
        subprocess.run([chk, "--from-export", str(data)], cwd=lr.ROOT, env=env, check=True)
        lr.require(lr.sha(data) == report["sha256"] and plan() == info, "Changed input")
        revalidate(info, tool)
        lr.save(lr.LIB / "export.json", dict(export=report, checker=check, replay="passed",
                sources_sha256=lr.fingerprint(info.hashes), exporter_sha256=lr.sha(Path(exe)),
                checker_sha256=lr.sha(Path(chk))))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--work-dir", type=Path, default=lr.ROOT / ".lake" / "complexity-check")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--resume", action="store_true")
    mode.add_argument("--import-base", type=Path)
    mode.add_argument("--check-record", action="store_true")
    mode.add_argument("--plan", action="store_true")
    mode.add_argument("--export", choices=("leanchecker", "leanchecker-paranoid"))
    p.add_argument("--expect-sources")
    p.add_argument("--compile-only", action="store_true")
    args = p.parse_args()
    lr.LIB = lr.local_workspace(args.work_dir)
    info = plan()
    pin = lr.fingerprint(info.hashes)
    print(len(info.files), "proofs and consumers,", len(info.hashes), "inputs", pin, flush=True)
    lr.require(not args.expect_sources or args.expect_sources == pin, "Different fingerprint")
    if args.plan:
        return
    env, tool = lr.environment()
    if args.check_record or args.export:
        revalidate(info, tool)
        if args.export:
            export(info, env, tool, args.export)
        return
    marker = lr.LIB / "complexity-workspace"
    if args.resume:
        lr.require(marker.is_file() and marker.read_text() == "complexity-v1\n",
                   "Use a dedicated cost verification directory")
    lr.workspace(args.resume)
    lr.write(marker, "complexity-v1\n")
    if args.import_base:
        seed(args.import_base)
    env.update(TEMP=str(lr.LIB), TMP=str(lr.LIB), TMPDIR=str(lr.LIB))
    hashes = lr.build(info, env, tool, True, {}, 1)
    for key, h in info.hashes.items():
        lr.require(lr.sha(lr.ROOT / key) == h, "Changed input " + key)
    if args.compile_only:
        print("Compilation only. No verification record generated.", flush=True)
        return
    lr.require(plan() == info, "Proof list changed")
    lr.audit(info, env, ENTRIES)
    path = lr.LIB / "guard.lean"
    lr.write(path, standalone(info))
    log = lr.run(env, "-R", str(lr.LIB), str(path))
    lr.write(lr.LIB / "guard.txt", log)
    print(lr.executable_summary(ENTRIES, log), flush=True)
    lr.require(lr.verify_artifacts(info, tool) == hashes, "Artifacts changed during audit")
    lr.require(plan() == info, "Proof inputs changed during audit")
    lr.save(lr.LIB / "sources.json", info.hashes)
    lr.save(lr.LIB / "artifacts.json", hashes)
    lr.save(lr.LIB / "passed.json", record(info, tool))
    print("Verified", pin, flush=True)


if __name__ == "__main__":
    main()
