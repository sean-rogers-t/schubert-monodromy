"""Build and replay the Littlewood-Richardson proofs.

From the repository root, use lake env python -B checks/verify_lr.py
after preparing the pinned external dependencies. By default copy only
old project modules verified against the partition evidence AND the local
partition-check receipts. Use --fresh to compile the entire closure instead.
A resumed build still validates every file and always reruns both kernel
checks and the executable audit. Use --work-dir for a separate local
drive. Use --plan to get an exact input fingerprint and --expect-sources
to enforce it. Previous partition evidence is only read.
"""
from __future__ import annotations

import argparse
import concurrent.futures as futures
import heapq
from collections import Counter
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

import verify_three_global as project

ROOT = project.ROOT
LIB = ROOT / ".lake" / "lr-check"
SEED = ROOT / ".lake" / "partition-check"
ARCHIVE = ROOT / "partition-evidence"
CHECKS = ROOT / "checks"
TARGET = "ThreeGlobal.ExchangeLRAlgorithm"
TWO = "ThreeGlobal.ExchangeLR"
REPLAY = "checks.LRReplay"
BASELINE = "c6f9850b68dab40865fa231d6b3a18d8f28a587b3e7e8e6814365f691379a038"
BASELINE_RECORD = "2aa9d7079b2d47a5ba04177411829c4530d39d3a9e7f629fd1ee2335869d9d4b"
SUFFIXES = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")
PACKAGES = {"Lean", "Init", "Batteries", "Std", "Mathlib"}
PREFIXES = {"ThreePlane", "ThreeCover", "ThreeFlags", "ThreeBridge",
            "ThreeTest", "ThreeGlobal", "Schubert"}
FLAGS = ("-j1", "-DwarningAsError=true")
SEED_OBJECTS = "f703dea86488f337a5dd09bd61e4b09bbeb1db10a34e0665de94b34f27b7fdc2"
PUBLIC = ("ThreePlane.Compute.LR.algorithm_eq", "ThreePlane.Compute.LR.algorithm_positive",
          "ThreePlane.Compute.LR.Orbit.inhabited_iff",
          "ThreePlane.Compute.LR.Orbit.support_length_le",
          "ThreePlane.Compute.LR.Orbit.hit_iff",
          "ThreePlane.Compute.LR.Orbit.fromTwo_cost",
          "ThreePlane.Compute.LR.Orbit.report_eq",
          "ThreePlane.Compute.LR.Orbit.report_iff",
          "ThreePlane.Compute.LR.Orbit.symmetric",
          "ThreePlane.Compute.LR.Orbit.levels",
          "ThreePlane.Compute.LR.Orbit.rank",
          "ThreePlane.Compute.LR.Orbit.bucket",
          "ThreePlane.Compute.LR.Product.fromPartitions_iff",
          "ThreePlane.Compute.LR.Profiles.criterion", "ThreePlane.Compute.LR.Positive.nonempty_iff",
          "ThreePlane.Compute.LR.Positive.test_iff",
          "ThreePlane.Compute.LR.algorithm_degree", "ThreePlane.Compute.LR.bounded_core",
          "ThreePlane.Compute.LR.adaptive_charge", "ThreePlane.Compute.LR.Fast.Cost.charge_le",
          "ThreePlane.Compute.LR.Signed.adaptive_size",
          "ThreePlane.Compute.LR.Signed.grouped_prefix_size",
          "ThreePlane.Compute.LR.Product.transitionWithCost_spec",
          "ThreePlane.Compute.LR.bounded_algorithm_shifted",
          "ThreePlane.Compute.LR.Fast.Cost.allRounds_shifted",
          "ThreePlane.Compute.LR.Fast.Cost.shifted_le_tight",
          "ThreePlane.Compute.LR.Fast.candidates_shifted",
          "ThreePlane.Compute.LR.Trace.charge_le_shifted",
          "ThreePlane.Compute.LR.Trace.combined",
          "ThreePlane.Compute.LR.Trace.candidates_le",
          "ThreePlane.Compute.LR.Pivot.split_bits",
          "ThreePlane.Compute.LR.Pivot.grouped_bits",
          "ThreePlane.Compute.LR.Pivot.weight",
          "ThreePlane.Compute.LR.Pivot.count_active",
          "ThreePlane.Compute.LR.Pivot.chamber",
          "ThreePlane.Compute.LR.Pivot.upper",
          "ThreePlane.Compute.LR.Pivot.sharp",
          "ThreePlane.Compute.LR.Pivot.expand",
          "ThreePlane.Compute.LR.Pivot.solve_eq",
          "ThreePlane.Compute.LR.Pivot.simultaneous",
          "ThreePlane.Compute.LR.Pivot.active_bound",
          "ThreePlane.Compute.LR.Pivot.positive",
          "ThreePlane.Compute.LR.Pivot.bounded",
          "ThreePlane.Compute.LR.Pivot.total_le",
          "ThreePlane.Compute.LR.Pivot.algorithm_eq",
          "ThreePlane.Compute.LR.Live.width_le_slack",
          "ThreePlane.Compute.LR.Orbit.fromTwoStats_eq",
          "ThreePlane.Compute.LR.bounded_algorithm",
          "ThreePlane.Compute.LR.Trace.rows",
          "ThreePlane.Compute.LR.Trace.columns",
          "ThreePlane.Compute.LR.Fast.Cost.allRounds_tight",
          "ThreePlane.Compute.LR.Fast.Cost.polynomial_le",
          "ThreePlane.Compute.LR.algorithm_rows",
          "ThreePlane.Compute.LR.algorithm_columns",
          "ThreePlane.Compute.LR.algorithm_parameters",
          "ThreePlane.Compute.LR.algorithm_invalid",
          "ThreePlane.Compute.LR.Plan.solve_eq",
          "ThreePlane.Compute.LR.Plan.charge_eq",
          "ThreePlane.Compute.LR.Plan.output_bits",
          "ThreePlane.Compute.LR.Plan.square",
          "ThreePlane.Compute.LR.Live.capped_eq",
          "ThreePlane.Compute.LR.Live.threshold_eq",
          "ThreePlane.Compute.LR.Live.measured_eq",
          "ThreePlane.Compute.LR.Signed.MITM.meet_eq",
          "ThreePlane.Compute.LR.Signed.MITM.meet_prefix_bits",
          "ThreePlane.Compute.LR.Margins.metric",
          "ThreePlane.Compute.LR.Product.Magnitude.partial_sum_bits",
          "ThreePlane.Compute.LR.Product.Magnitude.degree_bits",
          "ThreePlane.Compute.LR.Product.Create.cancellation",
          "ThreePlane.Compute.LR.Product.Create.creation",
          "ThreePlane.Compute.LR.Product.Create.degreeWithCost_spec",
          "ThreePlane.Compute.LR.Product.Create.signed_partial_bits",
          "ThreePlane.Compute.LR.Product.Range.prev_idxOf_lt",
          "ThreePlane.Compute.LR.Product.Range.zeta_eq",
          "ThreePlane.Compute.LR.Product.Range.values_le_width",
          "ThreePlane.Compute.LR.Product.Range.query_eq",
          "ThreePlane.Compute.LR.Product.Range.queryWithCost_total",
          "ThreePlane.Compute.LR.Product.Range.prepare_eq",
          "ThreePlane.Compute.LR.Product.Range.paired_eq",
          "ThreePlane.Compute.LR.Product.Range.charge_le",
          "ThreePlane.Compute.LR.Product.Hybrid.coefficient_correct",
          "ThreePlane.Compute.LR.Product.Hybrid.degreeWithCost_spec",
          "ThreePlane.Compute.LR.Product.Hybrid.transitionWithCost_spec",
          "ThreePlane.Compute.LR.Product.Hybrid.additions_min",
          "ThreePlane.Compute.LR.Product.Hybrid.ceiling_batched",
          "ThreePlane.Compute.LR.Product.Hybrid.degree_batched")
# Each root is checked at the kernel declaration and compiled IR levels.
ENTRIES = ["ThreePlane.Compute.LR." + name for name in (
    "table", "coeff", "count", "window", "read", "entry", "scan", "fastTable",
    "fastCount", "terms", "meteredTable", "rowWeights", "colWeights", "solveRows",
    "solveCols", "probe", "finish", "byPartitions",
    "Trace.candidates", "Trace.candidateFactor", "Trace.emitted", "Trace.emittedCore",
    "Trace.sideFactor", "Trace.shiftedBound", "Fast.Cost.shiftedEnvelope",
    "Orbit.fromTwoStats", "Pivot.algorithm", "Pivot.peak", "Pivot.active", "Pivot.smallGaps",
    "Pivot.slack", "Pivot.tail", "Pivot.solve", "Pivot.choose", "Pivot.evaluate", "Pivot.charge",
    "Orbit.report", "Orbit.hit", "Orbit.hasPoint", "Orbit.inhabited",
    "Orbit.raw", "Orbit.values", "Orbit.fromTwo", "Orbit.support", "Orbit.reaches",
    "Product.ofRows", "Product.dual", "Product.update", "Product.parts", "Product.plan",
    "Product.graded", "Product.schedule", "Product.record", "Product.multiply",
    "Product.unitState", "Product.seed", "Product.arrange", "Product.accumulate",
    "Product.run", "Product.coefficient", "Product.degree", "Product.ofShape",
    "Product.fromPartitions", "Saturate.degree", "Engine.mixed", "Engine.jump",
    "Engine.reduce", "Engine.run", "Engine.levels", "Engine.solve", "Engine.fromPartitions",
    "Positive.parts", "Positive.test", "Pure.meet", "Pure.lower", "Pure.upper",
    "Pure.steps", "Pure.jacobian", "Pure.fromPartitions", "Repeat.fromPartitions",
    "Product.transition", "Product.index", "Product.transitionAt", "Product.transitionWithCost",
    "Product.transitionAdditions", "Product.degreeAdditions", "Certificate.early",
    "DP.compute", "DP.compact", "DP.advance", "DP.pick", "DP.Task.select", "DP.capped",
    "DP.fromPartitions", "DP.armNodes", "DP.candidates", "Choices.arm",
    "Fast.step", "Fast.memo", "Fast.best", "Fast.select", "Fast.count", "Fast.reduce",
    "Fast.run", "Fast.solve", "Fast.fromPartitions", "Fast.Cost.polynomial",
    "Signed.diff", "Signed.kernel", "Signed.direct", "Signed.binomial", "Signed.work",
    "Signed.grouped", "Signed.metered", "Signed.charge", "Signed.adaptive",
    "Plan.route", "Plan.byRoute", "Plan.solve",
    "Plan.charge", "Live.solve", "Live.width",
    "Live.charge", "Live.limited", "Live.capped",
    "Live.trial", "Live.threshold", "Signed.MITM.events",
    "Signed.MITM.halves", "Signed.MITM.traffic", "Signed.MITM.evaluate",
    "Signed.MITM.sweep", "Signed.MITM.atCenter", "Signed.MITM.meet",
    "Signed.MITM.adaptive", "Margins.weights", "Margins.extract",
    "Margins.labels", "Product.Create.choices", "Product.Create.children",
    "Product.Create.create", "Product.Create.coefficient", "Product.Create.degree",
    "Product.Create.degreeCharge", "Product.Create.degreeWithCost", "Product.Range.prev",
    "Product.Range.zeta", "Product.Range.query", "Product.Range.queryWithCost",
    "Product.Range.prepare", "Product.Range.paired", "Product.Range.charge",
    "Product.Range.multiply", "Product.Hybrid.height", "Product.Hybrid.multiply",
    "Product.Hybrid.coefficient", "Product.Hybrid.degree", "Product.Hybrid.oriented",
    "Product.Hybrid.additions", "Product.Hybrid.degreeWithCost", "Product.Hybrid.transitionWithCost",
    "Product.Hybrid.transitionAdditions", "Product.Hybrid.degreeAdditions", "Product.Hybrid.ceiling",
    "Trace.main", "Trace.wrap", "Trace.fallback", "Trace.simplify", "Trace.bound",
    "Fast.Cost.envelope", "Fast.Cost.tight", "small", "terminal", "orient", "algorithm",
)] + ["ThreePlane.Exchange.Algorithm.Joint." + name for name in (
    "pair", "nested", "distinct", "meetRank", "lowerRank", "upperRank",
    "Fast.search", "Fast.meetRank", "Fast.lowerRank", "Fast.upperRank",
)]


def require(test, msg):
    if not test:
        raise ValueError(msg)


def local_workspace(arg):
    """Permit a separate local drive without ever writing to an evidence directory."""
    path = Path(os.path.abspath(arg))
    if os.name == "nt":
        import ctypes
        require(re.fullmatch("[A-Za-z]:", path.drive)
                and ctypes.windll.kernel32.GetDriveTypeW(str(path.anchor)) == 3,
                "Use a local fixed drive for --work-dir")
    require(path.resolve() == path, "Refusing redirected verification directory")
    for protected in (SEED, ARCHIVE, CHECKS, ROOT / "ThreeGlobal"):
        require(not path.is_relative_to(protected), f"Protected directory {protected}")
    return path


def free_bytes():
    # --plan must also work before the workspace or its parents exist.
    parent = next(p for p in (LIB, *LIB.parents) if p.exists())
    return shutil.disk_usage(parent).free


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(path: Path, text: str) -> None:
    """An interrupted report or receipt write cannot become a passing one."""
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", newline="\n",
                                     dir=path.parent, delete=False) as tmp:
        tmp.write(text)
    os.replace(tmp.name, path)


def serialize(value):
    return json.dumps(value, indent=2, sort_keys=True) + "\n"


def save(path, value):
    write(path, serialize(value))


def fingerprint(value):
    return hashlib.sha256(serialize(value).encode("utf-8")).hexdigest()


def load(path):
    return json.loads(path.read_bytes())


def dependencies(path):
    return set(project.IMPORT.findall(path.read_text(encoding="utf-8-sig")))


def module_path(name):
    require(re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*", name),
            f"Unexpected module name {name}")
    return name.replace(".", "/")


def closure(roots, deps):
    pending = list(roots)
    seen = set()
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(deps[name])
    return seen


@dataclass
class Plan:
    files: dict[str, Path]
    deps: dict[str, set[str]]
    order: list[str]
    checks: list[str]
    roots: list[str]
    hashes: dict[str, str]
    fresh: bool

    @property
    def old(self):
        return [name for name in self.order if not name.startswith(TWO)]

    @property
    def executable_roots(self):
        # Include standalone algorithms even when only a consumer imports them.
        lr = {n for n in self.order if n.startswith(TWO)}
        imported = {d for n in lr for d in self.deps[n]}
        return sorted(lr - imported)

    def is_module(self, name):
        return self.files[name].read_text(encoding="utf-8-sig").lstrip().startswith("module\n")


def plan(fresh=False, incomplete=False):
    """Discover checks imports recursively, including the old statement files."""
    checks, visiting = {}, set()
    required = {"ThreeGlobal"}
    test_roots = sorted("checks." + p.stem for p in CHECKS.glob("LR*.lean")
                        if p.stem != "LRReplay")
    required_tests = {"checks.LRConsumer", "checks.LRTable", "checks.LRExamples",
                      "checks.LRIndependent", "checks.LRMonodromy", "checks.LRExtremal",
                      "checks.LRMeet", "checks.LRMetric", "checks.LRLive",
                      "checks.LRCreation", "checks.LRRange", "checks.LRRoutes", "checks.LROrbit", "checks.LRPivot"}
    require(required_tests <= set(test_roots), "Missing LR consumers")

    def visit(name):
        if name in checks:
            return
        require(name not in visiting and name != REPLAY, "Invalid check import " + name)
        visiting.add(name)
        path = ROOT / (module_path(name) + ".lean")
        for dep in sorted(dependencies(path)):
            if dep.startswith("checks."):
                visit(dep)
            elif dep.split(".")[0] in PREFIXES:
                required.add(dep)
            else:
                require(dep.split(".")[0] in PACKAGES, "Unexpected dependency " + dep)
        checks[name] = path
        visiting.remove(name)

    for name in test_roots:
        visit(name)
    lr = {"ThreeGlobal." + p.stem for p in (ROOT / "ThreeGlobal").glob("ExchangeLR*.lean")}
    require(TWO in lr, "Missing two-row LR source")
    if not incomplete:
        require(TARGET in lr, f"Missing public module {TARGET}")
    graph_roots = sorted(lr | required)
    modules = project.sources(*graph_roots)
    order = project.order(modules, graph_roots)
    files = modules | checks
    deps = {n: dependencies(p).intersection(files) for n, p in files.items()}
    # Replay every LR file, reporting modules outside the public root as well.
    roots = [TARGET if TARGET in lr else TWO, *test_roots]
    if not incomplete:
        require(TWO in closure([TARGET], deps), f"{TARGET} does not import {TWO}")
    covered = closure(roots, deps)
    for name in reversed(order):
        if name not in covered:
            roots.append(name)
            covered.update(closure([name], deps))
    require(covered == set(files), "Uncovered proof inputs")
    tools = [CHECKS / n for n in ("verify_lr_signed.py", "verify_lr_independent.py",
             "verify_lr_profiles.py", "verify_lr_meet.py", "verify_lr_live.py",
             "verify_lr_pivot.py", "verify_lr_metric.py", "verify_lr_creation.py", "verify_lr_range.py", "test_lr_cli.py", "test_lr_all.py",
             "run_lr.lean", "partition_fixtures.py",
             "schubert_group.py", "schubert_profiles.py")]
    tools += [Path(__file__).resolve(), Path(project.__file__).resolve(),
             CHECKS / "LRReplay.lean", CHECKS / "PartitionExecutable.lean",
             CHECKS / "ClassificationBodies.lean", ROOT / "lean-toolchain",
             ROOT / "lake-manifest.json", ROOT / "lakefile.toml"]
    if not fresh:
        tools += [ARCHIVE / "sources.json", ARCHIVE / "passed.json"]
    hashes = {project.key(f): sha(f) for f in [*files.values(), *tools]}
    return Plan(files, deps, order, list(checks), roots, hashes, fresh)


def compiler_metadata(tool, inputs):
    return {"lean": tool, "manifest": inputs["lake-manifest.json"],
            "toolchain": inputs["lean-toolchain"], "config": inputs["lakefile.toml"]}


def environment():
    require(os.environ.get("LEAN_PATH"), "Use the pinned Lake environment")
    paths = []
    for part in os.environ["LEAN_PATH"].split(os.pathsep):
        if not part:
            continue
        path = Path(part).resolve()
        if path == LIB or (path.is_relative_to(ROOT) and
                           not path.is_relative_to(ROOT / ".lake" / "packages")):
            continue
        require(not any((path / n).exists() or (path / (n + ".olean")).exists()
                        for n in PREFIXES | {"checks"}),
                f"Project objects in external Lean path {path}")
        paths.append(str(path))
    require(paths, "Missing external Lean packages")
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join([str(LIB), *paths]))
    version = subprocess.check_output(["lean", "--version"], text=True, env=env).strip()
    check_compiler(version)
    return env, version


def check_compiler(version):
    pin = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    require("version " + pin + "," in version, f"Expected Lean {pin}, got {version}")


def run(env, *args):
    proc = subprocess.run(["lean", *FLAGS, *args], env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8")
    if proc.returncode:
        print(proc.stdout, flush=True)
        proc.check_returncode()
    require(not any(s in proc.stdout for s in ("sorryAx", "ofReduceBool", "ofReduceNat")),
            f"Unexpected proof dependency in {args[-1]}")
    return proc.stdout


def products(root, name, is_module):
    """Check the exact projected artifact set, including both IR files."""
    stem = module_path(name)
    paths = [stem + ext for ext in SUFFIXES]
    found = {p: sha(root / p) for p in paths if (root / p).is_file()}
    require(set(found) == set(paths if is_module else paths[:1]),
            f"Missing or stale artifact parts for {name} under {root}")
    return found


def baseline(info, tool):
    source = ARCHIVE / "sources.json"
    require(sha(source) == BASELINE, "Changed pinned partition source manifest")
    require(sha(ARCHIVE / "passed.json") == BASELINE_RECORD, "Changed pinned partition record")
    summary = load(ARCHIVE / "passed.json")
    require(summary["sources_sha256"] == BASELINE and summary["lean"] == tool,
            "Partition record and current compiler disagree. Use --fresh")
    for key in ("sources.json", "passed.json"):
        require(sha(SEED / key) == sha(ARCHIVE / key),
                f"Local partition-check has a different {key}. Use --fresh")
    manifest = load(source)
    for path in info.hashes.keys() & manifest.keys():
        require(info.hashes[path] == manifest[path], "Changed pinned source " + path)
    return manifest


def verified_seed(info, tool):
    """Verify the old graph in dependency order. Never seed LR or consumer files."""
    manifest = baseline(info, tool)
    meta = compiler_metadata(tool, info.hashes)
    trusted = {}
    for name in info.old:
        path = project.key(info.files[name])
        require(info.deps[name] <= trusted.keys(), f"Unverified seed dependency for {name}")
        require(manifest.get(path) == info.hashes[path], f"Unpinned source {path}. Use --fresh")
        old = load(SEED / "receipts" / (name + ".json"))
        require(old["source"] == info.hashes[path] and old["meta"] == meta,
                f"Changed partition receipt {name}. Use --fresh")
        expected = {p.replace("\\", "/"): v for p, v in old["out"].items()}
        actual = products(SEED, name, True)
        require(len(expected) == len(old["out"]) and actual == expected,
                f"Failed seed verification for {name}. Use --fresh")
        trusted[name] = actual
        if len(trusted) % 250 == 0:
            print(f"Checked {len(trusted)} seed receipts", flush=True)
    require(fingerprint(trusted) == SEED_OBJECTS, "Seed artifact set changed. Use --fresh")
    return trusted


def receipt_path(name):
    return LIB / "receipts" / (name + ".json")


def report_path(name):
    return LIB / (name.removeprefix("checks.") + ".txt")


def build_info(info, tool, name, receipt_hashes):
    key = project.key(info.files[name])
    return {"compiler": compiler_metadata(tool, info.hashes), "flags": list(FLAGS),
            "file": key, "sha256": info.hashes[key],
            "imports": {dep: receipt_hashes[dep] for dep in sorted(info.deps[name])}}


def validated(info, tool, name, hashes, trusted, check=False):
    """Both resumption and final validation require all upstream receipt digests."""
    receipt = load(receipt_path(name))
    require(receipt["input"] == build_info(info, tool, name, hashes),
            "Stale compiler inputs " + name)
    out = products(LIB, name, info.is_module(name))
    require(receipt["out"] == out, "Changed artifacts " + name)
    seeded = not info.fresh and not name.startswith((TWO, "checks."))
    require(receipt["origin"] == ("partition-check" if seeded else "compiled"),
            "Wrong build origin " + name)
    if seeded and not check:
        require(out == trusted[name], "Different seeded outputs " + name)
    if name.startswith("checks."):
        require(receipt["report"] == sha(report_path(name)), "Stale report " + name)
    return sha(receipt_path(name))


def build(info, env, tool, resume, trusted, jobs):
    """Schedule only modules whose project imports have been verified."""
    start = time.monotonic()
    order = info.order + info.checks
    parents = {n: [] for n in order}
    pending = {n: len(info.deps[n]) for n in order}
    for name in order:
        for dep in info.deps[name]:
            parents[dep].append(name)
    depth = {}
    for name in reversed(order):
        depth[name] = 1 + max((depth[p] for p in parents[name]), default=0)
    ready = [(-depth[n], n) for n in order if not pending[n]]
    heapq.heapify(ready)

    def compile_one(name, hashes):
        receipt = receipt_path(name)
        if resume and receipt.is_file():
            try:
                digest = validated(info, tool, name, hashes, trusted)
            except (ValueError, KeyError, FileNotFoundError, TypeError):
                pass
            else:
                return digest, "revalidated"
        key = project.key(info.files[name])
        data = build_info(info, tool, name, hashes)
        dest = LIB / (module_path(name) + ".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        receipt.unlink(missing_ok=True)
        # Never write through old links, including outputs left during an
        # interrupted run. The seed path is never on the compiler search path.
        for ext in SUFFIXES:
            (LIB / (module_path(name) + ext)).unlink(missing_ok=True)
        record = {"input": data}
        if name in trusted:
            for p in trusted[name]:
                shutil.copyfile(SEED / p, LIB / p)
            record["origin"] = "partition-check"
        else:
            output = run(env, "-o", str(dest), key)
            record["origin"] = "compiled"
            if name.startswith("checks."):
                report = report_path(name)
                write(report, output)
                record["report"] = sha(report)
            elif output.strip():
                print(output.strip(), flush=True)
        require(sha(info.files[name]) == info.hashes[key], "Source changed during build " + key)
        record["out"] = products(LIB, name, info.is_module(name))
        if name in trusted:
            require(record["out"] == trusted[name], "Seed changed during copy " + name)
        save(receipt, record)
        return sha(receipt), record["origin"]

    results, busy, counts = {}, {}, Counter()

    def room():
        # A broad module may reserve several GiB of private address space.
        # Serialize when the OS reports little spare commit or resident RAM.
        if not busy or os.name != "nt":
            return True
        import ctypes
        buf = (ctypes.c_ulonglong * 8)()
        buf[0] = ctypes.sizeof(buf)
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(buf)):
            return False
        return min(buf[2], buf[4]) >= 8 * (1 << 30)

    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        while ready or busy:
            if (LIB / "pause").exists():
                raise RuntimeError("Build paused. Remove the pause marker and use --resume.")
            while ready and len(busy) < jobs and room():
                _, n = heapq.heappop(ready)
                deps = {d: results[d] for d in info.deps[n]}
                busy[pool.submit(compile_one, n, deps)] = n
            done, _ = futures.wait(busy, return_when=futures.FIRST_COMPLETED)
            for task in done:
                name = busy.pop(task)
                results[name], mode = task.result()
                counts[mode] += 1
                if mode == "compiled" or len(results) % 250 == 0:
                    print(f"{time.monotonic()-start:.1f}s {len(results)}/{len(order)} "
                          f"{mode} {name}", flush=True)
                for p in parents[name]:
                    pending[p] -= 1
                    if not pending[p]:
                        heapq.heappush(ready, (-depth[p], p))
    require(set(results) == set(order), "Unbuilt or circular prerequisites")
    print("Build status", dict(counts), flush=True)
    return results


def verify_artifacts(info, tool):
    hashes = {}
    for name in info.order + info.checks:
        hashes[name] = validated(info, tool, name, hashes, {}, check=True)
    if not info.fresh:
        require(fingerprint({n: load(receipt_path(n))["out"] for n in info.old}) == SEED_OBJECTS,
                "Saved seed object set differs from the pinned set")
    return hashes


def replace_once(text, token, new):
    require(text.count(token) == 1, "Audit template changed at " + token)
    return text.replace(token, new)


def bodies_source(roots):
    """Keep the existing theorem and transitive-axiom policy verbatim."""
    text = (CHECKS / "ClassificationBodies.lean").read_text(encoding="utf-8")
    text = replace_once(text, "let roots := [`ThreeGlobal",
                        "let roots := [`checks,`ThreeGlobal")
    text = replace_once(text, "unless data.constNames",
                        'logInfo m!"Included {src}"\n    unless data.constNames')
    public = "".join(f"#print axioms {name}\n" for name in PUBLIC)
    text = replace_once(text, "open Lean in", public + "\nopen Lean in")
    return "".join(f"import {name}\n" for name in roots if name != "ThreeGlobal") + text


def executable_source(info, entries):
    text = (CHECKS / "PartitionExecutable.lean").read_text(encoding="utf-8")
    text = replace_once(text, "import ThreeGlobal.ExchangeResolventAction",
                        "\n".join("import " + n for n in info.executable_roots))
    # A second IR traversal is restricted to the public solver entry points.
    # Old comparison routines are allowed in the general audit above.
    extra = """
  let mut todoLR := #[``ThreePlane.Compute.LR.algorithm,
    ``ThreePlane.Compute.LR.Pivot.algorithm, ``ThreePlane.Compute.LR.Orbit.report]
  let mut reached : NameSet := {}
  let mut sources : NameSet := {}
  while let some n := todoLR.back? do
    todoLR := todoLR.pop
    if reached.contains n then continue
    let some src := owner? env n | throwError "No module for solver call {n}"
    unless project src do continue
    reached := reached.insert n
    sources := sources.insert src
    unless live.contains n do throwError "Unaudited solver call {n}"
    let bad := [`ThreePlane.Compute.classify, `ThreePlane.Compute.residual,
      `ThreePlane.Compute.byPartitions, `ThreePlane.Compute.LR.byPartitions,
      `ThreePlane.Compute.compute, `ThreePlane.Compute.QF, `ThreePlane.Compute.Eliminate,
      `ThreePlane.Compute.Jacobian, `ThreePlane.Compute.Code, `ThreePlane.Compute.Search,
      `ThreePlane.Exchange.Algorithm.degree, `ThreePlane.Exchange.Algorithm.classify,
      `ThreePlane.Exchange.Algorithm.Joint.pair, `ThreePlane.Exchange.Algorithm.Joint.nested]
    if bad.any (·.isPrefixOf n) then throwError "Unexpected old solver call {n}"
    if ["ExchangeJacobian", "ExchangeQF", "ExchangeEliminate", "ExchangeResolvent"].any
        (fun stem => src.toString.startsWith ("ThreeGlobal." ++ stem)) then
      throwError "Unexpected old solver module {src}"
    let some (.fdecl (body := body) ..) := IR.findEnvDecl env n |
      throwError "No solver code for {n}"
    for dep in calls body do todoLR := todoLR.push dep
  logInfo m!"Solver IR modules {sources.size}: {sources.toList}"
  logInfo m!"Solver IR checked {reached.size} named project calls"
"""
    text = replace_once(text, '  logInfo m!"Checked {entries.size}', extra +
                        '  logInfo m!"Checked {entries.size}')
    begin = "private def entries : Array Name := #["
    i = text.index(begin) + len(begin)
    j = text.index("\n]", i)
    require(entries and len(set(entries)) == len(entries), "Missing or duplicated entry points")
    for name in entries:
        module_path(name)
    return text[:i] + "\n  " + ",\n  ".join("``" + n for n in entries) + text[j:]


def replay_summary(info, text):
    rows = re.findall(r"^replayed (\S+) (\d+)$", text, re.M)
    require(sorted(n for n, _ in rows) == sorted(info.files), "Incorrect replay coverage")
    edges = re.findall(r"^requires (\S+) (\S+)$", text, re.M)
    expected = {(n, d) for n, deps in info.deps.items() for d in deps}
    require(set(edges) == expected, f"Unexpected object imports {sorted(set(edges) ^ expected)}")
    positions = {n: i for i, (n, _) in enumerate(rows)}
    require(all(positions[d] < positions[n] for n, d in edges), "Out-of-order replay")
    total = sum(int(count) for _, count in rows)
    header = re.findall(r"^Project modules (\d+), external imports ([1-9]\d*)$", text, re.M)
    require(len(header) == 1 and int(header[0][0]) == len(rows), "Incorrect graph size")
    lines = text.strip().splitlines()
    safe = re.fullmatch(r"Safe entries (\d+), generated or excluded entries (\d+)", lines[-2])
    require(safe and int(safe[1]) + int(safe[2]) == total and int(safe[1]) > 0,
            "Missing safe declaration count")
    require(lines[-1] == f"Passed {len(rows)} modules with {total} constant entries",
            "Missing replay total")
    return lines[-2:]


def bodies_summary(info, text):
    visited = re.findall(r"^Included (\S+)$", text, re.M)
    require(sorted(visited) == sorted(info.files), "Unexpected theorem check coverage")
    for name in PUBLIC:
        require(f"'{name}' depends on axioms" in text, "Missing public statement " + name)
    parts = text.strip().splitlines()[-3:]
    require(re.fullmatch(r"Project-indexed theorems [1-9]\d*, distinct stored theorem names [1-9]\d*",
                         parts[0]), "Missing theorem inventory")
    ax = re.fullmatch(r"Dependencies of every safe entry use axioms \[(.+)\]", parts[1])
    require(ax and set(ax[1].split(", ")) == {"Classical.choice", "propext", "Quot.sound"},
            "Unexpected theorem axioms")
    require(re.fullmatch(r"Rechecked [1-9]\d* stored theorem bodies under distinct names", parts[2]),
            "Missing fresh-name replay")
    return parts


def executable_summary(entries, text):
    found = re.search(r"^Executable roots (\d+): \[([^\]]+)\]", text, re.M)
    require(found and int(found[1]) == len(entries) and
            [s.strip() for s in found[2].split(",")] == entries, "Executable root mismatch")
    msg = text.strip().splitlines()[-1]
    require(msg == f"Checked {len(entries)} executable definitions and 8 negative controls",
            "Missing executable audit or negative controls")
    require("IR dependencies in project " in text and "Kernel dependencies in project " in text,
            "Missing IR or kernel traversal")
    require("Solver IR checked " in text and "Solver IR modules " in text,
            "Missing public solver traversal")
    return msg


def check_consumer():
    expected = {
        "checks.LRConsumer": ("LRCheck.all_inputs", "LRCheck.rows", "LRCheck.columns",
                              "LR.jump", "LR.tableaux", "LR.positive"),
        "checks.LRExtremal": ("LRExtremal.all_inputs", "LRExtremal.rows", "LRExtremal.columns"),
        "checks.LRMonodromy": ("LRFull.all_inputs", "LRFull.positive_iff", "LRFull.incidence",
                                "LRFull.incidence_unique", "LRFull.rows", "LRFull.columns",
                                "LR.algorithm_degree", "LR.Fast.fromPartitions_eq",
                                "LR.DP.fromPartitions_eq"),
        "checks.LRTable": ("Opposite.triple", "LR.Slice.factor", "Product.coefficient_correct",
                           "Product.degree_correct", "Product.generic_degree",
                           "Product.fromPartitions_iff", "Product.degree_eq_chain",
                           "Product.two_rows", "Product.two_columns"),
    }
    for name, msg in (("checks.LRIndependent", "Matched all independent LR controls"),
                      ("checks.LRExamples", "Matched LR action and wide-input controls"),
                      ("checks.LRMeet", "Matched LR split sweep controls"),
                      ("checks.LRMetric", "Matched LR reduction controls"),
                      ("checks.LRLive", "Matched LR live scan controls"),
                      ("checks.LRCreation", "Matched LR creation controls"),
                      ("checks.LRRange", "Matched LR cumulative controls"),
                      ("checks.LRPivot", "Matched LR pivot controls"),
                      ("checks.LROrbit", "Matched LR orbital controls"),
                      ("checks.LRRoutes", "Matched LR routing controls")):
        require(msg in report_path(name).read_text(encoding="utf-8"), "Missing " + msg)
    for module, names in expected.items():
        report = report_path(module).read_text(encoding="utf-8")
        for name in names:
            require(name + "' depends on axioms" in report, f"Missing {module} report for {name}")


def audit(info, env, entries):
    print("Replaying the import graph in a fresh kernel", flush=True)
    text = run(env, "--run", "checks/LRReplay.lean", *info.roots)
    write(LIB / "replay.txt", text)
    print(*replay_summary(info, text), sep="\n", flush=True)

    for stem, source, validate in (
        ("bodies", bodies_source(info.roots), lambda s: bodies_summary(info, s)),
        ("executable", executable_source(info, entries), lambda s: [executable_summary(entries, s)]),
    ):
        path = LIB / (stem + ".lean")
        write(path, source)
        print("Checking " + stem, flush=True)
        output = run(env, "-R", str(LIB), str(path))
        write(LIB / (stem + ".txt"), output)
        print(*validate(output), sep="\n", flush=True)


def evidence(info, tool, entries):
    """Parse the saved reports, not just their last lines or process status."""
    check_consumer()
    require((LIB / "bodies.lean").read_text(encoding="utf-8") == bodies_source(info.roots),
            "Different theorem checker")
    require((LIB / "executable.lean").read_text(encoding="utf-8") == executable_source(info, entries),
            "Different executable checker")
    reports = ["replay.txt", "bodies.txt", "executable.txt", "bodies.lean", "executable.lean"]
    reports += [report_path(n).name for n in info.checks]
    return {
        "lean": tool, "roots": info.roots, "fresh": info.fresh,
        "modules": len(info.order), "consumers": info.checks,
        "lr_modules": len(info.order) - len(info.old),
        "seeded": 0 if info.fresh else len(info.old),
        "inputs": len(info.hashes), "sources_sha256": sha(LIB / "sources.json"),
        "artifacts_sha256": sha(LIB / "artifacts.json"),
        "reports": {r: sha(LIB / r) for r in reports},
        "replay": replay_summary(info, (LIB / "replay.txt").read_text(encoding="utf-8")),
        "bodies": bodies_summary(info, (LIB / "bodies.txt").read_text(encoding="utf-8")),
        "entries": entries, "executable_roots": info.executable_roots,
        "public_theorems": list(PUBLIC),
        "executable": executable_summary(entries, (LIB / "executable.txt").read_text(encoding="utf-8")),
    }


def verify_record(expected):
    old = load(LIB / "passed.json")
    check_compiler(old["lean"])
    require(old["entries"][:len(ENTRIES)] == ENTRIES, "Missing required executable entry points")
    info = plan(old["fresh"])
    require(expected is None or expected == fingerprint(info.hashes), "Source pin mismatch")
    require(sha(LIB / "sources.json") == fingerprint(info.hashes), "Verification inputs changed")
    require(load(LIB / "artifacts.json") == verify_artifacts(info, old["lean"]),
            "Different compiler receipts")
    require(old == evidence(info, old["lean"], old["entries"]), "Changed verification record")
    print("Matched", len(info.hashes), "inputs and", len(info.files), "compiled modules")
    print(*old["replay"], *old["bodies"], old["executable"], sep="\n")


def workspace(resume):
    require(LIB.resolve() == LIB, "Refusing redirected verification directory")
    marker = LIB / "workspace"
    if LIB.exists():
        require(resume, f"{LIB} exists. Use --resume to verify and reuse matching outputs")
        require(marker.read_text(encoding="utf-8") == "lr-check-v1\n", "Unrecognized workspace")
        for sub in [*PREFIXES, "checks", "receipts"]:
            require((LIB / sub).resolve() == LIB / sub, f"Redirected workspace folder {sub}")
    else:
        LIB.mkdir(parents=True)
        write(marker, "lr-check-v1\n")
    (LIB / "passed.json").unlink(missing_ok=True)


def main():
    global LIB
    os.chdir(ROOT)
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--plan", action="store_true",
                      help="read-only source inventory, even before the public root is added")
    mode.add_argument("--check-seed", action="store_true",
                      help="check the old artifact receipts without copying or compiling anything")
    mode.add_argument("--compile-only", action="store_true",
                      help="build available modules and checks without replay or a pass marker")
    mode.add_argument("--check-record", action="store_true",
                      help="check input and output bytes against a finished run without invoking Lean")
    ap.add_argument("--jobs", type=int, choices=(1, 2), default=1,
                    help="concurrent single-threaded compilers (replay stays sequential)")
    ap.add_argument("--fresh", action="store_true", help="avoid all partition-check artifacts")
    ap.add_argument("--resume", action="store_true", help="resume a digest-checked working directory")
    ap.add_argument("--entry", action="append", default=[], help="additional qualified executable root")
    ap.add_argument("--work-dir", type=Path, default=LIB,
                    help="dedicated output directory on a local drive (default .lake/lr-check)")
    ap.add_argument("--expect-sources", metavar="SHA256",
                    help="require the exact source fingerprint printed by --plan")
    args = ap.parse_args()
    LIB = local_workspace(args.work_dir)
    if args.check_record:
        require(not args.fresh and not args.resume and not args.entry,
                "Build options do not apply to --check-record")
        verify_record(args.expect_sources)
        return
    if args.check_seed and args.fresh:
        ap.error("A fresh run does not use the partition seed")
    incomplete = args.plan or args.check_seed or args.compile_only
    info = plan(args.fresh, incomplete)
    entries = ENTRIES + args.entry
    source_pin = fingerprint(info.hashes)
    print(f"{len(info.old)} older modules, {len(info.order)-len(info.old)} LR modules, "
          f"{len(info.checks)} consumers, {len(info.hashes)} source fingerprints", flush=True)
    print("Replay roots:", *info.roots, flush=True)
    print("Consumers:", *info.checks, flush=True)
    print(f"Executable roots ({len(entries)} definitions):", *info.executable_roots, flush=True)
    print("Source SHA256:", source_pin, flush=True)
    print("Output:", LIB, "Free bytes:", free_bytes(), flush=True)
    require(args.expect_sources is None or args.expect_sources == source_pin, "Source pin mismatch")
    if args.plan:
        if TARGET not in info.files:
            print("Public root not yet present:", TARGET)
        return
    env, tool = environment()
    print(tool, flush=True)
    trusted = {} if args.fresh else verified_seed(info, tool)
    if trusted:
        print(f"Validated {len(trusted)} source-bound partition receipts", flush=True)
    if args.check_seed:
        return
    missing = sum((SEED / p).stat().st_size for parts in trusted.values()
                  for p in parts if not (LIB / p).exists())
    require(missing <= free_bytes(), f"Seed needs {missing} bytes. Choose another --work-dir")
    workspace(args.resume)
    env.update(TEMP=str(LIB), TMP=str(LIB), TMPDIR=str(LIB))
    hashes = build(info, env, tool, args.resume, trusted, args.jobs)
    if args.compile_only:
        for key, digest in info.hashes.items():
            require(sha(ROOT / key) == digest, "Changed during compilation " + key)
        print("Compilation only. No replay or passing evidence generated.")
        return
    require(plan(args.fresh) == info, "Sources changed during compilation")
    check_consumer()
    audit(info, env, entries)
    require(verify_artifacts(info, tool) == hashes, "Build artifacts changed during replay")
    require(plan(args.fresh) == info, "Verification inputs changed during replay")
    save(LIB / "artifacts.json", hashes)
    save(LIB / "sources.json", info.hashes)
    require(sha(LIB / "sources.json") == source_pin, "Source manifest changed")
    record = evidence(info, tool, entries)
    save(LIB / "passed.json", record)
    print("Verified", len(info.hashes), "input files. Reports in", LIB, flush=True)


if __name__ == "__main__":
    main()
