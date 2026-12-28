"""Check the additional rank theorem and the Lean JSON command.

Run under the same Lake environment as verify_partitions.py, after it.
The supplemental consumers do not enter the project module graph.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from verify_partitions import ROOT, LIB, sha


def require(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    os.chdir(ROOT)
    require("LEAN_PATH" in os.environ, "Use lake env python -B checks/verify_partition_examples.py")
    proofs = ["OptimalRectangle", "ForgetEmpty", "RectangleGrow", "RectangleSearch",
              "RectangleInverse"]
    names = proofs + ["RunPartitions"]
    checks = Path("checks")
    source = [checks / (s + ".lean") for s in names]
    source += [checks / "ClassificationBodies.lean", checks / "PartitionExecutable.lean",
               checks / "run_partitions.py",
               checks / "verify_partition_examples.py", checks / "degree_limits.py"]
    snapshot = {p.as_posix(): sha(p) for p in source}
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as dest:
        tmp = Path(dest)
        (tmp / "checks").mkdir()
        paths = os.pathsep.join([dest, str(LIB), os.environ["LEAN_PATH"]])
        env = dict(os.environ, LEAN_PATH=paths, LEAN_NUM_THREADS="1")

        def run(*args):
            proc = subprocess.run(["lean", "-j1", "-DwarningAsError=true", *args],
                                  env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  encoding="utf-8")
            if proc.returncode:
                print(proc.stdout)
                proc.check_returncode()
            require("sorryAx" not in proc.stdout and "ofReduceBool" not in proc.stdout,
                    "Unexpected proof dependency")
            return proc.stdout

        for name in names:
            dst = tmp / "checks" / (name + ".olean")
            out = run("-o", str(dst), f"checks/{name}.lean")
            if name == "OptimalRectangle":
                for thm in ["rank_spectrum", "balanced_spectrum", "length_spectrum",
                            "labels", "realizes", "oriented", "mixed_example",
                            "balanced_ambient", "ambient_lengths"]:
                    require(f"OptimalRectangle.{thm}" in out, f"Missing theorem {thm}")
            if name == "RectangleInverse":
                for thm in ["exact_search", "grid_spec", "leastAmbient_spec", "fits_iff",
                            "ambient_tail", "exterior", "leastLabels_spec", "labels_tail",
                            "ambient_none", "labels_none"]:
                    require(f"RectangleSearch.{thm}" in out, f"Missing theorem {thm}")
        # The project bodies are covered by the main run. Replay every
        # stored theorem in the additional proof consumers under a fresh name.
        template = (checks / "ClassificationBodies.lean").read_text(encoding="utf-8")
        roots = ", ".join("\x60checks." + name for name in proofs)
        template, n = re.subn(r"  let roots := .*",
                              f"  let roots := [{roots}]", template)
        require(n == 1, "Unexpected template")
        runner = tmp / "Recheck.lean"
        imports = "".join("import checks." + name + "\n" for name in proofs)
        runner.write_text(imports + template, encoding="utf-8")
        audit = run(str(runner))
        require("stored theorem bodies under distinct names" in audit, "Missing body check")

        # Run the same executable audit on the extra inverse operations.
        exe = (checks / "PartitionExecutable.lean").read_text(encoding="utf-8")
        start = exe.index("private def entries : Array Name := #[")
        end = exe.index("\n]", start)
        extra = ["OptimalRectangle.fill"] + ["RectangleSearch." + s for s in (
            "parts", "accepts", "visit", "search", "fits", "grid", "dimensions",
            "leastAmbient", "flagBudgets", "leastLabels")]
        entries = "private def entries : Array Name := #[\n  " + ", ".join(
            "\x60\x60" + s for s in extra)
        exe = exe[:start] + entries + exe[end:]
        exe = exe.replace("[\x60ThreeGlobal,", "[\x60checks, \x60ThreeGlobal,")
        runner.write_text(imports + exe, encoding="utf-8")
        check = run(str(runner)).strip().splitlines()[-1]
        require(check == f"Checked {len(extra)} executable definitions and 8 negative controls",
                "Missing supplemental executable checks")

        # Exercise exactly the command's parser and formatter in one process.
        tests = [
            (["2", "2", "[[3]]"], {"outcome": "invalid",
              "failure": {"test": "width", "label": 0, "row": 0, "actual": 3, "maximum": 2}}),
            (["2", "2", "[[2],[1,1]]"], {"outcome": "zero", "degree": 0}),
            (["0", "1", "[[],[]]"], {"outcome": "positive", "degree": 1,
              "ordered_counts": [], "inner_first": [], "group_order": 1}),
            (["4", "4", "[[2,2],[2,2],[2,2],[2,2]]"], {"outcome": "positive", "degree": 6,
              "ordered_counts": [4, 1], "inner_first": [[4, 2]], "group_order": 24}),
            (["4", "6", "[[2,2,2],[1],[4],[2,2,2],[1],[4],[1],[1]]"],
             {"outcome": "positive", "degree": 6, "ordered_counts": [1, 4],
              "inner_first": [[2, 1], [3, 1]], "group_order": 48}),
            (["--equation", "0", "0", "[]"], {"outcome": "polynomial", "terms": [
              {"denominator": [{"integer": 1, "variables": []}],
               "numerator": [{"integer": 1, "variables": []}], "power": 1}]}),
        ]
        test = tmp / "Cli.lean"
        body = "import checks.RunPartitions\n"
        for args, expected in tests:
            body += f"#eval IO.println ((RunPartitions.parse {json.dumps(args)}).toOption.get!.compress)\n"
        test.write_text(body, encoding="utf-8")
        results = [json.loads(x) for x in run(str(test)).splitlines() if x.strip()]
        require(results == [v for _, v in tests], "Unexpected output")
    require(snapshot == {p.as_posix(): sha(p) for p in source}, "Changed inputs")
    evidence = dict(sources=snapshot, bodies=audit.strip().splitlines()[-3:], outputs=results, executable=check)
    (LIB / "examples.json").write_text(json.dumps(evidence, indent=2) + "\n",
                                      encoding="utf-8", newline="\n")
    print(audit.strip())
    print(f"Matched {len(results)} command outputs.")


if __name__ == "__main__":
    main()
