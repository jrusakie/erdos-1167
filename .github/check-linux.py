"""Verify the Linux receipt against the release inputs and its archived proof graph."""
import hashlib
import json
import sys
from pathlib import Path

base = Path(__file__).resolve().parents[1] / "1167"
logs = Path(sys.argv[1])


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def read(name):
    return json.loads((logs / name).read_bytes())


a = read("acceptance.json")
run = read("run.json")
check(a["status"] == "ACCEPTED" and run["result"] == "CLEAN CHECKS COMPLETE"
      and run["mode"] == "clean", "Incomplete run")
check(a["toolchain"] == run["environment"] and a["toolchain"]["system"] == "Linux",
      "Expected a Linux verification")
check(a["session"] == run["session"] and a["started"] == run["start"]
      and a["finished"] == run["updated"], "Inconsistent run identifiers")
for field, file in [
    ("programs_sha256", base / "CODE.sha256"),
    ("manifest_sha256", base / "SHA256SUMS"),
    ("coverage_sha256", logs / "coverage.json"),
    ("reports_sha256", logs / "reports.json"),
]:
    check(a[field] == digest(file), "Wrong digest for " + file.name)
records = read("reports.json")
# The two Mac receipts had preinstalled Mathlib. A fresh hosted runner must
# fetch the cache and provide both the command record and its log.
check(a["cache"] == {"lean": "fresh Lake packages", "bridge": "fresh Lake packages"},
      "Expected fresh Lake dependencies")
expected_records = set(json.loads((base / "logs/reports.json").read_bytes()))
expected_records.update({"mathlib-cache.json", "mathlib-cache.log"})
check(set(records) == expected_records, "Unexpected evidence inventory")
check(set(records) | {"acceptance.json", "reports.json"} == {
    p.relative_to(logs).as_posix() for p in logs.rglob("*") if p.is_file()
}, "Unexpected or missing reports")
for entry, expected in records.items():
    p = logs / entry
    check(p.resolve().is_relative_to(logs.resolve()) and not p.is_symlink()
          and digest(p) == expected, "Bad report " + entry)
expected_stages = json.loads((base / "logs/run.json").read_bytes())["stages"]
expected_stages.insert(expected_stages.index("build"), "mathlib-cache")
check(len(expected_stages) == 30 and run["stages"] == expected_stages, "Wrong stage list")
check(read("mathlib-cache.json")["command"] == ["lake", "exe", "cache", "get"],
      "Unexpected Mathlib download command")
for stage in expected_stages:
    meta = read(stage + ".json")
    output = logs / (stage + ".log")
    check(meta["session"] == a["session"] and meta["name"] == stage and meta["exit"] == 0
          and meta["sha256"] == digest(output) and meta["length"] == output.stat().st_size > 0,
          "Failed or mismatched stage " + stage)
roots = (base / "checker/roots.txt").read_text().splitlines()
check(a["roots"] == roots == read("coverage.json")["root_names"] and len(set(roots)) == 245,
      "Wrong theorem inventory")
for file in ("graph/roots.tsv", "mutations/counts.json"):
    check((logs / file).read_bytes() == (base / "logs" / file).read_bytes(),
          "Differs from local runs: " + file)
graph = read("graph/summary.json")
reference = json.loads((base / "logs/graph/summary.json").read_bytes())
for field in ("axioms", "bits", "nodes", "distinct_edges"):
    check(graph[field] == reference[field], "Graph differs in " + field)
print("Linux receipt checked:", a["session"], a["finished"])
print(len(expected_stages), "stages,", len(roots), "roots,", graph["nodes"], "declarations")
print("Axioms:", ", ".join(graph["axioms"]))
