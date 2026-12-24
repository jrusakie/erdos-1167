# Reproducing the certificate

From a newly extracted distribution, in the directory containing `SHA256SUMS`, run

```sh
bash verify.sh
```

This is full acceptance. The explicit form is `bash verify.sh --accept`. Require exit status 0, the final line beginning with `ACCEPTED` and a new `acceptance.json` in the directory printed after `Reports in`. The acceptance record identifies all 128 roots including the five mathematical conclusions. Old reports shipped in [logs](logs/) are never read as results of the new run.

## Prerequisites and cost

Use a short, writable, local path on a POSIX system. The recorded host is macOS on Apple silicon, with 24 GiB of physical memory. See the GitHub Actions run for the separate Linux reproduction attempt. The scripts use Bash, the ordinary Unix command-line tools, Git, Python 3 (standard library including `resource`, tested on 3.12.16), an Elan-managed Lean installation with Lake, a native compiler and linker, and Rust with Cargo. There is no need to run an AI service, notebook, remote job or editor. No account or API token is needed to read the public inputs. The component repositories and caches must be accessible.

| Input | Tested selection |
| --- | --- |
| Proof library | [Lean 4.34.1](lean/lean-toolchain), commit `5045d0056413266e57c625dcd7c365b10e377c52`, Lake `5.0.0-src+5045d00` |
| Mathlib for the proof | [Manifest](lean/lake-manifest.json), `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Statement bridge | [Lean 4.36.0](bridge/lean-toolchain), [manifest](bridge/lake-manifest.json), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Formal Conjectures `e67fd72ee1f47cc0f1056536be90f642ba124d55` |
| Additional checker sources | [Pinned repositories](checks/sources.py), including their manifests. The exporter is built using the project's Lean toolchain |
| Other tools in the recorded run | Git 2.56.0, rustc 1.100.1, Cargo 1.100.1. nanoda is built with `cargo build --release --locked` |

Elan must select the toolchain named by each project's file. With the tools already installed, inspect `elan toolchain list` and the versions in [run.json](logs/run.json). Missing toolchains can be obtained with `elan toolchain install leanprover/lean4:v4.34.1` and `elan toolchain install leanprover/lean4:v4.36.0`. No setup command is needed to populate the separately sourced set theory library. The verifier obtains it before running Lake.

Provide room for two independent Mathlib installations, both toolchains, Git and Cargo caches, the project build, the checker builds and temporary exports. The two ready-to-use dependency directories alone occupied roughly 15 GiB together on the recorded machine. The isolated check with those directories available still used over 4 GiB of working space. For a first installation plan for considerably more, for example 40–50 GiB free. This is a planning estimate, not a measured minimum. The worker uses one Lean thread, two Cargo jobs and two nanoda workers. The nanoda configuration reserves a large per-worker stack. The recorded wall times are given below. A cold download may dominate them.

## Which files are checked

1. [The root list](checker/roots.txt) is pinned by [protocol.py](checks/protocol.py). [CODE.sha256](CODE.sha256) must describe exactly the 439 selected executable inputs. [SHA256SUMS](SHA256SUMS) must describe the full distribution except itself. The release inventory excludes `.git`, `.verify`, `lean/.lake`, `bridge/.lake` and local `.DS_Store` files. It rejects missing and unlisted files and checks digests. Both inventories are also checked at the end. Use an unmodified extraction. In particular keep personal notes, new logs, and Python bytecode out of the release tree.
2. [verify.py](checks/verify.py) creates a fresh `.verify/job-…`, stages just the program inventory and its digest list, and checks for prior project, bridge or external build output. [external.py](checks/external.py) reads pinned Git objects and materializes the selected sources, comparing both original and adapted bytes against [external.tsv](checks/external.tsv). [sources.py](checks/sources.py) checks the selected commits, origins and Git status. No build object from the previous local project is taken as input.
3. Lake builds the project. Separate consumer files check signatures, assumptions, semantic counterexamples and inductive shapes. [Fresh](lean/Fresh.lean) checks the raw closure from an empty environment. The graph reader checks inclusion and exclusion of critical paths and records source and object digests.
4. The worker builds Lean4Lean twice with the exact patches, runs its conversion and term controls, builds the exporter and nanoda, verifies the unaltered and altered exports, and reconciles the inventories. The [test plan](checks/PLAN.tsv) is compared with the cases actually constructed. Typed comparisons, kernel failures and report failures have distinct expected diagnostics. See [the results](MUTACIONES.tsv).
5. [replay.py](checks/replay.py) invokes the installed `leanchecker -v` in groups and compares its actual module names with the expected lists. The statement bridge then compares against the pinned checkout and compiles the separate Lean 4.36.0 project, including a deliberate failing consumer. The fixed version of `leanchecker` should be invoked with module names. An unknown option may initiate a replay.
6. Each stage has its own output and JSON record. [worker.py](checks/worker.py) checks the stage list, session and outputs. The outer verifier validates the report file digests and both input inventories again before writing the acceptance record. An interrupted or partial run cannot issue that record. Audit details and residual trust assumptions are in [CONFIANZA](CONFIANZA.md).

## Network and cached operation

Without caches the verifier fetches the pinned public Git sources from GitHub and calls `lake exe cache get` for a missing compiled Mathlib. Cargo may need its public registry and crates. Elan may need its toolchain downloads. These are reads of public dependencies. The release does not contain the large third-party trees, toolchains, the Jensen source tree, prebuilt exports or caches. An upstream host can become unavailable. No unpinned substitute should be used.

For an offline check, arrange **outside the distribution** the following already available resources.

- Both exact toolchains and the locked Cargo registry and crates.
- Two prepared Lake package directories. Use the actual `packages` directories with their pinned clean Git checkouts and compiled dependency caches, not a local project build directory. The proof and bridge use different Mathlib revisions. Both must include `mathlib/.lake/build/lib/lean/Mathlib.olean` and the dependencies needed by that project's imports. These directories may be written by Lake. Use dedicated local copies.
- A directory of local Git repositories named `YesMetaZFC`, `InfinitaryCombinatorics`, `lean4lean`, `lean4export` and `nanoda_lib` containing the required commits and blobs. For the checker build supply `batteries` or let its pinned checkout be taken from the proof package directory. If a package must be created with `SOURCE_CACHE` set, its repository must also be present under the exact manifest name. Avoid partial clones with missing blobs. Setting this variable makes missing source objects an error rather than a reason to fetch another revision.

Example with the dependency paths supplied by the operator, from the distribution root:

```sh
export SOURCE_CACHE=/path/to/public-git-objects
export E1167_PACKAGES=/path/to/lean-4.34.1-packages
export E1167_BRIDGE_PACKAGES=/path/to/lean-4.36.0-packages
export CARGO_NET_OFFLINE=true
bash verify.sh --accept
```

If the two package variables are omitted, ready-to-use `lean/.lake/packages` and `bridge/.lake/packages` are recognized when present. The paths used for a run are reported by category, not by personal directory. These settings specify the sources to use. They do not put the operating system into a network sandbox. The original clean checks used pinned package caches, local Git inputs and Cargo offline. They rebuilt the project modules, the external source selection and all three checker binaries.


## Interpreting and diagnosing a run

The diagnostic mode `bash verify.sh --quick` is **partial**. It works in place and may leave an external source tree. Use it on a separate working copy. It omits the two additional implementations, the full mutation suite, leanchecker replay and the cross-version bridge. The legacy spelling `--checkers` selects full acceptance. The worker's internal pilot is a development aid. It is not an acceptance mode.

An explicit `LOG_DIR`, if supplied, must designate a **new** directory outside the release. Otherwise keep the location printed by the verifier. On failure retain the top-level output, the last stage in `run.json` and its log. Inspect the first Lean / checker error and the recorded child status before interpreting a missing summary marker. A crash, storage limit, missing Git object, incompatibility, timeout, malformed test input or missing tool does not demonstrate a mathematical counterexample. Do not waive a stage or reuse reports to finish a run. Keep the failed job separate. A new full invocation creates a distinct build.

An operator wishing to inspect the Lean statements can use the completed job's `sources/lean` directory with `lake env lean Check.lean`. For a small downstream file, import `Enlace.Conclusion`. Import `Enlace.ControlFinal` for spelled-out consumers. This inspection does not replace acceptance. Inspect the saved proof-dependency data from the distribution directory with

```sh
python3 -B evidence/alcance.py --graph logs/graph
python3 -B evidence/alcance.py --graph logs/graph \
  --root Erdos1167.Certificate.independence_of_zfc --to Classical.choice
```

The first command recomputes reachability separately for each final root and compares the recorded masks. The second reports a path using actual edge labels. To query a new run, point `--graph` at its new `graph` directory. The overview in [DEPENDENCIAS.md](DEPENDENCIAS.md) and the [trust account](CONFIANZA.md) explain what survives export and the special treatment of built-ins.


## First complete run and released reports

On 24 December 2026 UTC, from 11:49:14 to 12:47:20, the 29-stage run took 3,486 seconds including the wrapper. It used the two pinned dependency caches and local Git objects. Program SHA-256 (`CODE.sha256`) was `ba57e39ca7dfdec532443a9dd84faa6d95bd127d7ba9333275d59829fcc97515`. This run checked the minimal release of the proof and its program inputs, before editorial files, tests of other libraries and the resulting logs were bundled. The [minimal manifest](evidence/core/INPUT.sha256) includes the [earlier attribution notice](evidence/core/NOTICE). The final notice adds credits. The final package has a different `SHA256SUMS`. Identical proof inputs are checked by `CODE.sha256`.

| Stage | Seconds | Evidence |
| --- | ---: | --- |
| Lake, proof project | 1,974.9 | [Build](logs/build.log) |
| Fresh environment | 31.5 | [Raw replay](logs/fresh.log) |
| Lean4Lean, both runs and controls | 335.7 | [Reference](logs/lean4lean-original.log), [strict](logs/lean4lean-strict.log) |
| Export, nanoda and controls | 53.9 | [nanoda](logs/nanoda.log) |
| Mutation matrix evaluation | 8.1 | [Cases](MUTACIONES.tsv), including references to checks made earlier |
| leanchecker | 960.8 | [Module replay](logs/leanchecker.log) |
| Cross-version bridge | 47.5 | [Bridge](logs/bridge.log) |

The wrapper, versions, per-stage timestamps, exit status, cumulative child resource measurements and output digests are recorded in [the transcript](evidence/core/runner.log), [run.json](logs/run.json), and the per-stage JSON files. The largest recorded child maximum RSS was 6,372,032,512 bytes. This is a cumulative high-water observation for a child on this system. It cannot be used as the concurrent footprint of the process tree. Timings depend on the machine, contention and cache state.

The original [acceptance record](logs/acceptance.json) authenticates no author. It refers by digest to [reports.json](logs/reports.json) as generated. For privacy, the distributed copy replaces the interpreter location in `command[0]` with `$PYTHON3` in 17 stage metadata JSON files. [The table](evidence/core/normalization.tsv) gives both hashes. Those original path strings are withheld. All 29 stage output logs, both graph tables, the mutation results and the other recorded files retain the digests produced by the worker. The wrapper transcript replaces the local working path. The full distribution inventory covers the bytes as shipped. The following command checks this archived evidence against both inventories, allowing only the declared hash substitutions in the report listing.

```sh
python3 -B evidence/reports.py
```

An independent extraction of the release archive has to run `bash verify.sh` again. A receipt produced **after** compression belongs beside the archive. Its report digest and session, timestamps, build details and host metadata may differ. Compare the program digest, root inventory, semantic checks, graph and stage outcomes. Even two successful extractions on one host do not demonstrate portability to another machine.

