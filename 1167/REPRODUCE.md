# Reproducing the certificate

From a newly extracted private distribution, in the directory containing `SHA256SUMS`, run

```sh
bash verify.sh
```

This is full acceptance. The explicit form is `bash verify.sh --accept`. Require exit status 0, the final line beginning with `ACCEPTED` and a new `acceptance.json` in the directory printed after `Reports in`. The acceptance record identifies all 245 roots including the five mathematical conclusions. Old reports shipped in [logs](logs/) are never read as results of the new run.

## Prerequisites and cost

Use a short, writable, local path on a POSIX system. The recorded host is macOS on Apple silicon, with 24 GiB of physical memory. Other operating systems and architectures were not tested. The scripts use Bash, the ordinary Unix command-line tools, Git, Python 3 (standard library including `resource`, tested on 3.12.16), an Elan-managed Lean installation with Lake, a native compiler and linker, and Rust with Cargo. There is no need to run an AI service, notebook, remote job or editor. No account or API token is needed to read the public inputs. The component repositories and caches must be accessible.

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

1. [The root list](checker/roots.txt) is pinned by [protocol.py](checks/protocol.py). [CODE.sha256](CODE.sha256) must describe exactly the 501 selected executable inputs. [SHA256SUMS](SHA256SUMS) must describe the full distribution except itself. The release inventory excludes `.git`, `.verify`, `lean/.lake`, `bridge/.lake` and local `.DS_Store` files. It rejects missing and unlisted files and checks digests. Both inventories are also checked at the end. Use an unmodified extraction. In particular, keep personal notes, new logs, and Python bytecode out of the release tree.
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

The following example uses paths supplied by the operator. Run it from the distribution root.

```sh
export SOURCE_CACHE=/path/to/public-git-objects
export E1167_PACKAGES=/path/to/lean-4.34.1-packages
export E1167_BRIDGE_PACKAGES=/path/to/lean-4.36.0-packages
export CARGO_NET_OFFLINE=true
bash verify.sh --accept
```

If the two package variables are omitted, ready-to-use `lean/.lake/packages` and `bridge/.lake/packages` are recognized when present. The paths used for a run are reported by category, not by personal directory. These settings specify the sources to use. They do not put the operating system into a network sandbox. The archived clean checks used pinned package caches, local Git inputs and Cargo offline. They rebuilt the project modules, the external source selection and all three checker binaries.


## Interpreting and diagnosing a run

The diagnostic mode `bash verify.sh --quick` is **partial**. It works in place and may leave an external source tree. Use it on a separate working copy. It omits the two additional implementations, the full mutation suite, leanchecker replay and the cross-version bridge. The legacy spelling `--checkers` selects full acceptance. The worker's internal pilot is a development aid. It is not an acceptance mode.

An explicit `LOG_DIR`, if supplied, must designate a **new** directory outside the release. Otherwise keep the location printed by the verifier. On failure retain the top-level output, the last stage in `run.json` and its log. Inspect the first Lean / checker error and the recorded child status before interpreting a missing summary marker. A crash, storage limit, missing Git object, incompatibility, timeout, malformed test input or missing tool does not demonstrate a mathematical counterexample. Do not waive a stage or reuse reports to finish a run. Keep the failed job separate. A new full invocation creates a distinct build.

An operator wishing to inspect the Lean statements can use the completed job's `sources/lean` directory with `lake env lean Check.lean`. For a small downstream file, import `Enlace.Conclusion` or `Fragmento.Final`. Import `Enlace.ControlFinal` and `Fragmento.Control` for spelled-out consumers. The [examples](examples/README.md) are separate downstream checks. This inspection does not replace acceptance. Inspect the saved proof-dependency data from the distribution directory with

```sh
python3 -B evidence/alcance.py --graph logs/graph
python3 -B evidence/alcance.py --graph logs/graph \
  --root Erdos1167.Certificate.independence_of_zfc --to Classical.choice
```

The first command recomputes reachability separately for each final root and compares the recorded masks. The second reports a path of names along recorded edges. To query a new run, point `--graph` at its new `graph` directory. The overview in [DEPENDENCIAS.md](DEPENDENCIAS.md) and the [trust account](CONFIANZA.md) explain what survives export and the special treatment of built-ins.

## Recorded clean check

The acceptance identifier is `f68bf003b965fa3570dff9e25b719592`. It refers to the same program input as this release. The [core input inventory](evidence/core/INPUT.sha256) contained 504 entries. Its SHA-256 was `94aca0a543f740b005c83eb0715d744ee2d3c8360e2d9831aaec284c80a50b8b`. The digest of [CODE.sha256](CODE.sha256) is `4461620d79bfc90090b451cfedb45fe6fd33d13ee790eb2ab6d5784e09d92e19`. The release includes the resulting evidence and documentation, hence a different outer inventory. The receipt for a run made after extraction belongs alongside the private archive.

The recorded worker ran on macOS 27.2.1 (arm64) from 2026-12-24 16:27:36 to 2026-12-24 17:39:21 UTC. The worker measured 4304.367 seconds. The external wrapper reported 4305.47 seconds of real time. The largest observed value of `ru_maxrss` across children was 6225592320 bytes on this system. This is a maximum for a child up to the time of measurement. It does not measure total concurrent memory use.

| Recorded stage | Seconds | Child status |
| --- | ---: | ---: |
| [root-lock](logs/root-lock.json) | 0.018 | 0 |
| [statement](logs/statement.json) | 0.024 | 0 |
| [scan-controls](logs/scan-controls.json) | 0.019 | 0 |
| [scan](logs/scan.json) | 0.916 | 0 |
| [axiom-controls](logs/axiom-controls.json) | 0.016 | 0 |
| [external](logs/external.json) | 0.244 | 0 |
| [packages](logs/packages.json) | 0.583 | 0 |
| [build](logs/build.json) | 2154.451 | 0 |
| [external-after](logs/external-after.json) | 0.127 | 0 |
| [packages-after](logs/packages-after.json) | 0.542 | 0 |
| [signatures](logs/signatures.json) | 5.706 | 0 |
| [sharp](logs/sharp.json) | 4.058 | 0 |
| [attacks](logs/attacks.json) | 4.060 | 0 |
| [check](logs/check.json) | 4.163 | 0 |
| [controls](logs/controls.json) | 4.076 | 0 |
| [audit](logs/audit.json) | 7.744 | 0 |
| [dependencies](logs/dependencies.json) | 29.318 | 0 |
| [fresh](logs/fresh.json) | 27.340 | 0 |
| [graph-check](logs/graph-check.json) | 1.603 | 0 |
| [module-map](logs/module-map.json) | 0.865 | 0 |
| [run-lean4lean](logs/run-lean4lean.json) | 311.927 | 0 |
| [run-nanoda](logs/run-nanoda.json) | 72.492 | 0 |
| [agreement](logs/agreement.json) | 0.084 | 0 |
| [mutants](logs/mutants.json) | 20.528 | 0 |
| [leanchecker](logs/leanchecker.json) | 1597.862 | 0 |
| [bridge-packages](logs/bridge-packages.json) | 0.947 | 0 |
| [pinned-comparison](logs/pinned-comparison.json) | 0.027 | 0 |
| [bridge](logs/bridge.json) | 53.780 | 0 |
| [bridge-after](logs/bridge-after.json) | 0.814 | 0 |

The [wrapper transcript](evidence/core/runner.log) shows the enclosing command's progress and resource report. Its local output directory is replaced by a symbolic path. The [run record](logs/run.json) contains tool versions and digests. The 29 stage records carry command arguments, output digests and child statuses. 17 records use `$PYTHON3` at argument zero, assigned before hashing by [stages.py](checks/stages.py). None of the 29 stage output streams required path substitution. The 84 files listed by [reports.json](logs/reports.json) are distributed unchanged, together with the list and [acceptance.json](logs/acceptance.json).

The count of 29 stages describes the cached run. An installation missing the main Mathlib cache has a separate `mathlib-cache` step. The bridge obtains its own missing cache in its build step. The clean runs here test reconstruction of the project and its specific external dependencies from sources, with pinned versions of the supporting libraries already available. A complete first download on another computer has not been tested.

To audit the **archived** reports off line, without Lean, use the standard library of Python 3.10 or later in the unmodified distribution.

~~~sh
python3 -B evidence/reports.py
python3 -B evidence/alcance.py
~~~

The first inspector is tied to the archived input manifest and the exact cached run. A new run has a different identity even when it uses the same sources. Compare it to the release inventory, its own reports and its own acceptance record. The second inspector also accepts a different graph. Neither inspector performs verification of proof terms.

Before reproducing, verify the external and internal checksums. For example, from a directory containing just the archive and its companion checksum, with the destination `1167` absent, the full sequence is

~~~sh
set -e
shasum -a 256 -c 1167-private-4461620d79bf.tar.gz.sha256
tar -xzf 1167-private-4461620d79bf.tar.gz
cd 1167
shasum -a 256 -c SHA256SUMS
bash verify.sh
~~~

Use `sha256sum -c` instead of `shasum -a 256 -c` where appropriate for the host. The scripts themselves still need the prerequisites above. Neither the checksum of an archive nor an inventory establishes its provenance without a trusted copy for comparison.
