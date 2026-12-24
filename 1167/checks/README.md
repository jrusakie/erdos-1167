# Checks and negative controls

Run `bash verify.sh` from the parent directory. [REPRODUCE](../REPRODUCE.md) documents inputs, modes and resource use. This directory combines checks of mathematical intent with tests of the verification process.

| Files | Responsibility |
| --- | --- |
| [protocol.py](protocol.py), [lock.py](lock.py), [verify.py](verify.py), [worker.py](worker.py), [stages.py](stages.py) | Pin the required names and inventories. Start a fresh run, record the stages and reject incomplete runs |
| [sources.py](sources.py), [external.py](external.py), [external.tsv](external.tsv) | Pin public Git objects, verify source trees and materialize the selected source ports |
| [compare.py](compare.py), [upstream](upstream/) | Check the definition of the partition relation and the entire body of the conjecture. Compare to the snapshots and the pinned repository. Whitespace changes and comment decoys are controls |
| [scan_sources.py](scan_sources.py), [axiom_lists.py](axiom_lists.py) | Additional lexical checks and parsing of the independent axiom reports |
| [graph.py](graph.py), [modules.py](modules.py), [replay.py](replay.py) | Compute and label the dependency graph, check required and excluded paths, map module hashes and replay the installed checker |
| [checked_names.py](checked_names.py), [export.py](export.py), [judge.py](judge.py) | Reconcile the independent runs with the required names, diagnostics and reports. Inspect the exported expressions and record both changes |
| [PLAN.tsv](PLAN.tsv), [variants.py](variants.py), [mutations.py](mutations.py) | Expected effects, typed consumers, semantic controls and altered records. See [actual outcomes](../MUTACIONES.tsv) |

The two upstream snapshots are text. The [Lean identity tests](../bridge/README.md) use the upstream definitions in their own project. Neither the snapshots nor the conjecture stub are imported into the proof library.

