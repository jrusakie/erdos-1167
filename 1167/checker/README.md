# Replaying the 245 roots

Use `bash verify.sh` from the package root. The [full procedure](../REPRODUCE.md) builds the project first and reconciles each checker with [roots.txt](roots.txt). The shell drivers here are stages of that procedure. Running a driver by itself is insufficient for acceptance.

| File | Purpose |
| --- | --- |
| [roots.txt](roots.txt) | Five principal claims first. Also includes the finite and strong limit results, comparisons, earlier theorems and controls |
| [lean4lean.sh](lean4lean.sh) | Builds and runs the reference checker and a stricter variant at the same commit |
| [driver.patch](driver.patch) | Selects the normalized closure and supplies conversion tests |
| [inventory.patch](inventory.patch) | Enumerates the rebuilt names and tests two altered declarations through the typed checker API |
| [strict.patch](strict.patch) | Strengthens selected inference, reduction and comparison steps |
| [nanoda.sh](nanoda.sh) and [configuration](nanoda-main.json) | Export and Rust verification of the full unnormalized closure. The pinned [export auditor](../checks/export.py) prepares both corrupt copies |
| [corrupt_export.py](corrupt_export.py) | Historical single-case utility retained from the original tree. The acceptance pipeline uses the two controls in `checks/export.py` |

The [coverage record](../logs/coverage.json) relates the actual input, names, executables, outputs and negative tests. The two variants of Lean4Lean share code. Neither is treated as an independent proof of kernel soundness. See [trust boundaries](../CONFIANZA.md) and [earlier diagnostics](../evidence/regression/README.md).

