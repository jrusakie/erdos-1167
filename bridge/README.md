# The Formal Conjectures bridge

The [upstream problem](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/ErdosProblems/1167.lean) and [partition definition](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjecturesForMathlib/Combinatorics/SetTheory/PartitionRelation.lean) are pinned to `e67fd72ee1f47cc0f1056536be90f642ba124d55`. This separate project uses Lean 4.36.0. The mathematical certificate uses Lean 4.34.1. No object files are mixed across versions.

[make_bridge.py](make_bridge.py) extracts the two definitions from the [local source](../lean/Erdos1167/Partition.lean) and checks that [Bridge.lean](Bridge.lean) and [Altered.lean](Altered.lean) match the intended valid and altered inputs. The valid consumer checks definitional equality for both the relation and the statement. In the altered consumer the bound `r < κ i` becomes `r ≤ κ i`. The only expected error is a type mismatch at the final comparison. The unsolved theorem in the conjectures repository is printed as a control. Its proof is not used for either identity.

Full verification, run from the distribution root with `bash verify.sh`, checks the exact upstream file bytes in addition to the statement comparison, builds this bridge in a fresh directory, checks the two axiom lists and diagnoses the intentional error. [Bridge log](../logs/bridge.log) · [Textual comparison](../logs/pinned-comparison.log) · [Logical interpretation](../ESPECIFICACION.md).

