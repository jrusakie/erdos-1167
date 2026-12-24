# The statement, compared as text

[`lean/Erdos1167/Partition.lean`](../lean/Erdos1167/Partition.lean) contains copies of a definition and of a proposition from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/e67fd72ee1f47cc0f1056536be90f642ba124d55), commit `e67fd72ee1f47cc0f1056536be90f642ba124d55`.
[`compare.py`](compare.py) compares them, modulo white space, with the two original files.

| Here | Formal Conjectures |
|---|---|
| `Erdos1167.Statement`, body | [`1167.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/ErdosProblems/1167.lean), theorem `erdos_1167`: all the text between its name and `:= by sorry` |
| `Combinatorics.cardinalPartitionRel`, signature and body | [`PartitionRelation.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjecturesForMathlib/Combinatorics/SetTheory/PartitionRelation.lean), the definition with the same name |

`upstream/` contains exact copies of the two files, with the ending `.txt`; Lean never reads them. Python 3 is enough:

```
python3 checks/compare.py              # compare with the copies in upstream/, and print their SHA-256
python3 checks/compare.py DIRECTORY    # the same with a checkout of formal-conjectures, which must agree with the copies
python3 checks/compare.py --controls   # also: altered copies of Partition.lean must be reported
```

The workflow [`statement.yml`](../.github/workflows/statement.yml) downloads the two files at that commit and runs these commands.

**What this does not show.** Equal text can have different meanings under different `open` lines, or in another version of Mathlib. Here
the files are compiled with Lean and Mathlib 4.34.1, and Formal Conjectures uses 4.36.0. [`bridge/`](../bridge/) compares the
propositions themselves, in Lean 4.36.0. Neither check concerns the first-order sentence `Q` of the independence theorems; the theorem `faithful` in
[`lean/FirstOrder/Final.lean`](../lean/FirstOrder/Final.lean) connects that sentence with `Erdos1167.Statement`. Whether the statement
of Formal Conjectures expresses the problem of Erdős, Hajnal and Rado is a question for the reader.
