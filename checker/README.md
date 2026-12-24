# Other checkers

The scripts in this folder check the theorems in [`roots.txt`](roots.txt), and all constants on which they depend, with programs other than the kernel of Lean. They begin with the empty environment, so
nothing in Lean or Mathlib is taken for granted. The project must have been built first.

```
bash checker/lean4lean.sh WORKDIR [LOGDIR]
bash checker/nanoda.sh WORKDIR [LOGDIR]        # needs cargo
```

`WORKDIR` can be a new folder; the checkers are fetched into it at fixed commits and compiled. Both scripts also run a control, that is, an altered input that the checker must reject; `lean4lean.sh` also runs small conversion tests with a known answer. Each script fails if a control does not
behave as expected.

| File | Content |
|---|---|
| `roots.txt` | the theorems to which the paper refers |
| `lean4lean.sh` | runs [Lean4Lean](https://github.com/digama0/lean4lean) (M. Carneiro; an implementation of the kernel in Lean), and a stricter variant of it |
| `driver.patch` | adds to Lean4Lean a program that checks the dependencies of given theorems, and the controls |
| `strict.patch` | the stricter variant: the types of the terms in a reduction step are compared. The paper, Appendix A, proves that the theorems accepted by it are true in the set-theoretic interpretation |
| `nanoda.sh`, `nanoda-main.json`, `corrupt_export.py` | runs [nanoda](https://github.com/ammkrn/nanoda_lib) (an implementation in Rust), its configuration, and the control |
| `random-test/` | see below |

**Random test.** `random-test/` contains a program that evaluates random terms, also ill-typed ones, by the set-theoretic interpretation of Appendix A, and compares the values with the answers of the strict variant.
It is a test of the proof in that appendix. To run it, execute `lean4lean.sh`, copy the three `.lean` files into `WORKDIR/lean4lean`, append `lakefile_additions.toml` to the file `lakefile.toml` there, and run in `WORKDIR/lean4lean`

```
lake build WorkDecls workfuzz worklevel
lake env .lake/build/bin/workfuzz 901 1200 100000 8     # seed, number of terms, number of pairs, percentage of noise (steps that ignore the types)
lake env .lake/build/bin/worklevel
```

`BAD 0` means that no contradiction was found. The output for eight seeds is in [`../logs/random-test.log`](../logs/random-test.log).
