# Using the infrastructure without the partition problem

[Applications.lean](Applications.lean) is a downstream file. It imports the logic and three bounded forcing modules. Its five short proofs are checked with the proof project's Lean 4.34.1. They use no statement of an answer to problem 1167. The file is outside the list of 245 roots and is covered as documentation by the distribution manifest. [The example transcript](Applications.log) reports the axioms of each result. It was generated with the clean Lean build preceding the report-comparison fix. That fix changed only two Python scripts and their TSV plan. All Lean inputs match.

| Example | What to reuse | Required setting |
| --- | --- | --- |
| `two_sides` | For an arbitrary sentence, consistency with both signs separately is equivalent to non-derivability of each sign | A closed theory extending the indicated ZF, with the [specified calculus](../lean/Certificado/Logica.lean) |
| `matrix_support` | Apply [amplification](../lean/Fragmento/Sucesiones.lean) twice to cover a matrix of values in a given support | Internal inaccessibility, both index sizes below the critical point, one supported set |
| `first_limit` | Combine the local power computation with the extension of a measure to the successor of the first strong limit above the critical point | Internal inaccessibility and support at that limit |
| `small_at_power` | [Small forcing](../lean/Fragmento/Pequena.lean) preserves a degree measured at the newly computed power | Ground support at the old power, a coded forcing of size strictly below the critical point, a countable model and a generic filter |
| `second_successor` | Commute [two successive cardinal successors](../lean/Fragmento/Potencias.lean) with passage to the extension | The specific internal [chain bound](../lean/Fragmento/Cadena.lean), an infinite threshold and the model and forcing data |

Here `Ic M` is the cardinal structure of a model. A coded domain and its internal function set need not enumerate every external function on the domain. The assumptions on codes, smallness, definability, order and genericity are visible in the file.

## Run locally

From the distribution root **after one successful full run in a fresh extraction**, use the newly built project.

~~~sh
here=$PWD
(
  set -e
  set -- .verify/job-*/sources/lean
  test "$#" -eq 1
  cd "$1"
  LEAN_NUM_THREADS=1 lake env lean "$here/examples/Applications.lean"
)
~~~

If there are several jobs, select the directory of the intended successful run explicitly. The command checks this file and prints five axiom lists. It does not modify the source project or invoke Lean4Lean, nanoda or the full acceptance worker.
