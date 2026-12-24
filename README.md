# Erdős #1167 · Relative independence in Lean · V5

[![V5 Linux checks](https://github.com/jrusakie/erdos-1167/actions/workflows/certificate.yml/badge.svg?branch=main)](https://github.com/jrusakie/erdos-1167/actions/workflows/certificate.yml?query=branch%3Amain) · [Full Linux build and reports](https://github.com/jrusakie/erdos-1167/actions/workflows/certificate.yml?query=branch%3Acertificate-v5) · [V5 release](https://github.com/jrusakie/erdos-1167/releases/tag/certificate-v5.0.0)

If ZFC with the finite degree $D_{18}$ is consistent, ZFC proves neither the general negative stepping-up implication of [Formal Conjectures #1167](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/ErdosProblems/1167.lean) nor its negation. The positive consistency implication requires only consistency of ZFC. This is a relative result in Lean’s metatheory. We do not obtain the negative consistency implication from consistency of ZFC alone.

[Paper](1167/paper/1167.pdf) · [Supplement](1167/paper/supplement.pdf) · [Full specification and results](1167/README.md) · [Referee guide](1167/REFEREE.md) · [Two local reproductions](REPRODUCCION.md) · [Attribution and AI contributions](1167/PROVENANCE.md)

## What changed

The [earlier public review](https://www.erdosproblemaday.com/submission/mfzz9w) identified a paper step from a supercompact to the Cohen hypothesis CS. [V4](https://github.com/jrusakie/erdos-1167/releases/tag/certificate-v4.0.0) replaced that route with internal constructions. V5 retains the [five consistency and nonderivability results](1167/lean/Enlace/ControlFinal.lean) and proves [finite-degree versions](1167/lean/Fragmento/Final.lean). One normal fine $\kappa$-complete ultrafilter on $\mathcal P_\kappa(X)$ suffices for an uncountable cardinal $\kappa$ and one support of size $\theta_{18}$, where $\theta_0=\kappa$ and $\theta_{i+1}=2^{\theta_i}$. This is a sufficient bound. Its optimality is open.

In one model, for the same singular strong limit $\lambda$, the relation for pairs fails and the relation for triples holds with countably many colours.

$$
\lambda\nrightarrow(\lambda,(3)_\omega)^2,\qquad
2^\lambda\longrightarrow(\lambda,(4)_\omega)^3.
$$

## Check this version

Read the [requirements](1167/REPRODUCE.md) before running the full verification from this branch.

```sh
cd 1167
bash verify.sh
```

For a quick comparison of the two recorded runs from the repository root, use `python3 -B reproduccion/contraste.py`. This checks evidence only. Both archived runs were on the same Mac. The original reports and PDF files predate the public Linux workflow. No independent human review is claimed.

### Linux verification

The [V5 workflow](.github/workflows/certificate.yml) checks the released archive against the source tree, compares the upstream statement, and runs `bash verify.sh --accept` on Ubuntu 24.04 with fresh dependencies. It runs the same 29 verification stages as the local builds plus a required Mathlib cache download, for 30 stages in total. It checks all 245 roots and five downstream examples. The Linux reports are available as artifacts of the full runs for 30 days. The source and manifest digests in `acceptance.json` identify the verified inputs.

When the very same commit moves from `certificate-v5` to `main`, the workflow validates the successful Linux run’s reports again and links the original run in the job summary. If no matching run is available it rebuilds. **Run workflow** always requests a fresh build. The automated checks do not constitute peer review.

The directory [1167](1167/) and the [original archive](1167-private-4461620d79bf.tar.gz) preserve the tested distribution byte for byte. References to “private” describe its preparation before this public release. The second verification receipt remains outside that archive. The [license](1167/LICENSE), [notices](1167/NOTICE) and [dependency terms](1167/BIBLIOTECAS.md) apply as documented. External Jensen sources are fetched separately.
