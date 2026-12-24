# Reading and building the two papers

The two titles share [preamble.tex](preamble.tex) and [edition.tex](edition.tex).
The footer is a prefix of the SHA-256 digest of [the program inventory](../CODE.sha256).
It identifies the proof inputs. The [distribution inventory](../SHA256SUMS)
also covers the articles, documentation and archived evidence.

- [Main paper](1167.pdf) · [TeX driver](1167.tex) · 31 pages. Statements on pp. 1–3, logic and the positive direction on pp. 3–8, internal forcing on pp. 8–17, singularisation and pairs on pp. 17–20, triples on pp. 20–25, conclusions on pp. 25–28, literature and checking on pp. 28–31. Section 10.4 contains a separate metamathematical argument on paper.
- [Classical supplement](supplement.pdf) · [TeX driver](supplement.tex) · 22 pages. Part I starts on p. 2 and Part II on p. 15. Page 1 links to the main arguments. Each part uses its own numbering for displays and lemmas. The supplement retains the full supercompact preparation and the stronger **ordinal** target as arguments on paper. The certified proof of the **cardinal** assertion does not depend on these additional inputs.
- [Index of short Lean references](../evidence/manuscrito.tsv) gives a file and line in the TeX source, the displayed name, its kind, its full form and a Lean module or path. The index covers the inline declaration and module references printed with the command `\node`. Ordinary mathematical notation, prose, tool names and external citations are outside this index. The [claim table](../COBERTURA.tsv) distinguishes audited roots, auxiliary controls and nonformal claims.

## Rebuild outside the distribution

In the root of an unmodified extraction, choose a fresh path for the output and copy the sources there. The recorded build used Tectonic 0.17.0, its existing bundle cache and UTC 2026-12-24 at 00:00 as the fixed PDF creation timestamp. This timestamp is a reproducibility setting.

~~~sh
here=$PWD
out=$(mktemp -d)
cp paper/*.tex "$out"/
(
  set -e
  cd "$out"
  export SOURCE_DATE_EPOCH=1798070400
  for doc in 1167 supplement
  do
    tectonic --untrusted --only-cached --keep-logs -k "$doc.tex"
    cmp "$doc.pdf" "$here/paper/$doc.pdf"
  done
)
~~~

On a cold machine the TeX bundle may first require public downloads. Omit `--only-cached` to allow Tectonic to fetch missing bundle resources. Neither paper is required to build the Lean terms. Changes of TeX engine, fonts, bundle, timestamps or PDF backend may change the output bytes. If that occurs, record the first difference and check the typeset pages, bookmarks, formulae and references.

[The editorial record](../evidence/edicion.json) contains the inputs used by each title, engine and inspection versions, file hashes from two local builds and content-stream hashes by page. Both PDFs matched byte for byte when rebuilt from copies of their TeX inputs. The final passes had no TeX warnings, unresolved references, missing characters or overfull boxes. The inspection checked the targets of internal PDF links, page boundaries, page numbers and program identifiers. The pages were also rendered with Poppler and inspected visually by the same AI assistant. A valid hyperlink destination cannot certify the mathematical content of a citation. The source comparisons are recorded in [BIBLIOGRAFIA.md](../BIBLIOGRAFIA.md) and the [review](../REVISION.md).

The original paper and its historical Appendix A remain available at [revision 092f3818](https://github.com/jrusakie/erdos-1167/tree/092f3818bfd7bc0543532812620abf56ee525f65/paper). The historical program counts and that appendix are outside this build. See [provenance](../PROVENANCE.md) for the roles of the author and the AI systems in each phase.

