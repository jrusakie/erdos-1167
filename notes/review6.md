# Review 6 (independent, hostile referee, the side V = L) — verbatim

Delegated review (Claude Opus 5.6, maximum effort), 2026-12-22. The reviewer received only `positive.md` (as of commit
`dd94606`), `proof.md`, the sources and a task description, and was told to try to break the proof. While it worked,
`positive.md` was changed (Proposition 2.2 and the facts (K6), (K7) were added); it also checked those changes (its
section 5). The report is reproduced below as written. `proof.md` in the report is the file that is now called
`zfc-results.md`. All findings were applied afterwards (RESEARCH.md §5). The folders `sources/` and the scratch folder that
the report mentions are not part of this repository. The programs of its section 4 are in `checks/review6/`. In a longer
run than the referee's, one test of `gch_check.py` gave a false alarm, because it was made too early (see the comment
there). After moving it, 1,687,313 instances pass.

---

# Referee report on `positive.md` ("Under V = L the negative stepping-up lemma holds for all parameters")

Date: 22 December 2026. Refereed text: `sources/review6/positive.md` (235 lines, sha256 `862230b6…`). Lines of this copy are quoted as **S:n**.

While I was working, the live file `positive.md` was changed (252 lines, sha256 `f03c71e1…`). I compared the two and checked all the changes; see section 5. Lines of the live file are quoted as **L:n**.

## 1. Verdict

**CORRECT AFTER SMALL FIXES. No FATAL and no MAJOR finding.**

* Theorem 3, Corollary 4, Proposition 5, Theorem 2.1 and Theorem 3.1 are correct as stated (Proposition 5 needs one sentence that fixes the reading of `κ_α+1`, finding 2). I found no wrong step and no missing case in any proof.
* One sentence of the refereed copy is false: a parenthesis in (K6) (finding 1). Nothing depends on it, and the live file no longer contains it.
* Corollary 4 and the header sentence "#1167 cannot be decided in ZFC" also depend on `counterexample.md`, which I did not referee.

## 2. Findings

| # | Severity | Place | Short description | In the live file |
|---|---|---|---|---|
| 1 | MINOR | S:45 | "also contained in EHMR84 Theorem 42.1" is false in one configuration | fixed |
| 2 | MINOR | S:12, S:26–30, S:225 | reading of `κ_α+1` is not fixed, but Proposition 5 needs the cardinal reading | open |
| 3 | MINOR | S:171 | authorship and status of [D] are understated | open |
| 4 | NIT | S:81, 83, 65 | wrong or missing references for known lemmas | open |
| 5 | NIT | S:33 | "That case is (H)": Exception 3 is about all superscripts `≥ 3` | open |
| 6 | NIT | S:45 | (K6) is labelled as a citation, but it is a long proof in another file of the author | fixed |
| 7 | NIT | S:103 | one step of 1.4(c) is too short | open |
| 8 | NIT | S:205–210, S:155–165 | the letters `r` and `μ` are used twice | open |
| 9 | NIT | S:228 | "a failure of #1218" | open |
| 10 | NIT | L:34–35 | "It was proved …" now refers to the wrong thing | new in the live file |

### Finding 1 (MINOR). (K6), S:45, last sentence

*"(It is also contained in EHMR84 Theorem 42.1 for superscript 4.)"* This is not so. Exception 3 (p. 260) is stated for every superscript `r ≥ 3`, through `κ^{-(r-2)}`, and the Remark below it says *"If (Exception 3) holds then we do not know whether or not (□) holds even in case r=3"*. EHR65, Theorem I(i), p. 130, has the same exception for all `r ≥ 3`.

Take `κ` singular, `cf κ = τ^+`, `τ` singular, `λ = κ^+`, and targets `(κ,(4)_μ)` with `cf τ ≤ μ < τ`. The first instance is `λ = ℵ_{ω_{ω+1}+1}` with targets `(ℵ_{ω_{ω+1}},(4)_{ℵ_0})`. For superscript 4 and base `λ^+ = κ^{++}` we have `(κ^{++})^{-2} = κ` and `h(κ^{++}) = 2`. So (o′) and Exception 3 hold, and the theorem says nothing about `κ^{++} → (κ,(5)_μ)⁴`. It also says nothing about the hypothesis `κ^+ ↛ (κ,(4)_μ)³`.

NSU does hold there, by relation (24.3) and absorption of the 8 extra colours (`proof.md`, Theorem 9; also L:170–182). So only the parenthesis is wrong. *Repair:* delete it. The live file has done this.

### Finding 2 (MINOR). The reading of `κ_α+1`

`counterexample.md` says that it does not matter whether `κ_α+1` is a cardinal sum or an ordinal. In `positive.md` it does matter in one place.

* Theorem 3 and Corollary 4 hold in both readings. (For infinite `κ_α` the cardinal version of the negative relation is the stronger one.)
* Proposition 5, direction "NSU ⇒ (H)" (S:225: *"By NSU `κ^+ = 2^κ ↛ (κ,(4)_{cf τ})³`"*), uses `κ+1 = κ`. In the ordinal reading NSU only gives `κ^+ ↛ (κ+1,(4)_{cf τ})³`, which is formally weaker than (H). I do not see a proof of (H) from it.
* So the remarks "#1167 is the same as #1218 for all such `κ`" (S:30) and "equivalent to that conjecture" (L:31) are also proved only for the cardinal reading.

*Repair:* one sentence in §0, for example: "`κ_α+1` is a cardinal sum, as in EHMR84 (p. 132: 'Note that + always means cardinal addition') and in Formal Conjectures; Theorem 3 and Corollary 4 hold in the ordinal reading too." `sources/FC_1167.lean` agrees with this: "Here + means cardinal addition".

### Finding 3 (MINOR). Description of [D], S:171 (L:188)

*"it was written with AI help"* understates what [D] says about itself: *"The mathematical work and writing were carried out by OpenAI Codex. DotCSV initiated the investigation and provided computing resources. This is a manuscript for review."* Its README adds: *"Specialist peer review and priority remain to be established."* A reader who sees "Theorem 3.1 (DotCSV [D])" should be told this.

Also, "has a Lean check of its two conditional implications" is a report of the README. If nobody on this side has run it, write "according to its README".

### Finding 4 (NIT). References

* S:81 (L:84), Lemma 1.4(a), "EHMR84 §21": the right place is §20, relation (20.8), p. 113, which follows from Corollary 19.7, relation (19.12), p. 108. §21 (Corollary 21.3, p. 115) is about `κ ↛ (κ,(cf κ)^+)²`, that is, about `κ` itself and not about `κ^+`.
* S:83 (L:86), Lemma 1.4(b), "known": this is EHMR84 Theorem 19.9, p. 110, together with König's theorem.
* S:65 (L:68), Lemma 1.3: part (a) is EHMR84 Corollary 21.2, p. 115. Under GCH both directions are Lemma 4 of EHR65, pp. 113–114.
* S:225 (L:242), Proposition 5, "⇒": for the first instance this argument is already on p. 144 of EHMR84. There (15) `ℵ_{ω+1} ↛ (ℵ_{ω+1},(3)_{ℵ_0})²` comes from Theorem 20.2, (16) comes from it by Corollary 21.2, and the authors say that Lemma 24.1 "is not applicable here to deduce (14)". This is worth citing.

### Finding 5 (NIT). "That case is (H)", S:33 (L:34)

Exception 3 is stated for all superscripts `≥ 3`, but (H) only for superscript 3. The sentence is right in substance, since the higher superscripts reduce to (H): superscript 4 by (24.3) and absorption, superscripts `≥ 5` by 24.1 d). The book says the same on p. 233 ("there are no genuinely new problems for the case r ≥ 4"). *Repair:* add half a sentence.

### Finding 6 (NIT). Status of (K6)

"[cited]" is defined as "quoted from the literature". (K6) of the refereed copy is instead Theorem 9 of `proof.md`, a long case analysis in ZFC. It is correct under GCH (I checked the parts that are needed, see 3.5), but under GCH a proof of half a page is possible. The live file now has such a proof (Proposition 2.2), and it is correct.

### Finding 7 (NIT). Lemma 1.4(c), S:103 (L:106)

*"If `i ∈ M`, then `x` was not added to `Y_i`, so `Y_i ∪ {x}` is not free."* This is correct, but the reason is missing. Suggested text: "In round `i`, when `ξ` was considered, the set constructed so far did not meet `A_ξ`, and no element was added. So no element of `A_ξ∖⋃_{i'<i}Y_{i'}` kept it free; in particular `x` did not."

### Finding 8 (NIT). Notation

* In 3.4(iii) `r` is `sup r(x_{i'})`, `r(x)` is a function, and `r` is the exponent in the rest of the file.
* In case 3d of Theorem 2.1 `μ` is the least infinite cardinal above certain cardinals. In (E) and in the part with one infinite target it is the number of the other colours.

### Finding 9 (NIT). S:228 (L:245)

*"a failure of #1218 under GCH would need large cardinals"*: #1218 is a question and cannot fail. Better: "a counterexample to (H) under GCH would imply that there is a non-tame mouse ([D], Corollary 8, by a theorem of Sargsyan)". In [D] this is stated for every pair `κ,τ` of (H), not only for the first one.

### Finding 10 (NIT, only in the live file). L:34–35

After the new sentence "So Proposition 5 is implicit in these sources; we have not seen it stated." the next line begins "It was proved from GCH and `□` by DotCSV". "It" now seems to mean Proposition 5. *Repair:* "(H) was proved from GCH and `□_κ` by DotCSV …".

### Optional improvement (not an error)

The proof of 3.1 also works for `□_{κ,τ}` (at most `τ` clubs at each level, coherence in the usual sense). Choose one club `C_t` at each limit `t`. If `δ` is a limit point of `C_t`, then the trace `D = C_t∩δ` is one of at most `τ` clubs at `δ`, and in (6) one has to replace `q(x,δ)` by `Q_D(x) = max{a(|D∩x|), q(x,min(D∖x))}`, with `q(x,x) = 0`. In 3.4(iv) the set `J'` can be chosen so that all its `z` have the same trace (or all belong to the first case of (6)), because `χ = τ^+` is regular. Nothing else changes. So Theorem 3 needs only GCH and `□_{κ,τ}` for the relevant pairs `κ,τ`.

## 3. What I verified in detail

I went through every item below line by line. For Section 3, §1 and Theorem 2.1 I did this twice, the second time again from the first line.

### 3.1. Section 3 (Theorem 3.1): correct and complete

* **Walks and `q`.** The walk is defined and finite (successor steps `C_{s+1} = {s}` included). `C_{t_l}∩x` is a proper initial segment of a set of type `≤ κ`, so `a(|C_{t_l}∩x|)` is defined.
* **(5).** `|C_{t_l}∩x| ≤ m_i` gives a position `< m_i^+`; `x` is determined by `z` and a finite sequence of positions; the bound is `m_i^+ < κ`.
* **(6).** For `l < n−1`, `δ ∉ C_{t_l}` and `C_{t_l}` is closed, so the trace on `δ` is bounded. *`δ` not a limit point of `C_t`* (this includes `t = δ+1`): the walk to `x` passes through `δ`, and `s_z = q(δ,z)`. *`δ` a limit point of `C_t`*: `C_t∩δ = C_δ` by coherence, and `δ` itself is not on the walk to `x`, but the first value and the next step from `t` are the same as those from `δ`. Walks of length 1 are covered (`s_z = 0` in the second case).
* **3.3.** Both 4-set arguments are right; `e(i,i) = 0` guarantees three different values. The number of colours is `θ+θ = θ`.
* **3.4(i), (ii).** The rows and columns are 0-homogeneous for `e`, hence bounded in `χ`. `H` has type `κ`, `ξ < κ^+`, `cf ξ = χ`.
* **3.4(iii).** The recursion can be carried out at every `i < χ`: `r < χ` because `χ` is regular; the union has size `≤ χ·m_r^+ < κ`; the earlier points and the `i`-th element of `J` are bounded in `ξ`. (7) and the strict increase of `r(x_i)` follow.
* **3.4(iv).** `δ < ξ` because `τ < cf ξ`. Both pigeonhole steps use only that `χ = τ^+` is regular and larger than `τ`. (8) is correct, the `a_i` increase strictly, `|A| = τ`.
* **3.4(v).** `β = q(x_i,z) > r(x_{i'}) ≥ t_A` and `β < χ`, so (1) applies. The contradiction comes from the second test on `x_k < x_i < z`.
* **Hypotheses.** Full `□_κ` is enough, and it is used only in the second case of (6). `2^τ = τ^+` is used only for `e`. The value of `cf δ` is not used. No strong limit hypothesis on `κ` is needed.

### 3.2. Lemma 1.4(c): correct

The enumeration uses `(τ^+)^τ = τ^+`. The sets `K_{β,j}` are fixed before `F_j(β)` is chosen, and the recursion on `β` uses only `e` on `[β]²`. `f(x) ⊆ F_j(x)` (the "least `j`" convention makes `f(x)` smaller, never larger). The counting uses `τ_j^+ < τ`, which is right because `τ` is a limit cardinal. The convention does no harm in the last paragraph either: `α ∈ F_j(β)` gives `e(α,β) ≠ 0`, possibly with a smaller index. Property (1) holds with `t_A = max(ξ, sup A)`; this is the argument of EHMR84, p. 113.

### 3.3. Lemmas 1.1, 1.2, 1.3, 1.4(a), (b): correct

All cardinal estimates were checked, in particular in 1.3(b): `|D_j| ≤ d_j`, `2^{d_j} ≤ ν_j`, `|γ|^χ ≤ 2^σ ≤ ν_0`.

### 3.4. Theorem 2.1: correct, and the case distinction is complete

* Every use of (K1), that is, of 24.1 a), is legitimate: two infinite targets, one of them regular, all new targets `≥ 3` and `≤ κ_α`.
* *Case 1:* `ρ < τ` follows from (3); there are at least `cf τ` targets above every `ν < τ`; the recursive choice of the `α_j` works.
* *Case 3b:* the choice of `χ` different colours and `α*` works, because fewer than `χ` of the `κ_α` are bounded in `λ`.
* *Case 3d:* `χ = τ^+` with `cf τ ≤ μ ≤ τ`; the proof that `τ` is singular is right; `μ < θ` in the last step really follows from the minimality of `μ`.
* (E) is exactly Exception 3 of the book for superscript 3 and base `λ^+`.
* I found no GCH parameters for which the theorem fails (section 4).

### 3.5. The cited facts

I compared the quotations with images of the pages.

* **(K1)** = EHMR84 Lemma 24.1 a)–e), p. 132. **(K2)** = (24.4) and EHR65 Lemma 5E, p. 127. **(K3)** = Corollary 25.7, p. 144, and (11), p. 142. **(K5)** = EHR65 Theorem 11, p. 124, and (24.6). All are quoted correctly and used within their hypotheses. I also proved (K1), (K2), (K3) and (K5) again for myself. In 24.1 a) the second infinite target may be singular; Cases 3c and 3d need this, and it is correct.
* **(K4)** is standard.
* **(K6)** is true under GCH. In `proof.md` I checked Proposition 1, Lemmas 2, 3 and 8, Theorem 6, and steps 1–7 and 10 of Theorem 9. Under GCH a finite `F` forces `λ = κ`, so steps 8, 9, 11 and the exception (★★) are not needed.
* The quotation from p. 233 is exact. Theorems 36.2 and 42.1 are attributed to Erdős–Hajnal–Rado 1965 in the book, as the text says.

### 3.6. Proposition 5, Corollary 4, claims about novelty

* Proposition 5 is correct in the cardinal reading, in both directions (finding 2).
* Corollary 4 is a correct deduction from Theorem 3 and from Corollary 2 of `counterexample.md`; `r = 2`, `γ = ω` agree.
* I saw no overclaiming about novelty. That Theorem 3.1 is from [D] and that the two tests are earlier work of Svyable agrees with [D].
* I read the proof of Theorems 1 and 5 of [D] and found no error. §3 of `positive.md` is indeed a simplification of it. Nothing in `positive.md` depends on [D].

## 4. Tests

These programs test the logic and the cardinal arithmetic. They do not prove anything about colourings of uncountable sets. They are in the scratch folder of the session, not in the repository.

1. **Theorem 2.1 against the book.** The proof was run as an algorithm on a symbolic chain of about 60 cardinals. The chain contains `ℵ_ω`, `ℵ_{ω·2}`, `ℵ_{ω_1}`, `ℵ_{ω_ω}`, `ℵ_{ω_{ω+1}}`, singular cardinals whose cofinality is the successor of a singular, an inaccessible and a weakly compact cardinal. Every intermediate claim was compared with Theorem 36.2. Result: 836,118 instances, no conflict, and every branch of the proof was reached (for example (E) 42 times, 3b 10,209 times, 3d with 1.4(a) 13,647 times, 3d with 1.4(c) 11,177 times). (E) occurred exactly when Exception 3 holds.
2. **NSU against the book for `r = 2,3,4,5`** (Theorems 36.2 and 42.1), more than 530,000 instances for each `r`: the base relation is never negative while the conclusion is positive. For `r = 3` and `r = 4` there are instances in which the book decides neither the hypothesis nor the conclusion; this confirms finding 1.
3. **Property (6)** on a coherent sequence of clubs on `ω³`, with order types in place of `a(·)`: 28,704 equalities, both cases and walks of length 1 included, all correct.
4. **Colouring 3.3** on finite sets: 200,560 four-element sets, none homogeneous in a colour different from 0.
5. **By hand** (all agree with Theorem 36.2):
   * `λ = ℵ_{ω+1}`, `ω` targets `ℵ_ω`: Case 1 with 1.4(b), `κ'_{α_n} = ℵ_{n+1}`. With finitely many targets `ℵ_ω` the hypothesis fails, by 1.1.
   * `λ = ℵ_{ω_{ω+1}}`: targets `(λ,(3)_ω)` and `(λ,(3)_{ℵ_1})` are case (E); `(λ,(3)_{ℵ_ω})` is (K3); `(λ,λ)` is 3c with `κ'_{α_0} = ℵ_{ω+2}`; `(λ,ℵ_ω)` is 3d with 1.4(a) and `κ'_{α_0} = ℵ_1`.
   * `λ = ℵ_{ω_1}`: `(λ,(3)_ω)` is (K3); `(λ,ℵ_ω)` is 3c with `κ'_{α_0} = ℵ_2`; `(ℵ_ω,ℵ_ω)` is 3a (the hypothesis fails); singular targets unbounded in `λ` are 3b. The targets `(λ,λ,(3)_ω)` are 3c and agree with Corollary 25.9 of the book (p. 145).
   * `cf λ = ℵ_{ω_{ω+1}+1}`: for `(λ,ℵ_ω)` the hypothesis fails, by 1.2; `(λ,ℵ_ω,(3)_{ℵ_{ω+1}})` is 3d with 1.4(c).

## 5. The live version of `positive.md` (sha256 `f03c71e1…`)

I compared it with the refereed copy. The changes are: the remark on the history of (H) (L:30–31), one sentence each in L:34 and L:37, (K5), new facts (K6) and (K7), a new Proposition 2.2, and the reference to it in §4. **All the changes are correct**, apart from finding 10 and the point about the reading in L:31 (finding 2).

* **L:30.** EHR65, p. 131: (5) `ℵ_{β+1} → (ℵ_β,(4)_{ℵ_{cr(β)}})³`, (6) `β > cf(β) > cf(β)∸1 > cr(β)`, *"We conjecture that (5) is false when (6) holds."* This is exactly (H), and Problem 2 on the same page is the first instance.
* **(K6)** = (24.3), p. 132, with `m = 2³+2²−4 = 8`; EHR65 Lemma 5D is on p. 126. Quoted correctly.
* **(K7).** Corollary 19.8, relation (15), p. 109, and Theorem 25.1, relation (4), p. 138, are quoted correctly and give `2^κ ↛ (κ,5)⁴`. I also proved the second step again.
* **Proposition 2.2.** I checked every step. *`F` infinite:* the shift by 8 is one-to-one and does not decrease targets. *`F` finite:* the ramification for triples is correct, the number of `y` with `|P(y)| < κ` is `≤ κ` under GCH, and the pair colouring `g` gives a homogeneous set of size `κ` in the colour `α_1` or an infinite one in a colour of `F`. So `λ = κ`, and (K7) applies.

## 6. What I did not verify

* `counterexample.md`: I read only the statements and the beginning (lines 1–140). Corollary 4 depends on its Corollary 2.
* That EHMR84 Problem 25.8 is Erdős problem #1218. I did not open erdosproblems.com, nor the copies of its pages in `sources/`. The identification agrees with [D].
* The Lean files of [D], its publication on GitHub, its Theorem 6 and Corollary 7, and Sargsyan's theorem.
* That the "indexed square" of [D] is weaker than `□_κ`, which "It proves this from weaker forms of square" (S:171) suggests. For `□_{κ,τ}` it is clear.
* Classical theorems, taken as known: Jensen (GCH and `□_κ` in `L`), Erdős–Rado, Erdős–Dushnik–Miller, Ramsey, König, Fodor.
* The parts of `proof.md` that are not named in 3.5.
* Whether the statements are new. I made no literature search.

I worked alone, changed no file except this report (and page images in `sources/review6/img/`), did not run git, and used no network.
