import Transfer.Forcing
import Erdos1167.Ground
import Erdos1167.MainV
import Erdos1167.LastModel
import Erdos1167.Solovay
import Erdos1167.Pairs

/-!
# The second extension: what Magidor's forcing forces

`PhiW K L` is a closed formula about functions between the sets `L`, `K`, the initial segments of `L`, the finite subsets of `L` and `K`, and the set of colours.

* `not_statement_of_holds` is applied in `W = V[G]`: if `PhiW K L` is true, then the statement of problem 1167 is false.
* `forced_PhiW` is applied in `V`: every condition of Magidor's forcing for a suitable coherent sequence forces `PhiW K L`. `exists_forced_PhiW_full` in `Transfer/Cohen.lean` provides the sequence.
* `not_statement_of_generic` (in `Transfer/Main.lean`) is a conditional analogue inside one universe, which the paper does not use: if every condition of a preorder forces `PhiW K L`, and there are
  a filter and names as in `holds_of_generic`, then the statement is false.

No property of a generic filter and no property of `V[G]` is assumed in the first two theorems.
-/

open Cardinal Set
universe u
namespace Erdos1167
open Fm PName

/-- The colours: `none` is the colour of the large homogeneous set, and there are countably many other colours. -/
abbrev Colour : Type u := Option (ULift.{u} ℕ)

theorem mk_colour : #Colour.{u} = ℵ₀ := by simp [Colour]

section formulas
variable (V : Type u → Type u → Type u)

/-- Every nonempty subset of `X` has a least element. -/
def wfF (X : Type u) [LT X] : Fm V :=
  allF fun H : V X Bit => imp (ex fun x : X => eq H x tt) (ex fun x : X => and (eq H x tt) (all fun y : X => imp (chk (y < x)) (neg (eq H y tt))))

/-- `X` is infinite. -/
def infF (X : Type u) : Fm V := all fun s : Finset X => ex fun x : X => chk (x ∉ s)

/-- No function from an initial segment of `L` to `L` is onto. -/
def smallF (L : Type u) [LT L] : Fm V :=
  all fun b : L => allF fun g : V {x // x < b} L => ex fun y : L => all fun j : {x // x < b} => neg (eq g j y)

/-- There is a colouring `f` of the pairs of `L` such that there is no triangle in a colour `n ≠ none`, and every set that is homogeneous in the
colour `none` is contained in the range of a function on an initial segment of `L`. -/
def negF (L : Type u) [LinearOrder L] : Fm V :=
  exF fun f : V (Finset L) Colour.{u} => and
    (all fun n : Colour.{u} => imp (chk (n ≠ none)) (all fun x : L => all fun y : L => all fun z : L => imp (chk (x < y ∧ y < z))
      (neg (and (eq f {x, y} n) (and (eq f {x, z} n) (eq f {y, z} n))))))
    (allF fun H : V L Bit => imp
      (all fun x : L => all fun y : L => imp (chk (x < y)) (imp (eq H x tt) (imp (eq H y tt) (eq f {x, y} none))))
      (ex fun b : L => exF fun g : V {x // x < b} L => all fun x : L => imp (eq H x tt) (ex fun j : {x // x < b} => eq g j x)))

/-- For every colouring `F` of the triples of `K` there is a homogeneous set with four elements in a colour `n ≠ none`, or there is a set `H` that is homogeneous
in the colour `none` and is not contained in the range of any function on an initial segment of `L`. -/
def posF (K L : Type u) [LT L] : Fm V :=
  allF fun F : V (Finset K) Colour.{u} => or
    (ex fun n : Colour.{u} => and (chk (n ≠ none)) (ex fun s : Finset K => and (chk (s.card = 4))
      (all fun t : Finset K => imp (chk (t ⊆ s ∧ t.card = 3)) (eq F t n))))
    (exF fun H : V K Bit => and
      (all fun t : Finset K => imp (chk (t.card = 3)) (imp (all fun x : K => imp (chk (x ∈ t)) (eq H x tt)) (eq F t none)))
      (all fun b : L => allF fun g : V {x // x < b} K => ex fun x : K => and (eq H x tt) (all fun j : {x // x < b} => neg (eq g j x))))

/-- There are pairwise different subsets of `L` that are indexed by the elements of `K`. -/
def rowsF (K L : Type u) : Fm V :=
  exF fun R : V (K × L) Bit => all fun y : K => all fun y' : K => imp (chk (y ≠ y')) (ex fun x : L => ex fun b : Bit.{u} => and (eq R (y, x) b) (neg (eq R (y', x) b)))

/-- The formula for the last model. -/
def phiW (K L : Type u) [LinearOrder L] : Fm V :=
  and (infF V L) (and (wfF V L) (and (smallF V L) (and (negF V L) (and (posF V K L) (rowsF V K L)))))

end formulas

/-- Proves that a formula is uniform in the variables. -/
macro "uniform_tac" : tactic => `(tactic| repeat' first
  | exact Fm.Rel.chk _
  | (refine Fm.Rel.eq _ _ ?_; assumption)
  | refine Fm.Rel.neg ?_
  | refine Fm.Rel.and ?_ ?_
  | refine Fm.Rel.or ?_ ?_
  | refine Fm.Rel.imp ?_ ?_
  | (refine Fm.Rel.all fun _ => ?_)
  | (refine Fm.Rel.ex fun _ => ?_)
  | (refine Fm.Rel.allF fun _ _ _ => ?_)
  | (refine Fm.Rel.exF fun _ _ _ => ?_))

/-- The closed formula for the last model. -/
def PhiW (K L : Type u) [LinearOrder L] : Closed.{u} where
  fm V := phiW V K L
  uniform R := by unfold phiW infF wfF smallF negF posF rowsF; uniform_tac

/-! ### Applied in `W` -/

section holds
variable {K L : Type u} [LinearOrder L]

theorem infinite_of_holds {X : Type u} (h : (infF Fn X).holds) : Infinite X := by
  have h : ∀ s : Finset X, ∃ x, x ∉ s := h
  refine Infinite.of_not_fintype fun hf => ?_
  obtain ⟨x, hx⟩ := h Finset.univ
  exact hx (Finset.mem_univ x)

theorem wf_of_holds {X : Type u} [Preorder X] (h : (wfF Fn X).holds) : WellFoundedLT X := by
  classical
  have h : ∀ H : X → Bit.{u}, (∃ x, H x = tt) → ∃ x, H x = tt ∧ ∀ y, y < x → ¬ H y = tt := h
  refine WellFounded.wellFounded_iff_has_min.2 fun s ⟨x, hx⟩ => ?_
  obtain ⟨m, hm, hm'⟩ := h (fun x => ⟨decide (x ∈ s)⟩) ⟨x, by simp [hx]⟩
  refine ⟨m, by simpa using hm, fun y hy hlt => hm' y hlt (by simp [hy])⟩

theorem mk_Iio_lt_of_holds (h : (smallF Fn L).holds) (b : L) : #(Iio b) < #L := by
  have h : ∀ b : L, ∀ g : {x // x < b} → L, ∃ y, ∀ j, ¬ g j = y := h
  refine not_le.1 fun hle => ?_
  obtain ⟨e⟩ := hle
  have : Nonempty L := ⟨b⟩
  obtain ⟨y, hy⟩ := h b (Function.invFun e)
  exact hy (e y) (Function.leftInverse_invFun e.injective y)

/-- A set that is contained in the range of a function on an initial segment is not larger than the initial segment. -/
theorem mk_le_of_cover {X : Type u} {b : L} {H : Set X} {g : {x // x < b} → X} (h : ∀ x ∈ H, ∃ j, g j = x) : #H ≤ #(Iio b) :=
  (mk_le_mk_of_subset (t := range g) h).trans mk_range_le

theorem not_arrow_of_holds (hs : (smallF Fn L).holds) (h : (negF Fn L).holds) : ¬ Arrow #L 2 (fun i : Colour.{u} => i.elim #L fun _ => 3) := by
  classical
  obtain ⟨f, h1, h2⟩ := h
  have h1 : ∀ n : Colour.{u}, n ≠ none → ∀ x y z : L, (x < y ∧ y < z) → ¬ (f {x, y} = n ∧ f {x, z} = n ∧ f {y, z} = n) := h1
  have h2 : ∀ H : L → Bit.{u}, (∀ x y, x < y → H x = tt → H y = tt → f {x, y} = none) → ∃ b : L, ∃ g : {x // x < b} → L, ∀ x, H x = tt → ∃ j, g j = x := h2
  intro hA
  obtain ⟨i, H, hH, hhom⟩ := hA L rfl f
  have hpair : ∀ x ∈ H, ∀ y ∈ H, x < y → f {x, y} = i := fun x hx y hy hxy =>
    hhom _ (Finset.card_pair hxy.ne) (by simp [insert_subset_iff, hx, hy])
  cases i with
  | none =>
    obtain ⟨b, g, hg⟩ := h2 (fun x => ⟨decide (x ∈ H)⟩) fun x y hxy hx hy => hpair x (by simpa using hx) y (by simpa using hy) hxy
    have h3 : #H ≤ #(Iio b) := mk_le_of_cover fun x hx => hg x (by simp [hx])
    rw [hH] at h3
    exact absurd h3 (not_le.2 (mk_Iio_lt_of_holds hs b))
  | some n =>
    obtain ⟨t, ht, ht3⟩ := mk_set_eq_nat_iff_finset.1 (hH : #H = (3 : ℕ))
    have hx : ∀ p, t.orderEmbOfFin ht3 p ∈ H := fun p => ht ▸ t.orderEmbOfFin_mem ht3 p
    have hlt : ∀ {p q : Fin 3}, p < q → t.orderEmbOfFin ht3 p < t.orderEmbOfFin ht3 q := fun h => (t.orderEmbOfFin ht3).strictMono h
    exact h1 (some n) (by simp) _ _ _ ⟨hlt (show (0 : Fin 3) < 1 by decide), hlt (show (1 : Fin 3) < 2 by decide)⟩
      ⟨hpair _ (hx _) _ (hx _) (hlt (by decide)), hpair _ (hx _) _ (hx _) (hlt (by decide)), hpair _ (hx _) _ (hx _) (hlt (by decide))⟩

theorem arrow_of_holds [WellFoundedLT L] (h : (posF Fn K L).holds) : Arrow #K 3 (fun i : Colour.{u} => i.elim #L fun _ => 4) := by
  classical
  refine arrow_of_le rfl fun F => ?_
  rcases h F with ⟨n, hn, s, hs, h⟩ | ⟨H, h1, h2⟩
  · have hn : n ≠ none := hn
    have hs : s.card = 4 := hs
    have h : ∀ t : Finset K, (t ⊆ s ∧ t.card = 3) → F t = n := h
    refine ⟨n, s, ?_, fun t ht hts => h t ⟨by exact_mod_cast hts, ht⟩⟩
    obtain ⟨m, rfl⟩ := Option.ne_none_iff_exists'.1 hn
    simp [hs]
  · have h1 : ∀ t : Finset K, t.card = 3 → (∀ x, x ∈ t → H x = tt) → F t = none := h1
    have h2 : ∀ b : L, ∀ g : {x // x < b} → K, ∃ x, H x = tt ∧ ∀ j, ¬ g j = x := h2
    refine ⟨none, {x | H x = tt}, not_lt.1 fun hlt => ?_, fun t ht hts => h1 t ht fun x hx => hts hx⟩
    obtain ⟨b, hb⟩ := CoherentSeq.exists_Iio_eq (L := L) hlt
    obtain ⟨e⟩ := Cardinal.eq.1 hb
    obtain ⟨x, hx, hx'⟩ := h2 b fun j => (e j).1
    exact hx' (e.symm ⟨x, hx⟩) (by simp)

omit [LinearOrder L] in
theorem mk_le_of_holds (h : (rowsF Fn K L).holds) : #K ≤ 2 ^ #L := by
  obtain ⟨R, h⟩ := h
  have h : ∀ y y' : K, y ≠ y' → ∃ x : L, ∃ b : Bit.{u}, R (y, x) = b ∧ ¬ R (y', x) = b := h
  rw [← mk_set]
  refine mk_le_of_injective (f := fun y => {x | R (y, x) = tt}) fun y y' he => ?_
  by_contra hne
  obtain ⟨x, b, h1, h2⟩ := h y y' hne
  have h3 : R (y, x) = tt ↔ R (y', x) = tt := by simpa using congrArg (x ∈ ·) he
  refine h2 ?_
  rw [h1] at h3
  rcases b with ⟨b⟩
  rcases hR : R (y', x) with ⟨b'⟩
  rw [hR] at h3
  cases b <;> cases b' <;> simp_all

/-- The two relations of Theorem 1 of Part I of the supplement refute the statement of problem 1167. -/
theorem not_statement_of_arrow {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) (hneg : ¬ Arrow lam 2 (fun i : Colour.{u} => i.elim lam fun _ => 3))
    (hpos : Arrow (2 ^ lam) 3 (fun i : Colour.{u} => i.elim lam fun _ => 4)) : ¬ Statement.{u} := by
  intro hS
  obtain ⟨E, hE⟩ := exists_colour_equiv.{u}
  have : Nonempty (Ordinal.omega0 : Ordinal.{u}).ToType := ⟨E.symm none⟩
  refine hneg ((cardinalPartitionRel_iff.1 (hS 2 le_rfl lam hlam Ordinal.omega0 (Ordinal.natCast_lt_omega0 2).le (targets lam 3) (fun i => ?_) ?_)).congr E (hE lam 3))
  · unfold targets
    split_ifs
    · exact natCast_lt_aleph0.trans_le hlam
    · norm_num
  · refine cardinalPartitionRel_iff.2 (hpos.congr E.symm fun i => ?_)
    have h := hE lam 3 (E.symm i)
    rw [Equiv.apply_symm_apply] at h
    rw [← h]
    cases i with
    | none => exact add_one_eq hlam
    | some n => change (3 : Cardinal.{u}) + 1 = 4; norm_num

/-- **Applied in `W`.** If `PhiW K L` is true, then the statement of problem 1167 is false: `lam = #L` satisfies `lam ↛ (lam, (3)_ω)²` and `2 ^ lam → (lam, (4)_ω)³`. -/
theorem not_statement_of_holds (h : (PhiW K L).Holds) : ¬ Statement.{u} := by
  obtain ⟨hinf, hwf, hsmall, hneg, hpos, hrows⟩ := h
  have := infinite_of_holds hinf
  have := wf_of_holds hwf
  exact not_statement_of_arrow (aleph0_le_mk L) (not_arrow_of_holds hsmall hneg) ((arrow_of_holds hpos).mono_left (mk_le_of_holds hrows))

end holds

/-! ### Applied in `V` -/

section forced
variable {P : Type u} [Preorder P]

/-- The variables range over all names. -/
abbrev nmAll (P : Type u) [Preorder P] : ∀ X S : Type u, Nm P X S → X → PName P S := fun _ _ c => c

/-- `p` forces `φ`; the variables range over all names. -/
abbrev Frc (p : P) (φ : Fm (Nm P)) : Prop := φ.forced (nmAll P) p

theorem frc_infF {X : Type u} [Infinite X] (p : P) : Frc p (infF _ X) := fun s q _ => ⟨q, le_rfl, Infinite.exists_notMem_finset s⟩

/-- A well-order remains a well-order. -/
theorem frc_wfF {X : Type u} [LinearOrder X] [WellFoundedLT X] (p : P) : Frc p (wfF _ X) := by
  intro H q _ hex r hr
  obtain ⟨r₁, hr₁, x₁, hx₁⟩ := hex r hr
  let A : Set X := {x | ∃ r' ≤ r, (H x).Val r' tt}
  have hA : A.Nonempty := ⟨x₁, r₁, hr₁, hx₁⟩
  obtain ⟨r', hr', hx⟩ := wellFounded_lt.min_mem A hA
  exact ⟨r', hr', _, hx, fun y r'' hr'' (hlt : y < _) r₃ hr₃ hy =>
    wellFounded_lt.not_lt_min A (x := y) ⟨r₃, hr₃.trans (hr''.trans hr'), hy⟩ hlt⟩

/-- There remain as many subsets of `L` as there were. -/
theorem frc_rowsF {K L : Type u} (h : #K ≤ 2 ^ #L) (p : P) : Frc p (rowsF _ K L) := by
  classical
  rw [← mk_set] at h
  obtain ⟨e⟩ := h
  refine forced_exF_of (fun z : K × L => check P (⟨decide (z.2 ∈ e z.1)⟩ : Bit.{u})) fun y y' q _ (hne : y ≠ y') => ?_
  obtain ⟨x, hx⟩ : ∃ x, ¬ (x ∈ e y ↔ x ∈ e y') := by
    by_contra hcon
    push Not at hcon
    exact hne (e.injective (Set.ext hcon))
  refine forced_ex_of x (forced_ex_of (⟨decide (x ∈ e y)⟩ : Bit.{u}) ⟨check_val.2 rfl, fun r _ hr => hx ?_⟩)
  have h1 := check_val.1 hr
  simp only [ULift.up_inj, decide_eq_decide] at h1
  exact h1.symm

/-- There is a function on pairs with given values. -/
theorem exists_pair_fun {L T : Type u} [LinearOrder L] (g : L → L → T) (t₀ : T) : ∃ f : Finset L → T, ∀ x y, x < y → f {x, y} = g x y := by
  classical
  refine ⟨fun s => if h : ∃ p : L × L, p.1 < p.2 ∧ s = {p.1, p.2} then g h.choose.1 h.choose.2 else t₀, fun x y hxy => ?_⟩
  have hex : ∃ p : L × L, p.1 < p.2 ∧ ({x, y} : Finset L) = {p.1, p.2} := ⟨(x, y), hxy, rfl⟩
  have h2 : ∀ p : L × L, p.1 < p.2 → ({x, y} : Finset L) = {p.1, p.2} → p.1 = x ∧ p.2 = y := by
    rintro ⟨a, b⟩ hab h
    have ha : a ∈ ({x, y} : Finset L) := h ▸ Finset.mem_insert_self a _
    have hb : b ∈ ({x, y} : Finset L) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    change a < b at hab
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd hab (lt_irrefl _)
    · exact ⟨rfl, rfl⟩
    · exact absurd hab hxy.asymm
    · exact absurd hab (lt_irrefl _)
  simp only [dite_eq_left hex]
  obtain ⟨h3, h4⟩ := h2 _ hex.choose_spec.1 hex.choose_spec.2
  rw [h3, h4]

variable {K L I : Type u} [LinearOrder K] [LinearOrder L] [WellFoundedLT L] [LinearOrder I] [WellFoundedLT I] {C : CoherentSeq L I}

omit [LinearOrder K] [WellFoundedLT I] in
/-- For every `b` there are densely many conditions `p'` with a `d` such that, for an arbitrary set `X` with at least `|d|` elements that is known to `p'`, no name for
a function from `Iio b` covers `X`. Here `X` is given by an injection `e` of `Iio d`. -/
theorem exists_uncovered [Nonempty I] (hω : ℵ₀ < #L) (b : L) (p : C.Cnd ⊤) : ∃ p' ≤ p, ∃ d : L, ∀ {X : Type u} (e : Iio d ↪ X) (g : {x // x < b} → PName (C.Cnd ⊤) X),
    ∀ q ≤ p', ∃ r ≤ q, ∃ x ∈ range e, ∀ j, ∀ r' ≤ r, ¬ (g j).Val r' x := by
  classical
  obtain ⟨p', hp', d, hd, h⟩ := CoherentSeq.limit_cardinal (C := C) hω b p
  have hne : Nonempty (Iio d) := mk_ne_zero_iff.1 (bot_le.trans_lt hd).ne'
  refine ⟨p', hp', d, fun {X} e g q hq => ?_⟩
  obtain ⟨r, hr, s, hs⟩ := h (fun j => (g j).map (Function.invFun e)) q hq
  refine ⟨r, hr, e s, ⟨s, rfl⟩, fun j r' hr' hv => ?_⟩
  obtain ⟨r'', hr'', hf⟩ := exists_forces hv
  exact hs j r'' (hr''.trans hr') ⟨e s, hf, Function.leftInverse_invFun e.injective s⟩

omit [WellFoundedLT I] in
/-- `lam` remains a cardinal: there is no function from an initial segment onto `L`. -/
theorem frc_smallF [Nonempty I] (hω : ℵ₀ < #L) (p : C.Cnd ⊤) : Frc p (smallF _ L) := by
  intro b g q _
  obtain ⟨p', hp', d, h⟩ := exists_uncovered (C := C) hω b q
  obtain ⟨r, hr, x, -, hx⟩ := h (Function.Embedding.subtype (· ∈ Iio d)) g p' le_rfl
  exact ⟨r, hr.trans hp', x, fun j r' hr' hv => hx j r' hr' hv⟩

omit [WellFoundedLT I] in
/-- **The positive relation.** This is the evaluation of the theorem `main_V` for an arbitrary name of a colouring. -/
theorem frc_posF [Nonempty I] (hω : ℵ₀ < #L) (hC : ∀ (c : Finset K → PName (C.Cnd ⊤) Colour.{u}) (p₀ : C.Cnd ⊤), ∃ p ≤ p₀, Forces (L := L) c none p)
    (p : C.Cnd ⊤) : Frc p (posF _ K L) := by
  classical
  intro c q _
  obtain ⟨r, hr, ⟨n, hn, s, hs, h⟩ | ⟨y, H, hmono, -, hhom, hlarge⟩⟩ := hC c q
  · exact ⟨r, hr, Or.inl (forced_ex_of n ⟨hn, forced_ex_of s ⟨hs, fun t r' hr' ht => (h t ht.1 ht.2).mono hr'⟩⟩)⟩
  · refine ⟨r, hr, Or.inr (forced_exF_of (fun x => ofPred (fun q => x ∈ H q) fun h hx => hmono _ _ h hx) ⟨?_, ?_⟩)⟩
    · intro t r₁ hr₁ (ht : t.card = 3) r₂ hr₂ hx
      refine PName.val_of_dense_val fun r₃ hr₃ => ?_
      have hfin : ∀ s : Finset K, s ⊆ t → ∃ r₄ ≤ r₃, ∀ x ∈ s, x ∈ H r₄ := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact fun _ => ⟨r₃, le_rfl, by simp⟩
        | insert x s hxs ih =>
          intro hst
          obtain ⟨r₄, hr₄, h4⟩ := ih fun z hz => hst (Finset.mem_insert_of_mem hz)
          have hv : (ofPred (fun q => x ∈ H q) fun h hx => hmono _ _ h hx).Val r₂ tt := hx x r₂ le_rfl (hst (Finset.mem_insert_self x s))
          obtain ⟨r₅, hr₅, h5⟩ := ofPred_val.1 hv r₄ (hr₄.trans hr₃)
          refine ⟨r₅, hr₅.trans hr₄, fun z hz => ?_⟩
          rcases Finset.mem_insert.1 hz with rfl | hz
          · exact h5
          · exact hmono _ _ hr₅ (h4 z hz)
      obtain ⟨r₄, hr₄, h4⟩ := hfin t subset_rfl
      exact ⟨r₄, hr₄, hhom r₄ (hr₄.trans (hr₃.trans (hr₂.trans hr₁))) t (fun x hx => Or.inr (h4 x hx)) ht⟩
    · intro b g r₁ hr₁
      obtain ⟨r₂, hr₂, d, h⟩ := exists_uncovered (C := C) hω b r₁
      obtain ⟨r₃, hr₃, hd⟩ := hlarge r₂ (hr₂.trans hr₁) d
      obtain ⟨e⟩ := hd
      obtain ⟨r₄, hr₄, x, ⟨z, rfl⟩, hx⟩ := h (e.trans (Function.Embedding.subtype _)) g r₃ hr₃
      exact ⟨r₄, hr₄.trans (hr₃.trans hr₂), _, ofPred_val_of (hmono _ _ hr₄ (e z).2), fun j r' hr' hv => hx j r' hr' hv⟩

/-- **The negative relation.** The points `c_i`, `i ∈ I`, of the generic club divide `L` into blocks, and `|I| = mu⁺`. A pair of points in different blocks has the colour that the
colouring of `exists_pair_coloring` gives to the blocks. The set of the blocks that a homogeneous set meets has a name that is a sequence of `|I|` names of truth values;
by `dense_decide` this set belongs to the ground model. -/
theorem frc_negF {μ : Cardinal.{u}} (hμ : ℵ₀ < μ) (hcof : μ.ord.cof = ℵ₀) (h2 : 2 ^ μ = Order.succ μ) (hI : #I = Order.succ μ) (hIi : ∀ i : I, #(Iio i) < #I)
    (p : C.Cnd ⊤) : Frc p (negF _ L) := by
  classical
  have hI0 : ℵ₀ < #I := hI ▸ hμ.trans (Order.lt_succ μ)
  have hIr : (#I).IsRegular := hI ▸ isRegular_succ hμ.le
  have : Nonempty I := mk_ne_zero_iff.1 (aleph0_pos.trans hI0).ne'
  obtain ⟨pt, hmono, hlt, hlevel, hunb⟩ := CoherentSeq.exists_club (C := C) hI0 hIi
  obtain ⟨e, he1, he2⟩ := exists_pair_coloring hμ.le (hcof ▸ hμ) h2 hI hIi (J := ULift.{u} ℕ) (by simp [hcof])
  -- the name of the block of `x`
  let v : L → PName (C.Cnd ⊤) I := fun x =>
    { forces := fun p i => ∃ a, pt p a i ∧ x < a ∧ ∀ i' < i, ∀ q ≤ p, ∀ a', pt q a' i' → a' ≤ x
      mono := fun h ⟨a, h1, h2, h3⟩ => ⟨a, hmono _ _ _ _ h h1, h2, fun i' hi' q hq => h3 i' hi' q (hq.trans h)⟩
      func := by
        rintro p i i' ⟨a, h1, h2, h3⟩ ⟨a', h1', h2', h3'⟩
        rcases lt_trichotomy i i' with h | h | h
        · exact absurd (h3' i h p le_rfl a h1) (not_le.2 h2)
        · exact h
        · exact absurd (h3 i' h p le_rfl a' h1') (not_le.2 h2')
      dense := by
        intro p
        let A : Set I := {i | ∃ q ≤ p, ∃ a, pt q a i ∧ x < a}
        have hA : A.Nonempty := by
          obtain ⟨q, hq, a, i, h1, h2⟩ := hunb p x
          exact ⟨i, q, hq, a, h1, h2⟩
        obtain ⟨q, hq, a, h1, h2⟩ := wellFounded_lt.min_mem A hA
        refine ⟨q, hq, _, a, h1, h2, fun i' hi' q' hq' a' h' => not_lt.1 fun hxa => ?_⟩
        exact wellFounded_lt.not_lt_min A (x := i') ⟨q', hq'.trans hq, a', h', hxa⟩ hi' }
  -- it is monotone
  have hvm : ∀ {q : C.Cnd ⊤} {x y : L} {i i' : I}, x < y → (v x).forces q i → (v y).forces q i' → i ≤ i' := by
    rintro q x y i i' hxy ⟨a, h1, h2, h3⟩ ⟨a', h1', h2', h3'⟩
    exact not_lt.1 fun h => absurd (h3 i' h q le_rfl a' h1') (not_le.2 (hxy.trans h2'))
  obtain ⟨f, hf⟩ := exists_pair_fun (fun x y => ((v x).pair (v y)).map fun z : I × I => if z.1 < z.2 then e z.1 z.2 else none) (check (C.Cnd ⊤) (none : Colour.{u}))
  have hff : ∀ {q : C.Cnd ⊤} {x y : L} {i i' : I}, x < y → (v x).forces q i → (v y).forces q i' → (f {x, y}).forces q (if i < i' then e i i' else none) := by
    intro q x y i i' hxy hx hy
    rw [hf x y hxy]
    exact ⟨(i, i'), ⟨hx, hy⟩, rfl⟩
  refine forced_exF_of f ⟨?_, ?_⟩
  · -- there is no triangle
    rintro n q _ (hn : n ≠ none) x y z q₁ hq₁ ⟨hxy, hyz⟩ q₂ hq₂ ⟨h1, h2, h3⟩
    obtain ⟨r₁, hr₁, i, hi⟩ := (v x).dense q₂
    obtain ⟨r₂, hr₂, i', hi'⟩ := (v y).dense r₁
    obtain ⟨r₃, hr₃, i'', hi''⟩ := (v z).dense r₂
    have hi := (v x).mono (hr₃.trans hr₂) hi
    have hi' := (v y).mono hr₃ hi'
    have hr : r₃ ≤ q₂ := hr₃.trans (hr₂.trans hr₁)
    have h1 := h1 _ hr _ (hff hxy hi hi')
    have h2 := h2 _ hr _ (hff (hxy.trans hyz) hi hi'')
    have h3 := h3 _ hr _ (hff hyz hi' hi'')
    split_ifs at h1 with ha
    · split_ifs at h2 with hb
      · split_ifs at h3 with hc
        · obtain ⟨m, rfl⟩ := Option.ne_none_iff_exists'.1 hn
          exact he1 i i' i'' ha hc m ⟨h1, h2, h3⟩
        · exact hn h3.symm
      · exact hn h2.symm
    · exact hn h1.symm
  · -- a homogeneous set is covered by a function on an initial segment
    intro H q _ hhom q₁ hq₁
    -- the names of the truth values of `i ∈ v[H]`
    let A : I → C.Cnd ⊤ → Prop := fun i r => ∃ x, (H x).Val r tt ∧ (v x).forces r i
    have hA : ∀ (i : I) (r r' : C.Cnd ⊤), r' ≤ r → A i r → A i r' := by
      rintro i r r' h ⟨x, h1, h2⟩
      exact ⟨x, h1.mono h, (v x).mono h h2⟩
    let χ : I → PName (C.Cnd ⊤) Bit.{u} := fun i => ofPred (A i) fun h hp => hA i _ _ h hp
    obtain ⟨r, hr, hdec⟩ := CoherentSeq.dense_decide (C := C) (S := Bit.{u}) ((lt_aleph0_of_finite _).le.trans (hI0.le.trans (cantor _).le)) ⊤ χ q₁
    let T : Set I := {i | (χ i).Val r tt}
    have hT1 : ∀ i r', r' ≤ r → A i r' → i ∈ T := by
      intro i r' hr' h
      obtain ⟨s, hs⟩ := hdec i
      obtain rfl : tt = s := hs r' hr' tt h
      exact hs
    have hT : #T ≤ μ := by
      by_contra hcon
      have hcon : μ < #T := not_le.1 hcon
      obtain ⟨T', hT', hc⟩ := le_mk_iff_exists_subset.1 hcon.le
      obtain ⟨t, ht⟩ := he2 T' hc
      obtain ⟨b, hb, htb⟩ : ∃ b ∈ T, t < b := by
        by_contra! h
        have h3 : #T ≤ #(Iic t) := mk_le_mk_of_subset h
        have h4 : #(Iic t) < #I := by
          rw [← Iio_insert]
          exact mk_insert_le.trans_lt (add_lt_of_lt hI0.le (hIi t) (one_lt_aleph0.trans hI0))
        rw [hI] at h4
        exact absurd (h3.trans (Order.lt_succ_iff.1 h4)) (not_le.2 hcon)
      obtain ⟨a, ha, hab, hne⟩ := ht b htb
      obtain ⟨r₁, hr₁, y, hy, hyb⟩ := ofPred_val.1 hb r le_rfl
      obtain ⟨r₂, hr₂, x, hx, hxa⟩ := ofPred_val.1 (hT' ha) r₁ hr₁
      have hyb := (v y).mono hr₂ hyb
      have hxy : x < y := by
        rcases lt_trichotomy x y with h | rfl | h
        · exact h
        · exact absurd ((v x).func hxa hyb) hab.ne
        · exact absurd (hvm h hyb hxa) (not_le.2 hab)
      have hr₂q : r₂ ≤ q₁ := hr₂.trans (hr₁.trans hr)
      have h3 : (f {x, y}).Val r₂ none := hhom x y r₂ (hr₂q.trans hq₁) hxy r₂ le_rfl hx r₂ le_rfl (hy.mono hr₂)
      have h4 := h3 r₂ le_rfl _ (hff hxy hxa hyb)
      rw [ite_eq_left hab] at h4
      exact hne h4
    obtain ⟨i₀, hi₀⟩ := Frames.exists_bound hIr hIi (hT.trans_lt (hI ▸ Order.lt_succ μ)) (fun i : T => (i : I))
    obtain ⟨r₁, hr₁, a, ha⟩ := hlevel r i₀
    refine ⟨r₁, hr₁.trans hr, a, forced_exF_of (fun j => check _ j.1) fun x r₂ hr₂ hx => ?_⟩
    obtain ⟨r₃, hr₃, i, hi⟩ := (v x).dense r₂
    have hiT : i ∈ T := hT1 i r₃ (hr₃.trans (hr₂.trans hr₁)) ⟨x, PName.Val.mono hx hr₃, hi⟩
    obtain ⟨a', h1, h3, -⟩ := hi
    have hxa : x < a := h3.trans ((hlt _ _ _ _ _ h1 (hmono _ _ _ _ (hr₃.trans hr₂) ha)).2 (hi₀ ⟨i, hiT⟩))
    exact forced_ex_of ⟨x, hxa⟩ (check_val.2 rfl)

/-- **Applied in `V`.** Let `ℵ₀ < #L` and `#K ≤ 2 ^ #L`, let `ℵ₀ < μ`, `cf μ = ω` and `2 ^ μ = μ⁺`, and let the length `I` of `C` have size `μ⁺` and smaller initial segments. If Magidor's
forcing for `C` satisfies the positive relation in the form `hC`, then every condition forces `PhiW K L`. -/
theorem forced_PhiW (hω : ℵ₀ < #L) {μ : Cardinal.{u}} (hμ : ℵ₀ < μ) (hcof : μ.ord.cof = ℵ₀) (h2 : 2 ^ μ = Order.succ μ) (hI : #I = Order.succ μ)
    (hIi : ∀ i : I, #(Iio i) < #I) (hKL : #K ≤ 2 ^ #L)
    (hC : ∀ (c : Finset K → PName (C.Cnd ⊤) Colour.{u}) (p₀ : C.Cnd ⊤), ∃ p ≤ p₀, Forces (L := L) c none p) : (PhiW K L).Forced (C.Cnd ⊤) := by
  intro p
  have : Nonempty I := mk_ne_zero_iff.1 (hI ▸ (aleph0_pos.trans (hμ.trans (Order.lt_succ μ))).ne')
  have : Infinite L := infinite_iff.2 hω.le
  exact ⟨frc_infF p, frc_wfF p, frc_smallF hω p, frc_negF hμ hcof h2 hI hIi p, frc_posF hω hC p, frc_rowsF hKL p⟩

end forced
end Erdos1167
