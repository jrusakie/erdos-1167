import Certificado.Paso

/-!
Sorting and reading fixed words by first-order tests on the finite set.
No external list of arbitrary length is passed into a model.
-/
namespace Puente
open StdTypes Set
noncomputable section
variable {M A B Z : Type} [SetModel M] [StableOmega M] [Cod M A] [Cod M B] [Cod M Z]

@[fun_prop] theorem Df.natSucc {n : Z → ℕ} (d : Df M n) :
    Df M (fun z => n z + 1) := by
  change Df M (fun z => Om.succ (numeral M (n z)))
  fun_prop

@[fun_prop] theorem Df.fin_filter [Small M A] {s : Z → Finset A} {p : Z → A → Prop}
    [d : ∀ z, DecidablePred (p z)] (ds : Df M s) (dp : Df M (fun z : Z × A => p z.1 z.2)) :
    Df M (fun z => (s z).filter (p z)) := by
  rw [Df.finite_iff]
  simp only [Finset.mem_filter]
  fun_prop

namespace Dlt

theorem get_consec {A B : Type} (f : A → A → B) (l : List A) (n : ℕ) (b : B) :
    (consec f l)[n]? = some b ↔
      ∃ x y, l[n]? = some x ∧ l[n+1]? = some y ∧ f x y = b := by
  induction n generalizing l with
  | zero =>
    match l with
    | [] => simp
    | [_] => simp
    | _ :: _ :: _ => simp
  | succ n ih =>
    match l with
    | [] => simp
    | [_] => simp
    | x :: y :: l =>
      simp only [consec_cons,List.getElem?_cons_succ]
      exact ih (y :: l)

theorem index_lt {X : Type} [LinearOrder X] {l : List X} (hl : l.Pairwise (· < ·)) {x : X} {n : ℕ}
    (h : l[n]? = some x) : (l.toFinset.filter (· < x)).card = n := by
  induction l generalizing n with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hl
    have na : a ∉ l := fun e => lt_irrefl _ (ha _ e)
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst x
      rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
      intro b hb
      rcases List.mem_cons.mp (List.mem_toFinset.mp hb) with rfl|e
      · exact lt_irrefl _
      · exact not_lt_of_ge (ha b e).le
    | succ n =>
      rw [List.getElem?_cons_succ] at h
      have ltx := ha x (List.mem_iff_getElem?.mpr ⟨n,h⟩)
      rw [List.toFinset_cons,Finset.filter_insert,ite_eq_left ltx,Finset.card_insert_of_notMem,
        ih hl h]
      exact fun he => na (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)

theorem index_sort {X : Type} [LinearOrder X] (s : Finset X) (x : X) (n : ℕ) :
    s.sort[n]? = some x ↔ x ∈ s ∧ (s.filter (· < x)).card = n := by
  constructor
  · intro h
    exact ⟨by simpa using List.mem_iff_getElem?.mpr ⟨n,h⟩,
      by simpa using index_lt (pairwise_sort_lt s) h⟩
  · rintro ⟨hx,rfl⟩
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (show x ∈ s.sort from by simpa)
    have e : (s.filter (· < x)).card = i := by simpa using index_lt (pairwise_sort_lt s) hi
    rwa [e]

def Indexed (M : Type) [SetModel M] [StableOmega M] {Z A : Type} [Cod M Z] [Cod M A]
    (l : Z → List A) := Df M (fun z : Z × ℕ × A => (l z.1)[z.2.1]? = some z.2.2)

variable {l : Z → List A}

theorem Indexed.get (h : Indexed M l) {W : Type} [Cod M W] {z : W → Z} {n : W → ℕ} {a : W → A}
    (dz : Df M z) (dn : Df M n) (da : Df M a) :
    Df M (fun x => (l (z x))[n x]? = some (a x)) :=
  Df.comp h (f := fun x => (z x,n x,a x)) (by fun_prop)

theorem Indexed.sorted [Small M A] [LinearOrder A] [IWO M A] {s : Z → Finset A} (ds : Df M s) :
    Indexed M (fun z => (s z).sort) := by
  unfold Indexed
  simp only [index_sort]
  fun_prop

theorem Indexed.consec {f : A → A → B} (h : Indexed M l) (d : Df M (fun z : A × A => f z.1 z.2)) :
    Indexed M (fun z => Dlt.consec f (l z)) := by
  unfold Indexed
  simp only [get_consec]
  refine Df.ex (p := fun (z : Z × ℕ × B) x => ∃ y, (l z.1)[z.2.1]? = some x ∧
    (l z.1)[z.2.1+1]? = some y ∧ f x y = z.2.2) ?_
  refine Df.ex (p := fun (z : (Z × ℕ × B) × A) y => (l z.1.1)[z.1.2.1]? = some z.2 ∧
    (l z.1.1)[z.1.2.1+1]? = some y ∧ f z.2 y = z.1.2.2) ?_
  let T := ((Z × ℕ × B) × A) × A
  have a := h.get (z := fun q : T => q.1.1.1) (n := fun q => q.1.1.2.1)
    (a := fun q => q.1.2) (by unfold T; fun_prop) (by unfold T; fun_prop) (by unfold T; fun_prop)
  have b := h.get (z := fun q : T => q.1.1.1) (n := fun q => q.1.1.2.1 + 1)
    (a := fun q => q.2) (by unfold T; fun_prop) (by unfold T; fun_prop) (by unfold T; fun_prop)
  exact a.and (b.and ((d.comp (f := fun q : T => (q.1.2,q.2)) (by unfold T; fun_prop)).eq
    (g := fun q => q.1.1.2.2) (by unfold T; fun_prop)))

theorem Indexed.word (h : Indexed M l) (k : List A) : Df M (fun z => k <+: l z) := by
  have iv : Df M (fun i : Fin k.length => i.val) := finite_map _
  have g : Df M (fun i : Fin k.length => k[i.val]) := finite_map _
  have p := h.get (z := fun q : Z × Fin k.length => q.1) (n := fun q => q.2.val)
    (a := fun q => k[q.2.val]) (by fun_prop)
    (iv.comp (f := fun q : Z × Fin k.length => q.2) (by fun_prop))
    (g.comp (f := fun q : Z × Fin k.length => q.2) (by fun_prop))
  refine (Df.all (p := fun z (i : Fin k.length) => (l z)[i.val]? = some k[i.val]) p).congrP ?_
  intro z
  rw [List.prefix_iff_getElem?]
  exact ⟨fun h i => h i.val i.isLt,fun h i hi => h ⟨i,hi⟩⟩

theorem Indexed.finset [Small M A] [DecidableEq A] (h : Indexed M l) :
    Df M (fun z => (l z).toFinset) := by
  rw [Df.finite_iff]
  simp only [List.mem_toFinset,List.mem_iff_getElem?]
  exact Df.ex (p := fun (z : Z × A) i => (l z.1)[i]? = some z.2)
    (h.get (z := fun z : (Z × A) × ℕ => z.1.1) (n := fun z => z.2) (a := fun z => z.1.2)
      (by fun_prop) (by fun_prop) (by fun_prop))

end Dlt
end
end Puente
