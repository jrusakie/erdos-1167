import Certificado.Series

/-! Transfer from a singular strong limit to its cofinality (Lemma 1.3b). -/
namespace Puente.Partition
open StdTypes Dlt Set
noncomputable section
variable {M Γ Z : Type} [SetModel M] [Founded M] [Cod M Γ] [Small M Γ]
  {l b : Ic M} {k : Γ → Ic M} {f : Finset l.V → Γ} {t : l.cf.V → Ic M}

open scoped Classical in
def retarget (k : Γ → Ic M) (a : Γ) (b : Ic M) (i : Γ) := if i = a then b else k i

omit [Founded M] [Small M Γ] in
theorem df_retarget (dk : Df M k) (a : Γ) (b : Ic M) :
    Df M (retarget k a b) := by unfold retarget; fun_prop

theorem pairs {W Γ : Type} [DecidableEq W] {Y : Set W} {f : Finset W → Γ} {i : Γ} :
    Hom 2 Y (fun s => f s = i) ↔ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → f {x,y} = i := by
  refine ⟨fun h x hx y hy n => h _ (Finset.card_eq_two.mpr ⟨x,y,n,rfl⟩) ?_,?_⟩
  · simp [insert_subset_iff,hx,hy]
  · intro h s hs sub
    obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp hs
    exact h x (sub (by simp)) y (sub (by simp)) ne

omit [Small M Γ] [Founded M] [Cod M Γ] in
theorem ArrayBlocks.inj {a : Γ} {B : Fn M l.cf.V (Block l)} {r : Fn M l.cf.V l.V}
    (h : ArrayBlocks f a t B r) : Function.Injective r := by
  intro i j e
  rcases lt_trichotomy i j with l|e|l
  · exact ((h.cross i j l _ (h.rep i) _ (h.rep j)).1 e).elim
  · exact e
  · exact ((h.cross j i l _ (h.rep j) _ (h.rep i)).1 e.symm).elim

omit [Small M Γ] [Founded M] [Cod M Γ] in
theorem combine {a : Γ} {B : Fn M l.cf.V (Block l)} {r : Fn M l.cf.V l.V}
    (h : ArrayBlocks f a t B r) (ht : ∀ b < l, ∃ i, ∀ j, i ≤ j → b ≤ t j)
    {Y : Set l.cf.V} (dy : Df M (fun i => i ∈ Y)) (y : l.cf ≤ countIn M Y)
    (hy : Hom 2 Y (fun s => f (s.image r) = a)) :
    ∃ X : Set l.V, Df M (fun x => x ∈ X) ∧ l ≤ countIn M X ∧ Hom 2 X (fun s => f s = a) := by
  let X := {x | ∃ i, i ∈ Y ∧ B i x}
  have dx : Df M (fun x => x ∈ X) := by unfold X; fun_prop
  refine ⟨X,dx,le_of_not_gt (fun l' => ?_),pairs.mpr ?_⟩
  · obtain ⟨i,hi⟩ := ht _ l'
    obtain ⟨j,hj,ij⟩ := Ic.full_cof dy y i
    exact (not_le.mpr ((hi j ij).trans_lt (h.size j)))
      (num_mono (B j).df dx (fun x hx => ⟨j,hj,hx⟩))
  · rintro x ⟨i,hi,hx⟩ z ⟨j,hj,hz⟩ l
    rcases lt_trichotomy i j with lt|rfl|lt
    · rw [(h.cross i j lt _ hx _ hz).2]
      simpa using (pairs (f := fun s => f (s.image r))).mp hy i hi j hj lt.ne
    · rcases lt_or_gt_of_ne l with xz|zx
      · exact h.same i x hx z hz xz
      · rw [Finset.pair_comm]; exact h.same i z hz x hx zx
    · rw [Finset.pair_comm,(h.cross j i lt _ hz _ hx).2]
      simpa using (pairs (f := fun s => f (s.image r))).mp hy j hj i hi lt.ne

theorem transfer_down (ch : CHolds M) (sing : l.Singular) (hc : Ic.mk M Γ < l)
    (a : Γ) (ha : k a ≤ l) (bl : b < l) (top : ∀ i, i ≠ a → k i ≤ b)
    (bad : Fails l 2 k) : Fails l.cf 2 (retarget k a l.cf) := by
  obtain ⟨f,bad⟩ := bad
  let m := max (max b (Ic.omega M)) (Ic.mk M (Fn M l.cf.V Γ))
  have ml : m < l := max_lt (max_lt bl sing.gt)
    (Ic.strong_fn ch sing ((Ic.mk_V _).trans_lt sing.lt) hc)
  obtain ⟨s,ds,ms,hs⟩ := Ic.scale sing.inf
  let t (i : l.cf.V) := max m (Ic.seg (s i))
  have dt : Df M t := by unfold t Ic.seg; fun_prop
  have ht (i : l.cf.V) : Ic.omega M ≤ t i :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have tl (i : l.cf.V) : t i < l := max_lt ml (Ic.V_lt _)
  have tail (c : Ic M) (cl : c < l) : ∃ i, ∀ j, i ≤ j → c ≤ t j := by
    obtain ⟨i,hi⟩ := hs ⟨c.val,cl⟩
    exact ⟨i,fun j ij => (Ic.seg_at cl).ge.trans ((Ic.seg_mono
      (hi.trans (ms.monotone ij))).trans (le_max_right _ _))⟩
  obtain ⟨B,r,h⟩ := rectangles ch sing hc a dt ht tl
    (fun _ => (le_max_right _ _).trans (le_max_left _ _))
    (fun _ i ne => (top i ne).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))) bad
  have df := bad.1
  refine ⟨fun s => f (s.image r),by fun_prop,?_⟩
  intro i Y dy y hy
  by_cases e : i = a
  · subst i
    simp only [retarget,ite_true] at y
    obtain ⟨X,dx,x,hx⟩ := combine h tail dy y hy
    exact bad.2 _ _ dx (ha.trans x) hx
  · simp [retarget,e] at y
    refine bad.2 i _ (df_image dy r.df) (by rw [count_image dy r.df h.inj.injOn]; exact y) (pairs.mpr ?_)
    rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩ l
    have ne : x ≠ z := fun eq => l (congrArg r eq)
    simpa using (pairs (f := fun s => f (s.image r))).mp hy x hx z hz ne

end
end Puente.Partition
