import Certificado.ReflejoNormal

/-! Reflection of the projection at its own level. -/
namespace Puente.Mag.Space
open Filter
noncomputable section
variable {M : Type} [SetModel M] {k χ : Ic M} (t : Space k)
  {f : Layers k χ} {i j : χ.V}

theorem coherent (r : Ready f) (h : ∀ᶠ s in t.D, (f (t.z s)).1 = i) (l : j < i) :
    ∀ᶠ s in t.D, ∀ X : Sub k, (f (t.z s)).2 j X ↔
      Likes (t.trace s) (fun y => (f y).2 j X) := by
  have : Nonempty (Sub k) := ⟨⟨fun _ => False,by fun_prop⟩⟩
  refine t.each (by fun_prop) fun X d => ?_
  let L : Sub k := ⟨fun x => ∀ᶠ r in t.D, X r x,by fun_prop⟩
  have agree (y : Point k) (v : (f y).1 = i) (Y : Sub k) (w : ∀ b, b < y → (Y b ↔ L b)) :
      ((f y).2 j Y ↔ (f y).2 j L) := by
    have n := ((r y).1 j (l.trans_eq v.symm)).1
    exact (likes_iff _ _).symm.trans ((n.valid.agree Y.df L.df n.lt w).trans (likes_iff _ _))
  have g := t.limit_agree (p := fun s x => X s x) (by fun_prop)
  have link : (∀ᶠ u in t.D, ∀ᶠ s in t.D, (f (t.z u)).2 j (X s)) ↔
      ∀ᶠ u in t.D, (f (t.z u)).2 j L := by
    refine eventually_congr (h.mono fun u v => ?_)
    refine Iff.trans (eventually_congr ?_) eventually_const
    filter_upwards [g,t.tail _ (t.lt u)] with s a b
    exact agree _ v _ (fun x hx => a x (hx.trans b))
  filter_upwards [t.transfer (p := fun s y => (f y).2 j (X s)) (by fun_prop),g,h,
    t.agrees (p := fun s => (f (t.z s)).2 j L) (by fun_prop)] with s u m v e
  exact (agree _ v _ m).trans (e.trans (u.trans link).symm)

theorem level (r : Ready f) (h : ∀ᶠ s in t.D, (f (t.z s)).1 = i) (c : χ < k) :
    ∀ᶠ s in t.D, Level f i (f (t.z s)).2 (t.trace s) := by
  have u := t.u.shrink (by fun_prop) ((Ic.V_lt i).trans c) (fun j s => ∀ X : Sub k,
    (f (t.z s)).2 j X ↔ Likes (t.trace s) (fun y => (f y).2 j X))
    (by fun_prop) (fun _ l => t.coherent r h l)
  filter_upwards [u,t.transfer_const (p := fun x => (f x).1 = i) (by fun_prop)] with s g e
  exact ⟨e.mpr h,g⟩

theorem many (a : k.Inacc) (l : χ.exp < k) (r : Ready f) :
    ∀ᶠ s in t.D, ∃ V, AllLevels f (t.z s) V := by
  have c := (Ic.lt_exp χ).trans l
  obtain ⟨i,h⟩ := t.u.const ((Ic.mk_V _).trans_lt c)
    (f := fun s => (f (t.z s)).1) (by fun_prop)
  filter_upwards [h,t.nm a l,t.level r h c] with s e n g
  apply all_levels
  intro b
  have p := (r _).2 b
  rw [e] at p
  exact p.2 ⟨_,n,g⟩

end
end Puente.Mag.Space
