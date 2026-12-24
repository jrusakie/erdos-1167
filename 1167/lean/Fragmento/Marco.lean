import Fragmento.Reflexion
import Fragmento.Fijas

/-!
For finite reflection the hereditary segment is not closed under
the full powerset operation. An assertion about each individual
subset suffices, and survives the collapse by normality.
-/
namespace Puente.Bounded.Slice
open Erdos1167.Certificate OAI.PartitionConsistency Filter Trace
noncomputable section
variable {M : Type} [SetModel M] {k : Ic M} {t : Sky k} {Y X : M} {n : ℕ}

theorem room_frame (g : t.Room n) : Frame t.Y := ⟨t.trans,g.pair,g.rect,g.subset⟩

theorem individual (g : t.Room n) (hx : X ε t.Y) :
    ∀ᶠ s in t.D, ∀ y, y ε pow (pi s.val X) → y ε pi s.val t.Y := by
  have d : Df M (fun s : t.S => ∀ y, y ε pow (pi s.val X) → y ε pi s.val t.Y) := by fun_prop
  apply (t.decide d).mpr
  intro ew
  have : Nonempty M := ⟨X⟩
  obtain ⟨f,df,hf⟩ := choose_part d.not
    (R := fun s y => y ε pow (pi s.val X) ∧ ¬y ε pi s.val t.Y) (by fun_prop)
    (fun s e => by simpa only [not_forall,exists_prop,not_imp] using e)
  obtain ⟨x,u,r⟩ := t.agree df (ew.mono fun s e => (hf s e).1)
  have p := g.subset hx (mem_pow.mp u)
  have := t.u.ne
  obtain ⟨s,e,m,v⟩ := (ew.and ((t.fine p).and r)).exists
  exact (hf s e).2 (v.symm ▸ into m p)

theorem frame_projected (g : t.Room n) : ∀ᶠ s in t.D, Frame (pi s.val t.Y) := by
  have p : ∀ᶠ s in t.D, ∀ x, x ε pi s.val t.Y → ∀ y, y ε pow x → y ε pi s.val t.Y :=
    t.each (by fun_prop) fun _ hx => individual g hx
  have w : ∀ᶠ s in t.D, ∀ x, x ε pi s.val t.Y → ∀ y, y ε pi s.val t.Y →
      upair x y ε pi s.val t.Y ∧ rectangle x y ε pi s.val t.Y := by
    refine t.each (by fun_prop) fun x hx => t.each (by fun_prop) fun y hy => ?_
    filter_upwards [t.fine hx,t.fine hy,t.fine (g.pair hx hy),t.fine (g.rect hx hy),
      g.rectangles hx hy] with s a b f h m
    rw [← Sky.upair_eq a b,← m]
    exact ⟨into f (g.pair hx hy),into h (g.rect hx hy)⟩
  filter_upwards [p,w] with s l r
  refine ⟨?_,fun a b => (r _ a _ b).1,fun a b => (r _ a _ b).2,
    fun e u => l _ e _ (mem_pow.mpr u)⟩
  intro x y hx hy
  obtain ⟨u,hu,_,rfl⟩ := Trace.mem.mp hx
  obtain ⟨v,hv,m,rfl⟩ := Trace.mem.mp hy
  exact into m (t.trans hu hv)

def One : Formula 2 := Local.oneMeasure 0 1

theorem one_read (K B : El Y) :
    eval (fun x => x ε Y) ![K.val,B.val] One ↔
      ∃ P, Erdos1167.FO.Controls.IsPow (rel Y) P B ∧
        ∃ U, Internal.NormalFine (rel Y) K B P U := by
  have a : Subtype.val ∘ (![K,B] : Fin 2 → El Y) = ![K.val,B.val] := by
    funext j
    fin_cases j <;> rfl
  rw [← a,← interpret]
  exact Local.one_iff _ _ 0 1

theorem Frame.to_one (f : Frame Y) {K B : M} (e : K ε Y) (h : B ε Y)
    (p : pow B ε Y) (q : pow (pow B) ε Y) (s : Supports (Ic.card K) (El B)) :
    eval (fun x => x ε Y) ![K,B] One := by
  obtain ⟨P,a,U,b⟩ := realize_support.mp s
  rw [Reading.pow_iff] at a
  subst P
  have l : U ε Y := f.subset q fun _ z => mem_pow.mpr (b.1.2.1 _ z).1
  refine (one_read ⟨K,e⟩ ⟨B,h⟩).mpr ⟨⟨_,p⟩,f.power.mpr rfl,⟨U,l⟩,?_⟩
  exact f.normal.mpr b

theorem Frame.from_one (f : Frame Y) {K B : M} (e : K ε Y) (h : B ε Y)
    (s : eval (fun x => x ε Y) ![K,B] One) : Supports (Ic.card K) (El B) := by
  obtain ⟨P,a,U,b⟩ := (one_read ⟨K,e⟩ ⟨B,h⟩).mp s
  exact realize_support.mpr ⟨P.val,Reading.pow_iff.mpr (f.power.mp a),U.val,f.normal.mp b⟩

end
end Puente.Bounded.Slice

