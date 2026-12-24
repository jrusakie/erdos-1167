import Certificado.Objetivos

/-! One coded assignment of witnesses to small sets of requests. -/
namespace Puente.Points
open StdTypes Tuples Cohen
noncomputable section
variable {M W : Type} [SetModel M] [Cod M W] [Small M W] [LinearOrder W]
  {k : Ic M} {p : Window k W} {A : Aim k W}

abbrev Bag (k : Ic M) (W : Type) [Cod M W] := Fn M (W × k.V) Prop

def vertices (p : Window k W) (s : Bag k W) (y x : W) :=
  p.R x ∧ x ≠ y ∧ ∃ i, s (x,i)

def indices (s : Bag k W) (i : k.V) := ∃ x, s (x,i)

omit [LinearOrder W] in
theorem vertex_small {s : Bag k W} (l : num M s < k) (p : Window k W) (y : W) :
    num M (vertices p s y) < k := by
  refine (num_range s.df (by unfold vertices; fun_prop) Df.fst' ?_).trans_lt l
  rintro x ⟨_,_,i,h⟩
  exact ⟨(x,i),h,rfl⟩

omit [LinearOrder W] in
theorem index_small {s : Bag k W} (l : num M s < k) : num M (indices s) < k := by
  refine (num_range s.df (by unfold indices; fun_prop) Df.snd' ?_).trans_lt l
  rintro i ⟨x,h⟩
  exact ⟨(x,i),h,rfl⟩

def Meets (p : Window k W) (A : Aim k W) (y : W) (s : Bag k W) (w : W) :=
  p.Y y → num M s < k → ∀ i, indices s i →
    p.Accepts y (vertices p s y) i w ∧
    ∀ z, add (vertices p s y) y z → A (y,z,w,i)

theorem Window.Ready.choose [IWO M W] (a : k.Inacc) (h : p.Ready A) :
    ∃ f : Fn M (W × Bag k W) W, ∀ y s, Meets p A y s (f (y,s)) := by
  have e (y : W) (s : Bag k W) : ∃ w, Meets p A y s w := by
    by_cases v : p.Y y ∧ num M s < k
    · let Z : Fn M W Prop := ⟨vertices p s y,by unfold vertices; fun_prop⟩
      let I : Fn M k.V Prop := ⟨indices s,by unfold indices; fun_prop⟩
      have l : num M I < k := index_small v.2
      obtain ⟨b,hb⟩ := Ic.cf_bdd I.df (l.trans_eq a.eq.symm)
      obtain ⟨w,r,g⟩ := h y Z ⟨v.1,fun _ e => e.1,fun e => e.2.1 rfl,vertex_small v.2 p y⟩ b I l
      exact ⟨w,fun _ _ i u => ⟨⟨r.1,r.2.mono (fun _ x => x) (hb _ u).le⟩,
        fun z q => g z q i u⟩⟩
    exact ⟨y,fun g l => (v ⟨g,l⟩).elim⟩
  obtain ⟨f,df,u⟩ := choice (M := M)
    (R := fun z : W × Bag k W => Meets p A z.1 z.2)
    (by unfold Meets Window.Accepts Window.Close Gap vertices indices; fun_prop)
    (fun z => e _ _)
  exact ⟨⟨f,df⟩,fun y s => u (y,s)⟩

theorem Window.Accepts.shrink {y v : W} {Z U : W → Prop} {b : k.V}
    (h : p.Accepts y Z b v) (s : ∀ x, U x → Z x) :
    p.Accepts y U b v := ⟨⟨h.1.1,h.1.2.1,fun _ l => h.1.2.2 _ (s _ l)⟩,
      h.2.mono s le_rfl⟩

end
end Puente.Points
