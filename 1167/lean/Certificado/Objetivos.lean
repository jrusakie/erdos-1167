import Certificado.TresEtapas

/-! A list of equations which can be maintained when moving a new
point. The third vertex is the candidate and the second is a parameter. -/
namespace Puente.Points
open StdTypes Tuples Cohen
noncomputable section
variable {M W B : Type} [SetModel M] [Cod M W] [Small M W] [Cod M B] [Small M B]
  [LinearOrder W] {k : Ic M}

abbrev Values (k : Ic M) (W B : Type) [Cod M W] [Cod M B] := Fn M (W × W × W × k.V) B
abbrev Limits (k : Ic M) (W B : Type) [Cod M W] [Cod M B] := Fn M (W × W × k.V) B
abbrev Aim (k : Ic M) (W : Type) [Cod M W] := Values k W Prop

def Extend (A : Aim k W) (G : Values k W B) (L : Limits k W B) : Aim k W :=
  ⟨fun x => A x ∧ G x = L (x.1,x.2.1,x.2.2.2),by fun_prop⟩

def Blank (k : Ic M) (W : Type) [Cod M W] : Aim k W :=
  ⟨fun _ => True,by fun_prop⟩

namespace Window
variable {p q : Window k W} {A : Aim k W} {F : Family k W B}

def Ready (p : Window k W) (A : Aim k W) :=
  ∀ y, ∀ Z : Fn M W Prop, p.Request y Z → ∀ b, ∀ I : Fn M k.V Prop, num M I < k →
    ∃ w, p.Accepts y Z b w ∧ ∀ z, add Z y z → ∀ i, I i → A (y,z,w,i)

theorem Starts.ready (h : p.Starts) : p.Ready (Blank k W) := by
  intro y Z r b _ _
  obtain ⟨w,e⟩ := h _ _ r b
  exact ⟨w,e,fun _ _ _ _ => trivial⟩

omit [Small M B] in
theorem Ready.transport [IWO M W] (a : k.Inacc) (h : p.Ready A) (n : p.Next q)
    (g : p.Captures F)
    (stable : ∀ y v w, ∀ Z : Fn M W Prop, Slot (add Z y) v w → ∀ z, add Z y z → ∀ i, A (y,z,v,i) →
      (∀ t, Within (add (add Z y) v) t → F (move v w t,i) = F (t,i)) → A (y,z,w,i)) :
    q.Ready A := by
  intro y Z r b I s
  obtain ⟨z,hz,yz,c,u⟩ := n.transfer y Z r b
  have B : ∀ x, Z x → p.R x := fun x d => p.sub x (n.sub x (r.2.1 x d))
  have C := n.sub y (q.sub y r.1)
  have D := num_add a Z.df r.2.2.2
  obtain ⟨v,f,e⟩ := h y ⟨add Z z,by fun_prop⟩
    ⟨C,extend_add B hz,fun h => h.elim yz.ne r.2.2.1,D z⟩ c I s
  obtain ⟨d,l⟩ := g.uniform a f.1.1 ⟨add Z y,by fun_prop⟩
    (extend_add B (p.sub _ C)) (D y) I s
  obtain ⟨w,m,t⟩ := u v f d
  have sl := f.1.both_slots r.2.2.1 m.1
  have x := l w (p.sub _ (n.sub _ m.1.1)) sl t
  exact ⟨w,m,fun z j i r => stable y v w Z sl z j i (e z (j.imp_right Or.inr) i r)
    (fun t o => x t i o r)⟩

omit [Small M B] in
theorem Ready.realize [IWO M W] (a : k.Inacc) (h : p.Ready A) (g : p.Captures F)
    {y : W} {Z : Fn M W Prop} (r : p.Request y Z) (i : k.V) :
    ∃ w, Gap p.R y Z w ∧ (∀ z, add Z y z → A (y,z,w,i)) ∧
      ∀ t, Within (add Z y) t → F (move y w t,i) = F (t,i) := by
  let I : Fn M k.V Prop := ⟨fun j => j = i,by fun_prop⟩
  have s : num M I < k := (num_single i).trans_lt a.uncountable
  obtain ⟨b,v⟩ := g.uniform a (p.sub _ r.1) Z r.2.1 r.2.2.2 I s
  obtain ⟨w,m,e⟩ := h y Z r b I s
  have d := v w m.1.1 (m.1.slot r.2.2.1) m.2
  exact ⟨w,m.1,fun z u => e z u i rfl,fun t u => d t i u rfl⟩

end Window
end
end Puente.Points
