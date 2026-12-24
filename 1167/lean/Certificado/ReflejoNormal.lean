import Certificado.ReflejoMedida

/-! Reflection of diagonal intersections, including variable sections. -/
namespace Puente.Mag.Space
open Filter
noncomputable section
variable {M : Type} [SetModel M] {k χ : Ic M} (t : Space k)

theorem normal :
    ∀ᶠ s in t.D, ∀ B : Fn M (Point k) (Sub k),
      (∀ b, b < t.z s → t.trace s (B b)) →
      Likes (t.trace s) (fun y => ∀ b, b < y → B b y) := by
  have : Nonempty (Fn M (Point k) (Sub k)) :=
    ⟨⟨fun _ => ⟨fun _ => False,by fun_prop⟩,by apply Df.lam; fun_prop⟩⟩
  refine t.each (by fun_prop) fun B d => ?_
  by_cases h : ∀ b, b < cap k → ∀ᶠ u in t.D, ∀ᶠ r in t.D, B r b (t.z u)
  · have l := t.diag (fun b u => ∀ᶠ r in t.D, B r b (t.z u)) (by fun_prop) h
    filter_upwards [t.transfer (p := fun s y => ∀ b, b < y → B s b y) (by fun_prop)] with s g _
    refine g.mpr (l.mono fun u e => ?_)
    exact t.u.shrink (by fun_prop) ((width_size _).trans_lt (width_lt (t.lt u)))
      (fun b r => B r b (t.z u)) (by fun_prop) e
  obtain ⟨b,hb⟩ := not_forall.mp h
  obtain ⟨l,e⟩ := not_imp.mp hb
  filter_upwards [t.tail _ l,t.transfer_fn (F := fun s => B s b) (by fun_prop)] with s m w g
  exact (e (w.mp (g _ m))).elim

theorem nm (a : k.Inacc) (l : χ.exp < k) : ∀ᶠ s in t.D, NM χ (t.z s) (t.trace s) := by
  have s := t.diag (fun b u => (width b).exp < width (t.z u)) (by fun_prop)
    (fun b m => t.high a _ (a.limit _ (width_lt m)))
  have u := t.diag (fun b s => Likes (t.trace s) (fun y => b < y)) (by fun_prop) (by
    intro b m
    filter_upwards [t.transfer_const (p := fun y => b < y) (by fun_prop)] with r h
    exact h.mpr (t.tail _ m))
  filter_upwards [t.valid,t.transfer (p := fun s x => x < t.z s) (by fun_prop),
    u,t.normal,s,t.high a _ l] with r v e b d g w
  exact ⟨v,e.mpr (Eventually.of_forall fun x => t.tail _ (t.lt x)),b,d,g,w⟩

end
end Puente.Mag.Space
