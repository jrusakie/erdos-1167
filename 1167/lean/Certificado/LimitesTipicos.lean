import Certificado.SoportesTipicos

/-! Simultaneous limits over a single fine measure.
The palette can depend on the parameter and on both fixed vertices. -/
namespace Puente.Points
open StdTypes Tuples Cohen Filter
noncomputable section
variable {M W B : Type} [SetModel M] [Cod M W] [Small M W] [Cod M B] [Small M B]
  {k : Ic M} {p : Window k W} {A : Aim k W} {G : Values k W B}

def Few (G : Values k W B) := ∀ y z i, num M (fun c => ∃ w, G (y,z,w,i) = c) < k

theorem limits {D : Filter (Bag k W)} (u : Ultra k D)
    (f : Fn M (W × Bag k W) W) (g : Few G) :
    ∃ L : Limits k W B, ∀ y z i, ∀ᶠ s in D, G (y,z,f (y,s),i) = L (y,z,i) := by
  let R (x : W × W × k.V) (b : B) :=
    ∀ᶠ s in D, G (x.1,x.2.1,f (x.1,s),x.2.2) = b
  have d : Df M (fun z : (W × W × k.V) × B => R z.1 z.2) := by
    unfold R
    apply u.eventually
    fun_prop
  obtain ⟨L,dl,h⟩ := choice d (by
    rintro ⟨y,z,i⟩
    obtain ⟨b,_,h⟩ := u.some (by fun_prop) (g y z i)
      (p := fun b s => G (y,z,f (y,s),i) = b) (by fun_prop)
      (Eventually.of_forall fun s => ⟨_,⟨f (y,s),rfl⟩,rfl⟩)
    exact ⟨b,h⟩)
  exact ⟨⟨L,dl⟩,fun y z i => h (y,z,i)⟩

variable [LinearOrder W] [IWO M W]

theorem Window.Ready.extend (h : p.Ready A) (a : k.Inacc)
    (v : Supports k (W × k.V)) (g : Few G) :
    ∃ L : Limits k W B, (∀ y z i, ∃ w, G (y,z,w,i) = L (y,z,i)) ∧ p.Ready (Extend A G L) := by
  obtain ⟨D,u⟩ := v
  have := u.ne
  obtain ⟨f,hf⟩ := h.choose a
  obtain ⟨L,m⟩ := limits u.toUltra f g
  refine ⟨L,?_,?_⟩
  · intro y z i
    obtain ⟨s,t⟩ := (m y z i).exists
    exact ⟨f (y,s),t⟩
  intro y Z r b I s
  have vz := u.shrink Z.df r.2.2.2 (fun z t => t (z,b)) (by fun_prop)
    (fun z _ => u.fine (z,b))
  have vi := u.shrink I.df s (fun i t => t (y,i)) (by fun_prop)
    (fun i _ => u.fine (y,i))
  have sm := num_add a Z.df r.2.2.2 y
  have vl := u.shrink (by fun_prop) sm
    (fun z t => ∀ i, I i → G (y,z,f (y,t),i) = L (y,z,i)) (by fun_prop)
    (fun z _ => u.shrink I.df s (fun i t => G (y,z,f (y,t),i) = L (y,z,i))
      (by fun_prop) (fun i _ => m y z i))
  obtain ⟨t,l,j,r1,r2,r3⟩ := (u.small.and ((u.fine (y,b)).and (vz.and (vi.and vl)))).exists
  have q := hf y t r.1 l
  have zt : ∀ z, Z z → vertices p t y z :=
    fun z c => ⟨r.2.1 z c,fun e => r.2.2.1 (e ▸ c),b,r1 z c⟩
  refine ⟨f (y,t),(q b ⟨y,j⟩).1.shrink zt,?_⟩
  intro z d i e
  exact ⟨(q i ⟨y,r2 i e⟩).2 z (d.imp_right (zt z)),r3 z d i e⟩

end
end Puente.Points
