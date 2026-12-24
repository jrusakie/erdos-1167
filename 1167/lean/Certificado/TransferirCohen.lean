import Certificado.Compatibilidad

/-! Simultaneous transfer through one thinning. The new list and the
bound c are fixed before v. The old list d can depend on v. -/
namespace Puente.Cohen
open StdTypes Tuples OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M X W : Type} [SetModel M] [Cod M X] [Small M X] [Cod M W] [Small M W]
  [LinearOrder W] [IWO M W] {k : Ic M} {D E : Axes k X W} {Z R S : W → Prop}
  (G : GenericFilter (Cohen k X)) [g : Fact (Gen M G)] {y z v : W}

omit [IWO M W] in
theorem Gap.both_slots (q : Gap R y (add Z z) v) (n : ¬ Z y)
    {w : W} (h : Gap S y Z w) : Slot (add Z y) v w := by
  have b : Gap R y Z v := ⟨q.1,q.2.1,fun _ e => q.2.2 _ (.inr e)⟩
  exact ((b.slot n).symm.trans (h.slot n)).insert (.inr ⟨q.2.1,h.2.1⟩)

theorem Layer.transfer (h : Layer D E R S) (a : k.Inacc)
    (ds : Df M S) (d : Df M Z) (l : num M Z < k) (s : ∀ x, Z x → S x)
    (m : S y) (n : ¬ Z y) (r : Plenty k S y) (b : k.V) :
    ∃ z, R z ∧ y < z ∧ ∃ c : k.V, ∀ v, Gap R y (add Z z) v →
      Shadow G D y v (add Z z) c → ∀ u : k.V, ∃ w, Gap S y Z w ∧
        Shadow G E y w Z b ∧ Shadow G D v w (add Z y) u := by
  obtain ⟨z,hz,yz,c,F⟩ := h.compatible G a d l s m n b
  refine ⟨z,hz,yz,c,?_⟩
  intro v q t u
  have B := r ⟨Z,d⟩ s l
  obtain ⟨e,g⟩ := internal G h.pattern s m (Y := Gap S y Z)
    (fun _ x => ⟨x.1,x.slot n⟩) b
  obtain ⟨f,j⟩ := internal G h.old (extend_add (fun x z => h.sub x (s x z)) (h.sub y m))
    q.1 (Y := Gap S y Z) (fun _ x => ⟨h.sub _ x.1,q.both_slots n x⟩) u
  have sm := num_add a d l y
  have ss := num_add a (by fun_prop) sm v
  obtain ⟨w,hw,aw,bw⟩ := both G a (by unfold Demand; fun_prop)
    (num_demand a (by fun_prop) sm b) (by unfold Demand; fun_prop)
    (num_demand a (by fun_prop) ss u) (by unfold Gap; fun_prop) B
    (by unfold place; fun_prop) (by unfold site; fun_prop)
    (by unfold place; fun_prop) (by unfold site; fun_prop) e f g j (F v q t u)
  exact ⟨w,hw,fun x i p b => aw (x,i) ⟨p,b⟩,fun x i p b => bw (x,i) ⟨p,b⟩⟩

theorem initial (a : k.Inacc) (p : Pattern R D)
    (ds : Df M R) (d : Df M Z) (l : num M Z < k) (s : ∀ x, Z x → R x)
    (m : R y) (n : ¬ Z y) (r : Plenty k R y) (b : k.V) :
    ∃ w, Gap R y Z w ∧ Shadow G D y w Z b := by
  obtain ⟨f,j⟩ := internal G p s m (Y := Gap R y Z) (fun _ x => ⟨x.1,x.slot n⟩) b
  obtain ⟨w,h,v⟩ := copy_bits G a (by unfold Demand; fun_prop)
    (num_demand a (by fun_prop) (num_add a d l y) b)
    (by unfold Gap; fun_prop) (r ⟨Z,d⟩ s l)
    (by unfold place; fun_prop) (by unfold site; fun_prop) j f
  exact ⟨w,h,fun x i p b => v (x,i) ⟨p,b⟩⟩

end
end Puente.Cohen
