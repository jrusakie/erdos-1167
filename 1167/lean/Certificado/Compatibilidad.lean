import Certificado.DobleCohen

/-! Compatibility inside each family and across the two families. -/
namespace Puente.Cohen
open StdTypes Tuples OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M X W : Type} [SetModel M] [Cod M X] [Small M X] [Cod M W] [Small M W]
  [LinearOrder W] {k : Ic M} {D E : Axes k X W} {Z R S P Y : W → Prop}
  (G : GenericFilter (Cohen k X)) {y z v : W}

def place (D : Axes k X W) (x w : W) (i : Task k W) := D (move x w i.1) i.2
def site (D : Axes k X W) (i : Task k W) := D i.1 i.2

theorem internal (p : Pattern R D) (s : ∀ a, Z a → R a) (l : R y)
    (r : ∀ w, Y w → R w ∧ Slot Z y w) (b : k.V) :
    Fixed G Y (Demand (add Z y) b) (place D y) (site D) ∧
    Agree G Y (Demand (add Z y) b) (Demand (add Z y) b) (place D y) (place D y)
      (site D) (site D) := by
  constructor
  · intro j u w h v t e n
    exact congrArg (bit G) (p.constant s (r _ t).1 (r _ h).1 l
      (r _ t).2.symm (r _ h).2.symm u.1 e n)
  intro w h i u j t e
  exact congrArg (bit G) ((p.shift s l (r _ h).1 (r _ h).2 u.1 t.1).mpr e)

structure Layer (D E : Axes k X W) (R S : W → Prop) : Prop where
  old : Pattern R D
  extendsAxes : Extends E D
  intermediate : ∃ P, (∀ a, P a → R a) ∧ Pattern P E ∧ Reserve P S

omit [Small M X] in
theorem Layer.sub (h : Layer D E R S) : ∀ y, S y → R y := by
  obtain ⟨_,s,_,r⟩ := h.intermediate
  exact fun _ l => s _ (r.sub _ l)

omit [Small M X] in
theorem Layer.pattern (h : Layer D E R S) : Pattern S E := by
  obtain ⟨_,_,p,r⟩ := h.intermediate
  intro Z f m
  exact p (S := Z) (f := f) ⟨fun _ h => r.sub _ (m.src _ h),fun _ h => r.sub _ (m.dst _ h),m.mono⟩

theorem Layer.compatible (h : Layer D E R S) (a : k.Inacc)
    (d : Df M Z) (l : num M Z < k) (s : ∀ x, Z x → S x) (m : S y) (n : ¬ Z y)
    (b : k.V) :
    ∃ z, R z ∧ y < z ∧ ∃ c : k.V,
      ∀ v, Gap R y (add Z z) v → Shadow G D y v (add Z z) c →
        ∀ d : k.V, Agree G (Gap S y Z) (Demand (add Z y) b) (Demand (add (add Z y) v) d)
          (place E y) (place D v) (site E) (site D) := by
  obtain ⟨P,r,p,t⟩ := h.intermediate
  obtain ⟨z,g,yz,w⟩ := t.spare y m
  have B := upper_slot n yz (fun x u => w _ (s x u))
  have C : ∀ x, Z x → P x := fun x f => t.sub x (s x f)
  obtain ⟨c,f⟩ := anticipate G a h.old E (by fun_prop) (num_add a d l y)
    (by fun_prop : Df M (add Z z)) (extend_add (fun x u => h.sub x (s x u)) (r z g))
    (h.sub y m) b
  refine ⟨z,r z g,yz,c,?_⟩
  intro v q e d u hu i hi j hj eq
  obtain ⟨x,hx,w1,w2⟩ := mixed h.old p h.extendsAxes r C (t.sub _ m) g B yz
    ⟨t.sub _ hu.1,hu.2⟩ q hi.1 hj.1 eq
  have k := f _ q (fun u => u.elim yz.ne n) e _ _ hi.1 hi.2 _ _ hx w1
  unfold site
  rwa [w2]

end
end Puente.Cohen
