import Certificado.Vectores

/-!
Canonical paths for arbitrary fixed arity. The choices use the internal
least element. The two comparisons are proved by induction over coded
predicates. The construction follows the canonical-sequence method in
the original Erdos1167.ErdosRado, with ordered tuples in place of sets.
-/
namespace Puente.ER
open StdTypes Tuples
noncomputable section
variable {M T W C : Type} [SetModel M]
  [Cod M T] [Small M T] [LinearOrder T] [IWO M T]
  [Cod M W] [Small M W] [LinearOrder W] [IWO M W]
  [Cod M C] [Small M C] {n : ℕ}

abbrev Dye (M W C : Type) [SetModel M] [Cod M W] [Cod M C] (n : ℕ) :=
  Fn M (Fin n → W) C

def paint (f : Dye M W C (n+1)) (p : Fn M T W) (x : W) (a : Fin n → T) :=
  f (Fin.snoc (Tuples.image p a) x)

def prior (a : Fin n → T) (t : T) := ∀ i, read a i < t

def eligible (f : Dye M W C (n+1)) (y : W) (p : Fn M T W) (t : T) (x : W) :=
  (∀ i, i < t → p i < x) ∧ ∀ a, prior a t → paint f p x a = paint f p y a

def rule (f : Dye M W C (n+1)) (y : W) (t : T) (p : Fn M T W) (x : W) :=
  ∀ v, eligible f y p t v → eligible f y p t x ∧ x ≤ v

def path (f : Dye M W C (n+1)) (y : W) (p : Fn M T W) := ∀ i, rule f y i p (p i)

variable {f : Dye M W C (n+1)} {p q : Fn M T W} {t : T} {x y : W}

omit [IWO M T] [Small M W] [IWO M W] [LinearOrder W] [Small M C] in
theorem agree (e : ∀ i, i < t → p i = q i) {a : Fin n → T} (h : prior a t) :
    paint f p x a = paint f q x a := by
  have r : Tuples.image p a = Tuples.image q a := funext fun i => e _ (h i)
  unfold paint
  rw [r]

omit [IWO M T] [Small M W] [IWO M W] [Small M C] in
theorem loc (f : Dye M W C (n+1)) (x y : W) (e : ∀ i, i < t → p i = q i) :
    eligible f y p t x → eligible f y q t x :=
  fun h => ⟨fun i l => (e i l).symm.trans_lt (h.1 _ l),fun a l =>
    (agree e l).symm.trans ((h.2 a l).trans (agree e l))⟩

omit [Small M C] in
theorem forest (f : Dye M W C (n+1)) (T : Type) [Cod M T] [Small M T]
    [LinearOrder T] [IWO M T] :
    ∃ g : W → Fn M T W, Df M g ∧ ∀ x, path f x (g x) := by
  refine choice (M := M) (R := path f) (by unfold path rule eligible prior paint; fun_prop) fun x => ?_
  refine (IWO.wo (M := M) (α := T)).history x (R := rule f x)
    (by unfold rule eligible prior paint; fun_prop) ?_ ?_
  · intro i p q e y g z hz
    have a := g z (loc _ _ _ (fun j l => (e j l).symm) hz)
    exact ⟨loc _ _ _ e a.1,a.2⟩
  intro i p _
  by_cases a : ∃ z, eligible f x p i z
  · obtain ⟨z,h,j⟩ := IWO.min (M := M) (by unfold eligible prior paint; fun_prop) a
    exact ⟨z,fun w u => ⟨h,j w u⟩⟩
  · exact ⟨x,fun z u => (a ⟨z,u⟩).elim⟩

omit [Small M C] in
theorem path.before (v : path f y p) (e : ∀ i, i < t → p i ≠ y) :
    eligible f y p t (p t) ∧ p t ≤ y := by
  refine (IWO.wo (M := M) (α := T)).ind (p := fun j => (∀ i, i < j → p i ≠ y) →
    eligible f y p j (p j) ∧ p j ≤ y) (by unfold eligible prior paint; fun_prop) ?_ t e
  intro j ih d
  exact v j y ⟨fun i l => lt_of_le_of_ne (ih i l (fun a h => d a (h.trans l))).2
    (d i l),fun _ _ => rfl⟩

end
end Puente.ER
