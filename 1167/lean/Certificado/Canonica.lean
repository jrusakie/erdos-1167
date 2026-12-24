import Certificado.Aritmetica

/-!
Ramification for a table of ternary labels. With the diagonal allowed,
one construction also covers binary labels. Targets, trajectories and
the aggregate map of trajectories are internal to the same structure.
-/
namespace Puente.Tree
open StdTypes Set
noncomputable section
variable {M T W Γ : Type} [SetModel M] [Cod M T] [Small M T] [LinearOrder T] [IWO M T]
  [Cod M W] [Small M W] [LinearOrder W] [IWO M W] [Cod M Γ]
  {Z : Type} [Cod M Z]

abbrev Labels (M W Γ : Type) [SetModel M] [Cod M W] [Cod M Γ] := Fn M (W × W × W) Γ

def Fits (f : Labels M W Γ) (y : W) (p : T → W) (t : T) (x : W) :=
  (∀ i, i < t → p i < x) ∧
  ∀ i j, i < t → j < t → f (p i,p j,x) = f (p i,p j,y)

def Rule (f : Labels M W Γ) (y : W) (p : T → W) (t : T) (u : W) :=
  ∀ x, Fits f y p t x → Fits f y p t u ∧ u ≤ x

def Canon (f : Labels M W Γ) (y : W) (p : T → W) := ∀ t, Rule f y p t (p t)

variable {f : Labels M W Γ} {y : W} {p q : T → W} {t : T}

omit [Cod M T] [Small M T] [IWO M T] [Small M W] [IWO M W] in
theorem agrees (h : ∀ i, i < t → p i = q i) (x : W) :
    Fits f y p t x ↔ Fits f y q t x := by
  constructor
  · exact fun ⟨l,r⟩ => ⟨fun i hi => by rw [← h i hi]; exact l i hi,
      fun i j hi hj => by rw [← h i hi,← h j hj]; exact r i j hi hj⟩
  · exact fun ⟨l,r⟩ => ⟨fun i hi => by rw [h i hi]; exact l i hi,
      fun i j hi hj => by rw [h i hi,h j hj]; exact r i j hi hj⟩

theorem exists_canon (M : Type) [SetModel M] {T W Γ : Type} [Cod M T] [Small M T]
    [LinearOrder T] [IWO M T] [Cod M W] [Small M W] [LinearOrder W] [IWO M W]
    [Cod M Γ] (f : Labels M W Γ) (y : W) :
    ∃ p : Fn M T W, Canon f y p := by
  let R (z : T × Fn M T W) (u : W) := Rule f y z.2 z.1 u
  have ex (z : T × Fn M T W) : ∃ u, R z u := by
    by_cases h : ∃ x, Fits f y z.2 z.1 x
    · obtain ⟨u,hu,lu⟩ := IWO.min (M := M) (p := Fits f y z.2 z.1)
        (by unfold Fits; fun_prop) h
      exact ⟨u,fun x hx => ⟨hu,lu x hx⟩⟩
    · exact ⟨y,fun x hx => (h ⟨x,hx⟩).elim⟩
  obtain ⟨g,dg,hg⟩ := choice (M := M) (R := R) (by unfold R Rule Fits; fun_prop) ex
  obtain ⟨p,dp,hp⟩ := (IWO.wo (M := M) (α := T)).rec_ex y
    (H := fun a b => g (a,b)) (by fun_prop)
  refine ⟨⟨p,dp⟩,?_⟩
  change Canon f y p
  intro t x hx
  obtain ⟨d,e⟩ := hp t
  have eq : ∀ i, i < t → cut (· < ·) y t p i = p i := fun i l => by simp [cut,l]
  have h := hg (t,⟨_,d⟩) x ((agrees eq x).mpr hx)
  rw [e]
  exact ⟨(agrees eq _).mp h.1,h.2⟩

theorem forest [Small M Γ] (f : Labels M W Γ) (T : Type) [Cod M T] [Small M T]
    [LinearOrder T] [IWO M T] :
    ∃ g : W → Fn M T W, Df M g ∧ ∀ y, Canon f y (g y) :=
  choice (M := M) (R := fun y (p : Fn M T W) => Canon f y p)
    (by unfold Canon Rule Fits; fun_prop) (exists_canon M f)

section
variable [WellFoundedLT T]
omit [Cod M T] [Small M T] [IWO M T] [Small M W] [IWO M W]

theorem Canon.before (hp : Canon f y p) (e : ∀ i, i < t → p i ≠ y) :
    Fits f y p t (p t) ∧ p t ≤ y := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    refine hp t y ⟨fun i hi => ?_,fun _ _ _ _ => rfl⟩
    exact lt_of_le_of_ne (ih i hi fun j l => e j (l.trans hi)).2 (e i hi)

theorem Canon.long (hp : Canon f y p) (h : ∀ i, p i ≠ y) :
    StrictMono p ∧ ∀ i j t, i < t → j < t → f (p i,p j,p t) = f (p i,p j,y) :=
  ⟨fun i t l => (hp.before (t := t) fun j _ => h j).1.1 i l,
    fun i j t => (hp.before (t := t) fun a _ => h a).1.2 i j⟩

def First (p : T → W) (y : W) (t : T) := p t = y ∧ ∀ i, i < t → p i ≠ y

theorem compare {z : W} (hp : Canon f y p) (hq : Canon f z q) (e : First p y t) (e' : First q z t)
    (v : ∀ i j, i < t → j < t → f (p i,p j,y) = f (q i,q j,z)) :
    ∀ a, a ≤ t → p a ≤ q a ∧ q a ≤ p a := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro la
    have eq (b : T) (l : b < a) : p b = q b :=
      le_antisymm (ih b l (l.le.trans la)).1 (ih b l (l.le.trans la)).2
    have ap := (hp.before (t := a) fun i l => e.2 i (l.trans_le la)).1
    have aq := (hq.before (t := a) fun i l => e'.2 i (l.trans_le la)).1
    refine ⟨(hp a (q a) ⟨fun i hi => (eq i hi).trans_lt (aq.1 _ hi),
      fun i j hi hj => ?_⟩).2,
      (hq a (p a) ⟨fun i hi => (eq i hi).symm.trans_lt (ap.1 _ hi),fun i j hi hj => ?_⟩).2⟩
    · apply Eq.trans _ (v _ _ (hi.trans_le la) (hj.trans_le la)).symm
      rw [eq i hi,eq j hj]
      exact aq.2 _ _ hi hj
    · apply Eq.trans _ (v _ _ (hi.trans_le la) (hj.trans_le la))
      rw [← eq i hi,← eq j hj]
      exact ap.2 _ _ hi hj

end
end
end Puente.Tree
