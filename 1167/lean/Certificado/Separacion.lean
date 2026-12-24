import Certificado.Cofinal

/-!
Definable spaced sequences. Stages are chosen by a single internal
function of the earlier sequence. No use of arbitrary external
transfinite recursion is made to define the resulting sequence.
-/
namespace Puente
open StdTypes Set
noncomputable section
variable {M A B Z : Type} [SetModel M] [Cod M A] [Cod M B] [Cod M Z]

@[fun_prop] theorem Df.mx [LinearOrder A] {f g : Z → A} (df : Df M f) (dg : Df M g)
    (dl : Df M (fun z => f z ≤ g z)) : Df M (fun z => max (f z) (g z)) := by
  simp only [max_def]
  fun_prop

@[fun_prop] theorem Df.mn [LinearOrder A] {f g : Z → A} (df : Df M f) (dg : Df M g)
    (dl : Df M (fun z => f z ≤ g z)) : Df M (fun z => min (f z) (g z)) := by
  simp only [min_def]
  fun_prop

namespace Ic
variable {k : Ic M}

theorem spaced [Small M A] [LinearOrder A] [IWO M A] (hi : omega M ≤ k)
    (hs : ∀ a : A, num M (fun b => b < a) < k.cf)
    {t : A → k.V} (dt : Df M t) {s : k.V → k.V} (ds : Df M s) :
    ∃ f : A → k.V, Df M f ∧ StrictMono f ∧ (∀ a, t a ≤ f a) ∧
      ∀ a b, a < b → s (f a) < f b := by
  let R (p : A × Fn M A k.V) (y : k.V) :=
    t p.1 ≤ y ∧ ∀ x, x < p.1 → p.2 x < y ∧ s (p.2 x) < y
  have ex (p : A × Fn M A k.V) : ∃ y, R p y := by
    obtain ⟨b,hb⟩ := cf_bdd_on (p := fun x => x < p.1) (by fun_prop) (hs p.1) (f := p.2) p.2.df
    obtain ⟨c,hc⟩ := cf_bdd_on (p := fun x => x < p.1) (by fun_prop) (hs p.1)
      (f := fun x => s (p.2 x)) (by fun_prop)
    exact ⟨max (t p.1) (max b c),le_max_left _ _,fun x hx =>
      ⟨(hb x hx).trans_le ((le_max_left _ _).trans (le_max_right _ _)),
        (hc x hx).trans_le ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  obtain ⟨H,dH,hH⟩ := choice (M := M) (R := R) (by unfold R; fun_prop) ex
  let b := (k.V_pos hi).some
  obtain ⟨f,df,hf⟩ := (IWO.wo (M := M) (α := A)).rec_ex b (H := fun a g => H (a,g)) (by fun_prop)
  have fseq (a : A) : t a ≤ f a ∧ ∀ x, x < a → f x < f a ∧ s (f x) < f a := by
    obtain ⟨d,e⟩ := hf a
    have hr := hH (a,⟨cut (· < ·) b a f,d⟩)
    rw [e]
    refine ⟨hr.1,fun x hx => ?_⟩
    have r := hr.2 x hx
    dsimp only at r
    rwa [show cut (· < ·) b a f x = f x by simp [cut,hx]] at r
  exact ⟨f,df,fun x y l => ((fseq y).2 x l).1,fun x => (fseq x).1,
    fun x y l => ((fseq y).2 x l).2⟩

theorem scale [StableOmega M] (hi : omega M ≤ k) :
    ∃ f : k.cf.V → k.V, Df M f ∧ StrictMono f ∧ ∀ x, ∃ i, x ≤ f i := by
  obtain ⟨t,dt,h⟩ := cofinal_map hi
  obtain ⟨f,df,hf,h',_⟩ := spaced hi (fun a => V_lt a) dt (s := fun x => x) (by fun_prop)
  exact ⟨f,df,hf,fun x => (h x).imp fun i l => l.trans (h' i)⟩

theorem regular_cf [StableOmega M] (hi : omega M ≤ k) : k.cf.Regular := by
  refine ⟨cf_inf hi,le_antisymm (cf_le _) (le_of_not_gt fun h => ?_)⟩
  obtain ⟨f,df,g,hf⟩ := scale hi
  obtain ⟨p,hp,e⟩ := cof_set k.cf
  obtain ⟨b,hb⟩ := cf_bdd_on p.df (e.trans_lt h) df
  obtain ⟨i,l⟩ := hf b
  obtain ⟨j,hj,hij⟩ := hp i
  exact not_lt_of_ge (l.trans (g.monotone hij)) (hb j hj)

theorem Regular.spaced (h : k.Regular) {s : k.V → k.V} (ds : Df M s) :
    ∃ f : k.V → k.V, Df M f ∧ StrictMono f ∧ ∀ a b, a < b → s (f a) < f b := by
  obtain ⟨f,df,hf,_,h'⟩ := Ic.spaced (A := k.V) h.inf (fun a => (V_lt a).trans_eq h.eq.symm)
    (t := fun x => x) (by fun_prop) ds
  exact ⟨f,df,hf,h'⟩

end Ic
end
end Puente
