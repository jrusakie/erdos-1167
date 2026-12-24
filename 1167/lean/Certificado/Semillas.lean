import Certificado.Extraccion

/-!
The critical ordinal computed from a seed. Its definition and the
diagonal almost-everywhere calculation work in ill-founded models.
-/
namespace Puente
open Filter
noncomputable section

variable {M A B C : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  [Cod M C] [Small M C] {D : Filter A} {k : Ic M}

namespace Normal
variable {s : A → B → Prop}

theorem restrict (u : Normal k D s) {f : C → B} (df : Df M f) (inj : Function.Injective f) :
    Normal k D (fun a c => s a (f c)) := by
  have ds := u.ds
  refine ⟨u.toUltra,ds.comp (f := fun z : A × C => (z.1,f z.2)) (by fun_prop),
    u.small.mono fun a h => ?_,fun c => u.fine (f c),?_⟩
  · exact (num_inj ((ds.sec a).comp df) (ds.sec a) df (fun _ x => x)
      (fun _ _ _ _ e => inj e)).trans_lt h
  · intro p dp h
    have d := u.diag (fun b a => ∀ c, f c = b → p c a) (by fun_prop) (fun b => by
      by_cases e : ∃ c, f c = b
      · obtain ⟨c,rfl⟩ := e
        exact (h c).mono fun _ hc x hx => inj hx ▸ hc
      · exact Eventually.of_forall fun _ c hc => False.elim (e ⟨c,hc⟩))
    exact d.mono fun _ hh c hc => hh _ hc _ rfl

theorem closed (u : Normal k D s) {f : B → B} (df : Df M f) :
    ∀ᶠ a in D, ∀ b, s a b → s a (f b) :=
  u.diag _ (u.ds.comp (f := fun z : B × A => (z.2,f z.1)) (by fun_prop))
    fun b => u.fine (f b)

theorem initial {t : A → k.V → Prop} (u : Normal k D t) :
    ∀ᶠ a in D, ∀ b, t a b → ∀ c, c < b → t a c := by
  have dt := u.ds
  refine u.diag (fun b a => ∀ c, c < b → t a c) ?_ fun b => ?_
  · have de : Df M (fun z : (k.V × A) × k.V => t z.1.2 z.2) :=
      dt.comp (f := fun z : (k.V × A) × k.V => (z.1.2,z.2)) (by fun_prop)
    exact Df.all (Df.imp (by fun_prop) de)
  exact u.shrink (by fun_prop) (Ic.V_lt b) (fun c a => t a c)
    (dt.comp (f := fun z : k.V × A => (z.2,z.1)) (by fun_prop)) fun c _ => u.fine c

theorem seed {t : A → k.V → Prop} (u : Normal k D t) (h : Ic.omega M ≤ k) :
    ∃ z : A → k.V, Df M z ∧ (∀ᶠ a in D, ∀ x, t a x ↔ x < z a) ∧
      ∀ x, ∀ᶠ a in D, x < z a := by
  have := k.V_pos h
  have dt := u.ds
  have dsmall : Df M (fun a => num M (t a) < k) := (Df.num dt).icLt (Df.const _)
  have ex (a : A) (ha : num M (t a) < k) : ∃ b, ¬t a b ∧ ∀ x, ¬t a x → b ≤ x := by
    refine IWO.min (M := M) (dt.sec a).not ?_
    by_contra! e
    have eq := num_eq (M := M) (p := t a) (q := fun _ => True) (fun x => iff_true_intro (e x))
    rw [eq,num_all,Ic.mk_V] at ha
    exact ha.false
  have edt : Df M (fun z : (A × k.V) × k.V => t z.1.1 z.2) :=
    dt.comp (f := fun z : (A × k.V) × k.V => (z.1.1,z.2)) (by fun_prop)
  obtain ⟨z,dz,hz⟩ := choose_part dsmall (R := fun a b => ¬t a b ∧ ∀ x, ¬t a x → b ≤ x)
    (dt.not.and (Df.all (edt.not.imp (by fun_prop)))) ex
  have eq : ∀ᶠ a in D, ∀ x, t a x ↔ x < z a := by
    filter_upwards [u.initial,u.small] with a init sm x
    obtain ⟨hn,hl⟩ := hz a sm
    constructor
    · intro hx
      exact lt_of_not_ge fun g => hn (g.eq_or_lt.elim (fun e => e.symm ▸ hx)
        (fun l => init _ hx _ l))
    · exact fun l => by_contra fun n => l.not_ge (hl _ n)
  exact ⟨z,dz,eq,fun x => (eq.and (u.fine x)).mono fun _ e => (e.1 x).mp e.2⟩

end Normal

abbrev Seed (M : Type) [SetModel M] (B : Type) [Cod M B] := El (pow (all M B))

def hit (M : Type) [SetModel M] {B : Type} [Cod M B] (a : Seed M B) (b : B) : Prop :=
  (cd b : M) ε a.val

omit [Small M B] in
@[fun_prop] theorem Df.hit {X : Type} [Cod M X] {f : X → Seed M B} {g : X → B}
    (df : Df M f) (dg : Df M g) : Df M (fun x => Puente.hit M (f x) (g x)) := by
  unfold Puente.hit
  fun_prop

theorem Super.on (u : Super k) (B : Type) [Cod M B] [Small M B] :
    ∃ D : Filter (Seed M B), Normal k D (hit M) := by
  obtain ⟨D,s⟩ := u.localMeasure (all M B)
  exact ⟨D,s.restrict (f := fun b : B => (⟨cd b,mem_all b⟩ : El (all M B))) (by fun_prop)
    fun _ _ e => cd_inj.mp (congrArg Subtype.val e)⟩

end
end Puente
