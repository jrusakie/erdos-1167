import Certificado.Proyeccion

/-! Synchronise a pair of arbitrary upper rows with a *specified*
lower stem. Plain preservation of compatibility would not be enough. -/
namespace Puente
open Filter Trace Prepare
noncomputable section

variable {M A : Type} [SetModel M] [Cod M A] {k : Ic M} {t : Sky k}

theorem Sky.diag₃ (t : Sky k) (p : M → M → M → t.S → Prop)
    (d : Df M (fun z : (M × M × M) × t.S => p z.1.1 z.1.2.1 z.1.2.2 z.2))
    (h : ∀ x, x ε t.Y → ∀ y, y ε t.Y → ∀ z, z ε t.Y → ∀ᶠ s in t.D, p x y z s) :
    ∀ᶠ s in t.D, ∀ x, x ε s.val → ∀ y, y ε s.val → ∀ z, z ε s.val → p x y z s := by
  refine t.diag₂ _ ?_ fun x hx y hy => t.diag _ ?_ (h x hx y hy)
  · refine Df.all (Df.imp (by fun_prop) ?_)
    exact d.comp (f := fun z : ((M × M) × t.S) × M =>
      ((z.1.1.1,z.1.1.2,z.2),z.1.2)) (by fun_prop)
  · exact d.comp (f := fun z : M × t.S => ((x,y,z.1),z.2)) (by fun_prop)

namespace Prepare.Schedule
variable {c : Schedule M} {t : Sky c.k}

def Tops (c : Schedule M) (p q : M) := un (row p c.k) (row q c.k)

@[fun_prop] theorem tops_df {p q : A → M} (dp : Df M p) (dq : Df M q) :
    Df M (fun a => c.Tops (p a) (q a)) := by unfold Tops; fun_prop

theorem take_row {i : c.J} {p R : M} (h : p ε c.L i) :
    row (un p (tag i.val R)) i.val = R := by
  rw [row_un,low_empty h le_rfl,row_tag,empty_un]

structure Sync (s : t.S) (i : c.J) : Prop where
  early : i < c.last
  level : i.val = t.crit s
  lower : ∀ p, p ε c.L i ↔ p ε c.L c.last ∧ p ε s.val
  fixed : ∀ p, p ε c.L i → pi s.val p = p
  onto : pi s.val c.poset = group i
  split : ∀ p, p ε s.val → c.Valid p →
    pre p c.k ε c.L i ∧ pi s.val p = un (pre p c.k) (tag i.val (pi s.val (row p c.k)))
  good : ∀ p, p ε s.val → c.Valid p → ∀ q, q ε s.val → c.Valid q → ∀ z, z ε c.L i →
    Allowed i.val.set (c.L i) (c.W i) z (un (pi s.val (row p c.k)) (pi s.val (row q c.k))) →
    Allowed c.k.set (c.L c.last) (c.W c.last) z (c.Tops p q)

namespace Base
variable (h : Base c t)
include h

theorem row_mem {p : M} (g : c.Valid p) : row p c.k ε t.Y :=
  h.full.subset h.poolTop (g.pass c.last).2.1

theorem split :
    ∀ᶠ s in t.D, ∀ p, p ε s.val → c.Valid p →
      pre p c.k ε s.val ∧ pi s.val p =
        un (pre p c.k) (send (pi s.val (row p c.k)) (pr (pi s.val c.k.set))) := by
  refine t.diag _ (by fun_prop) fun p _ => ?_
  by_cases e : c.Valid p
  · have l := e.below c.last
    filter_upwards [t.fine (t.trans (h.lower _) l),h.full.send_pr h.upper (h.row_mem e),
      show ∀ᶠ s in t.D, pi s.val (pre p c.k) = pre p c.k from h.stable _ _ l]
      with s m w y _
    refine ⟨m,?_⟩
    have d : p = un (pre p c.k) (tag c.k (row p c.k)) := e.last.split
    calc
      _ = pi s.val (un (pre p c.k) (tag c.k (row p c.k))) := congrArg _ d
      _ = _ := by rw [Sky.union_eq,y,tag,w]
  · exact Eventually.of_forall fun _ g => (e g).elim

theorem pairs :
    ∀ᶠ s in t.D, ∀ p, p ε s.val → ∀ q, q ε s.val → ∀ z, z ε s.val →
      c.Valid p → c.Valid q →
      Allowed (pi s.val c.k.set) (pi s.val (c.L c.last)) (pi s.val (c.W c.last))
        (pi s.val z) (un (pi s.val (row p c.k)) (pi s.val (row q c.k))) →
      Allowed c.k.set (c.L c.last) (c.W c.last) z (c.Tops p q) := by
  refine t.diag₃ _ (by fun_prop) fun p _ q _ z hz => ?_
  by_cases e : c.Valid p ∧ c.Valid q
  · have u := h.full.join (h.row_mem e.1) (h.row_mem e.2)
    filter_upwards [h.full.allowed_eq h.upper c.high (h.lower _) h.coordinates hz u]
      with s l _ _
    rw [Sky.union_eq] at l
    exact l.mp
  · exact Eventually.of_forall fun _ a b => (e ⟨a,b⟩).elim

theorem sync : ∀ᶠ s in t.D, ∃ i : c.J, Sync (t := t) s i := by
  filter_upwards [h.projected,h.split,h.pairs] with s r l w
  obtain ⟨i,u,v,e,b,y,f,d,g⟩ := r
  refine ⟨i,u,v,b,y,g,fun p a hp => ?_,fun p a hp q m hq z hz h' => ?_⟩
  · obtain ⟨h₁,h₂⟩ := l _ a hp
    rw [← e] at h₂
    exact ⟨(b _).mpr ⟨hp.below c.last,h₁⟩,h₂⟩
  · apply w p a q m z ((b z).mp hz).2 hp hq
    rwa [← e,f,d,y z hz]

end Base
end Prepare.Schedule
end
end Puente
