import Certificado.Inferior

/-! Reflection of the actual guarded Cohen stage, including the
quantifiers over all lower conditions and both truth values. -/
namespace Puente
open Filter Trace Prepare
noncomputable section

variable {M A : Type} [SetModel M] {k : Ic M} {t : Sky k} {L W X Y x y z p r R : M}

theorem bit_all {D : Filter A} {P : A → Prop → Prop}
    (h : ∀ b : Prop, ∀ᶠ s in D, P s b) : ∀ᶠ s in D, ∀ b : Prop, P s b := by
  filter_upwards [h True,h False] with a ht hf b
  by_cases e : b
  · rwa [propext (iff_true_intro e)]
  · rwa [propext (iff_false_intro e)]

theorem bit_iff {D : Filter A} {P : A → Prop → Prop} {Q : Prop → Prop}
    (h : ∀ b : Prop, ∀ᶠ s in D, P s b ↔ Q b) :
    ∀ᶠ s in D, (∀ b : Prop, P s b) ↔ ∀ b, Q b :=
  (bit_all h).mono fun _ e => forall_congr' e

theorem imp_ae {D : Filter A} {P Q : A → Prop} {p q : Prop}
    (a : ∀ᶠ x in D, P x ↔ p) (b : ∀ᶠ x in D, Q x ↔ q) :
    ∀ᶠ x in D, (P x → Q x) ↔ (p → q) := (a.and b).mono fun _ e => imp_congr e.1 e.2

theorem and_ae {D : Filter A} {P Q : A → Prop} {p q : Prop}
    (a : ∀ᶠ x in D, P x ↔ p) (b : ∀ᶠ x in D, Q x ↔ q) :
    ∀ᶠ x in D, P x ∧ Q x ↔ p ∧ q := (a.and b).mono fun _ e => and_congr e.1 e.2

namespace Sky

theorem incl_eq (hx : x ε t.Y) (hy : y ε t.Y) :
    ∀ᶠ s in t.D, incl (pi s.val x) (pi s.val y) ↔ incl x y :=
  t.over_iff hx (by fun_prop) fun _ e => t.keeps (t.trans hx e) hy

namespace Full

theorem pool_mem (g : t.Full) (e : k.set ε t.Y) (hi : k.Inacc)
    (l : L ε t.Y) (w : W ε t.Y) : pool L W ε t.Y :=
  g.subset (g.powers (g.rect l (g.rect w (g.bits e hi).mem))) (pool_sub _ _)

theorem pool_eq (g : t.Full) (e : k.set ε t.Y) (hi : k.Inacc)
    (l : L ε t.Y) (w : W ε t.Y) :
    ∀ᶠ s in t.D, pi s.val (pool L W) = pool (pi s.val L) (pi s.val W) := by
  have b := g.bits e hi
  have v : pow (surface L W) ε t.Y := g.powers (g.rect l (g.rect w b.mem))
  refine pool_project (fun _ m => t.trans v m) ?_ ?_
  · filter_upwards [t.power v,g.rectangles l (g.rect w b.mem),g.rectangles w b.mem,
      show ∀ᶠ s in t.D, pi s.val (all M Prop) = all M Prop from b.fix] with s a c d f
    unfold surface at *
    rw [a,c,d,f]
  intro u m
  have p := t.trans v m
  exact budget_eq e hi (g.le p l) (g.le p (t.trans e (Ic.lt_def.mp hi.uncountable)))

theorem fires_eq (g : t.Full) (e : k.set ε t.Y) (hi : k.Inacc)
    (l : L ε t.Y) (m : z ε t.Y) (a : r ε t.Y) (u : x ε t.Y) (b : Prop) :
    ∀ᶠ s in t.D, fires (pi s.val L) (pi s.val z) (pi s.val r) (pi s.val x) b ↔
      fires L z r x b := by
  unfold fires
  refine t.some_iff l (by fun_prop) fun q hq => and_ae (incl_eq (t.trans l hq) a) ?_
  filter_upwards [g.edge (t.trans l hq) (g.pr u (g.bit e b)) m,g.code u (g.bit e b),
    g.bit_code e hi b] with s h r v
  rwa [r,v] at h

set_option maxHeartbeats 800000 in
theorem coherent_eq (g : t.Full) (e : k.set ε t.Y) (hi : k.Inacc)
    (l : L ε t.Y) (w : W ε t.Y) (a : p ε t.Y) (d : R ε t.Y) :
    ∀ᶠ s in t.D, Coherent (pi s.val L) (pi s.val W) (pi s.val p) (pi s.val R) ↔
      Coherent L W p R := by
  unfold Coherent
  refine t.over_iff l (by fun_prop) fun r hr => imp_ae (incl_eq a (t.trans l hr)) ?_
  refine t.over_iff d (by fun_prop) fun u hu => t.over_iff d (by fun_prop) fun v hv => ?_
  refine t.over_iff w (by fun_prop) fun x hx => t.over_iff w (by fun_prop) fun y hy => ?_
  refine bit_iff fun b => bit_iff fun c => ?_
  filter_upwards [g.fires_eq e hi l (t.trans d hu) (t.trans l hr) (t.trans w hx) b,
    g.fires_eq e hi l (t.trans d hv) (t.trans l hr) (t.trans w hy) c,
    equal (t.trans d hu) (t.trans d hv),equal (t.trans w hx) (t.trans w hy)] with s h j m n
  rw [h,j,m,n]

theorem allowed_eq (g : t.Full) (e : k.set ε t.Y) (hi : k.Inacc)
    (l : L ε t.Y) (w : W ε t.Y) (a : p ε t.Y) (d : R ε t.Y) :
    ∀ᶠ s in t.D, Allowed (pi s.val k.set) (pi s.val L) (pi s.val W) (pi s.val p) (pi s.val R) ↔
      Allowed k.set L W p R := by
  filter_upwards [incl_eq d (g.pool_mem e hi l w),g.pool_eq e hi l w,g.strict d e,
    g.coherent_eq e hi l w a d] with s b j m n
  unfold Allowed
  rw [← j,b,m,n]

end Full
end Sky
end
end Puente
