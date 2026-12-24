import Certificado.Malla
import Certificado.Clubes

/-!
The walk is evaluated by well-founded recursion inside the set model.
Its value is the maximum of the first label and the value at the
least club point above or equal to the lower endpoint.
-/
namespace Puente.Walk
open StdTypes Set
noncomputable section
variable {M : Type} [SetModel M] [Founded M] {k : Ic M}

abbrev Places (k : Ic M) := k.succ.V → k.succ.V → k.succ.V
abbrev Values (k : Ic M) := k.succ.V → k.succ.V → k.cf.V

def width (D : k.succ.V → k.succ.V → Prop) (x z : k.succ.V) :=
  num M (fun y => D z y ∧ y < x)

structure Rule (k : Ic M) (D : k.succ.V → k.succ.V → Prop) (m : k.cf.V → Ic M)
    (n : Places k) (w q : Values k) : Prop where
  rows : Rows k D
  dm : Df M m
  size : ∀ i, k.cf ≤ m i ∧ m i < k
  mono : Monotone m
  dn : Df M (fun z : k.succ.V × k.succ.V => n z.1 z.2)
  next : ∀ x z, x < z → D z (n x z) ∧ x ≤ n x z ∧ ∀ y, D z y → x ≤ y → n x z ≤ y
  dw : Df M (fun z : k.succ.V × k.succ.V => w z.1 z.2)
  label : ∀ x z, x < z → width D x z ≤ m (w x z) ∧ ∀ i, width D x z ≤ m i → w x z ≤ i
  dq : Df M (fun z : k.succ.V × k.succ.V => q z.1 z.2)
  eq : ∀ x z, x < z → q x z = max (w x z) (q x (n x z))

theorem march (sing : k.Singular) (sq : Square k) :
    ∃ D m n w q, Rule k D m n w q := by
  obtain ⟨D,h⟩ := sq
  have dd := h.df
  obtain ⟨s,ds,ms,co⟩ := Ic.scale sing.inf
  let m (i : k.cf.V) := max k.cf (Ic.seg (s i))
  have dm : Df M m := by unfold m Ic.seg; fun_prop
  have size (i : k.cf.V) : k.cf ≤ m i ∧ m i < k :=
    ⟨le_max_left _ _,max_lt sing.lt (Ic.V_lt _)⟩
  have mono : Monotone m := fun _ _ ij => max_le_max le_rfl (Ic.seg_mono (ms.monotone ij))
  have := k.succ.V_pos (sing.inf.trans k.lt_succ.le)
  obtain ⟨n,dn,hn⟩ := choose_part (M := M) (p := fun b : k.succ.V × k.succ.V => b.1 < b.2)
    (R := fun b y => D b.2 y ∧ b.1 ≤ y ∧ ∀ t, D b.2 t → b.1 ≤ t → y ≤ t)
    (by fun_prop) (by fun_prop) (by
      rintro ⟨x,z⟩ l
      obtain ⟨y,⟨d,a⟩,le⟩ := IWO.min (M := M) (p := fun y => D z y ∧ x ≤ y)
        (by fun_prop) (h.cof z x l)
      exact ⟨y,d,a,fun t dt lt => le t ⟨dt,lt⟩⟩)
  have := k.cf.V_pos (Ic.cf_inf sing.inf)
  obtain ⟨w,dw,hw⟩ := choose_part (M := M) (p := fun b : k.succ.V × k.succ.V => b.1 < b.2)
    (R := fun b j => width D b.1 b.2 ≤ m j ∧ ∀ i, width D b.1 b.2 ≤ m i → j ≤ i)
    (by fun_prop) (by unfold width; fun_prop) (by
      rintro ⟨x,z⟩ l
      have small : width D x z < k := h.short z x l
      obtain ⟨i,hi⟩ := co ⟨(width D x z).val,small⟩
      exact IWO.min (M := M) (p := fun j => width D x z ≤ m j)
        (by unfold width; fun_prop)
        ⟨i,(Ic.seg_at small).ge.trans ((Ic.seg_mono hi).trans (le_max_right _ _))⟩)
  obtain ⟨b⟩ := k.cf.V_pos (Ic.cf_inf sing.inf)
  obtain ⟨q,dq,hq⟩ := choice (M := M)
    (R := fun (x : k.succ.V) (p : Fn M k.succ.V k.cf.V) =>
      ∀ z, x < z → p z = max (w (x,z)) (p (n (x,z)))) (by fun_prop) (by
      intro x
      obtain ⟨p,dp,hp⟩ := (IWO.wo (M := M) (α := k.succ.V)).rec_ex b
        (H := fun z f => max (w (x,z)) (f (n (x,z)))) (by fun_prop)
      refine ⟨⟨p,dp⟩,fun z l => ?_⟩
      obtain ⟨_,e⟩ := hp z
      have lt : n (x,z) < z := h.sub z _ (hn (x,z) l).1
      simpa [cut,lt] using e)
  exact ⟨D,m,fun x z => n (x,z),fun x z => w (x,z),fun x z => q x z,h,dm,size,mono,
    dn,fun x z l => hn (x,z) l,dw,fun x z l => hw (x,z) l,by fun_prop,hq⟩

end
end Puente.Walk
