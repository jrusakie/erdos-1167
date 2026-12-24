import Fragmento.Cerrado

/-!
The internal H_k at an inaccessible k. Closure under all coded
small images will supply the replacement scheme.
-/
namespace Puente.Bounded.Slice
open Hereditary
noncomputable section
variable {M : Type} [SetModel M] {k : Ic M} {x y Y : M}

def SmallHull (k : Ic M) (T : M) := TransSet T ∧ Ic.card T < k

structure Segment (k : Ic M) (Y : M) : Prop where
  high : k.Inacc
  mem : ∀ x, x ε Y ↔ ∃ T, SmallHull k T ∧ x ε T

theorem segment (g : k.Inacc) : ∃ Y, Segment k Y := by
  obtain ⟨H,m,_⟩ := exists_model g.inf
  let p (x : M) := ∃ T, SmallHull k T ∧ x ε T
  have d : Df M p := by unfold p SmallHull; fun_prop
  refine ⟨pick H p,g,fun x => ?_⟩
  rw [mem_pick d]
  exact ⟨And.right,fun ⟨T,⟨a,b⟩,e⟩ =>
    ⟨(m x).mpr ⟨T,⟨a,b.le⟩,e⟩,T,⟨a,b⟩,e⟩⟩

namespace Segment
variable (s : Segment k Y)
include s

theorem trans : TransSet Y := by
  intro x y he hy
  obtain ⟨T,g,t⟩ := (s.mem x).mp he
  exact (s.mem y).mpr ⟨T,g,g.1 t hy⟩

theorem size (e : x ε Y) : Ic.card x < k := by
  obtain ⟨T,g,t⟩ := (s.mem x).mp e
  exact (show incl x T from fun _ z => g.1 t z).card.trans_lt g.2

theorem close (e : incl x Y) (l : Ic.card x < k) : x ε Y := by
  obtain ⟨f,df,hf⟩ := choice (M := M) (R := fun i : El x => fun T =>
    SmallHull k T ∧ i.val ε T) (by unfold SmallHull; fun_prop)
      fun i => (s.mem i.val).mp (e _ i.property)
  obtain ⟨V,hV⟩ := iUnion_ex df
  have v : Ic.card V < k := Ic.covered_lt s.high (p := fun _ => True) (by fun_prop) df
    (num_all.trans_lt ((Ic.mk_el _).trans_lt l)) (fun i _ => (hf i).1.2) fun a ha => by
      obtain ⟨i,u⟩ := (hV _).mp ha
      exact ⟨i,trivial,u⟩
  refine (s.mem x).mpr ⟨un V (sng x),⟨?_,s.high.un_lt v
    ((Hereditary.singleton _).trans_lt s.high.uncountable)⟩,mem_un.mpr (.inr (mem_sng.mpr rfl))⟩
  intro a b ha hb
  refine mem_un.mpr (.inl ((hV b).mpr ?_))
  rcases mem_un.mp ha with u|u
  · obtain ⟨i,r⟩ := (hV a).mp u
    exact ⟨i,(hf i).1.1 r hb⟩
  · rw [mem_sng] at u
    subst a
    exact ⟨⟨b,hb⟩,(hf ⟨b,hb⟩).2⟩

theorem subset (e : y ε Y) (l : incl x y) : x ε Y :=
  s.close (fun _ z => s.trans e (l _ z)) (l.card.trans_lt (s.size e))

theorem closed : Closed Y := by
  refine ⟨s.trans,?_,?_,?_⟩
  · intro x y hx hy
    have e : upair x y = un (sng x) (sng y) := by
      refine set_ext fun z => ?_
      rw [mem_upair,mem_un,mem_sng,mem_sng]
    refine s.close (fun z hz => ?_) (by
      rw [e]
      exact s.high.un_lt ((Hereditary.singleton _).trans_lt s.high.uncountable)
        ((Hereditary.singleton _).trans_lt s.high.uncountable))
    rcases mem_upair.mp hz with rfl|rfl
    · exact hx
    · exact hy
  · exact fun a b => s.close (fun _ h => (mem_un.mp h).elim
      (fun r => s.trans a r) (fun r => s.trans b r)) (s.high.un_lt (s.size a) (s.size b))
  · exact fun a => s.close (fun _ h => s.subset a (mem_pow.mp h)) (s.high.pow_lt (s.size a))

theorem ordinal {i : Ic M} (l : i < k) : i.set ε Y := by
  have a := (Ic.card_set i).trans_lt l
  exact s.close (fun _ e => (s.mem _).mpr ⟨i.set,⟨fun x y => i.on.1 _ x _ y,a⟩,e⟩) a

theorem naturales : omega M ε Y := by
  have g : ∀ i : Om M, incl i.val (omega M) := by
    refine Om.ind (p := fun i => incl i.val (omega M)) (by fun_prop) (incl.empty _) ?_
    intro i ih x hx
    rcases mem_suc.mp hx with l|rfl
    · exact ih _ l
    · exact i.property
  have tr : TransSet (omega M) := fun {x y} h e => g ⟨x,h⟩ _ e
  exact s.close (fun _ e => (s.mem _).mpr ⟨_,⟨tr,s.high.uncountable⟩,e⟩) s.high.uncountable

theorem union (a : x ε Y) : sUn x ε Y := by
  refine s.close ?_ (Ic.covered_lt s.high (p := fun _ : El x => True) (by fun_prop)
    (f := fun z => z.val) (by fun_prop) (num_all.trans_lt ((Ic.mk_el _).trans_lt (s.size a)))
    (fun z _ => s.size (s.trans a z.property)) ?_)
  · intro y hy
    obtain ⟨z,hz,g⟩ := mem_sUn.mp hy
    exact s.trans (s.trans a hz) g
  · intro y hy
    obtain ⟨z,hz,g⟩ := mem_sUn.mp hy
    exact ⟨⟨_,hz⟩,trivial,g⟩

end Segment
end
end Puente.Bounded.Slice

