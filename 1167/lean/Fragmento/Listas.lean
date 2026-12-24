import Fragmento.Cadena

/-!
Ground lists with a presence bit, including the empty list.
All choices below are made by definable functions in the ground.
-/
namespace Puente.Bounded
noncomputable section
variable {M A B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  {k r : Ic M}

abbrev ListCode (k : Ic M) (A : Type) [Cod M A] := Fn M k.V (A × Prop)

def Lists (t : ListCode k A) (a : A) := ∃ i, (t i).2 ∧ (t i).1 = a

omit [Small M A] in
@[fun_prop] theorem df_lists {X : Type} [Cod M X] {t : X → ListCode k A} {a : X → A}
    (d : Df M t) (u : Df M a) : Df M (fun x => Lists (t x) (a x)) := by
  unfold Lists; fun_prop

theorem list_exists [n : Nonempty A] {s : A → Prop} (d : Df M s) (h : num M s ≤ k) :
    ∃ t : ListCode k A, ∀ a, Lists t a ↔ s a := by
  by_cases e : ∃ a, s a
  · have : Fact (Df M s) := ⟨d⟩
    have : Nonempty {a // s a} := ⟨⟨e.choose,e.choose_spec⟩⟩
    rw [num_sub] at h
    obtain ⟨f,df,u⟩ := (Ic.mk_le.mp (h.trans_eq (Ic.mk_V _).symm)).surj
    refine ⟨⟨fun i => ((f i).val,True),by fun_prop⟩,fun a => ⟨?_,?_⟩⟩
    · rintro ⟨i,_,rfl⟩; exact (f i).property
    intro m
    obtain ⟨i,l⟩ := u ⟨a,m⟩
    exact ⟨i,trivial,congrArg Subtype.val l⟩
  refine ⟨⟨fun _ => (n.some,False),by fun_prop⟩,fun a => ⟨?_,fun m => (e ⟨a,m⟩).elim⟩⟩
  rintro ⟨_,m,_⟩; exact m.elim

theorem prop_small (h : Ic.omega M ≤ r) : Ic.mk M Prop ≤ r :=
  (Ic.mk_le.mpr (Sq.of_inf (r.V_infinite h)).prop_le).trans_eq (Ic.mk_V _)

theorem list_size (h : Ic.omega M ≤ r) (l : k ≤ r) (u : Ic.mk M A ≤ r.exp) :
    Ic.mk M (ListCode k A) ≤ r.exp :=
  Ic.fn_le h ((Ic.mk_V _).trans_le l)
    (Ic.pair_le (h.trans (Ic.lt_exp _).le) u ((prop_small h).trans (Ic.lt_exp _).le))

private theorem present [Nonempty B] (h : Ic.omega M ≤ r) (l : k ≤ r)
    (u : Ic.mk M B ≤ r.exp)
    {f : A → Fn M B Prop} (d : Df M f) (j : Function.Injective f)
    (v : ∀ a, num M (f a) ≤ k) : Ic.mk M A ≤ r.exp := by
  obtain ⟨t,dt,m⟩ := choice (M := M)
    (R := fun a (t : ListCode k B) => ∀ b, Lists t b ↔ f a b)
    (by fun_prop) (fun a => list_exists (f a).df (v a))
  refine (Ic.mk_le.mpr (show Emb M A (ListCode k B) from ⟨t,dt,?_⟩)).trans
    (list_size h l u)
  intro x y g
  apply j
  exact Fn.ext' fun b => propext (by rw [← m x,← m y,g])

theorem enums_size (h : Ic.omega M ≤ r) (l : k ≤ r)
    (u : Ic.mk M B ≤ r.exp)
    {f : A → Fn M B Prop} (d : Df M f) (j : Function.Injective f)
    (v : ∀ a, num M (f a) ≤ k) : Ic.mk M A ≤ r.exp := by
  by_cases n : Nonempty B
  · exact present h l u d j v
  have t := (r.exp.V_pos (h.trans (Ic.lt_exp _).le)).some
  refine le_trans (b := Ic.mk M r.exp.V) (Ic.mk_le.mpr ⟨fun _ => t,by fun_prop,?_⟩) (Ic.mk_V _).le
  exact fun _ _ _ => j (Fn.ext' fun b => (n ⟨b⟩).elim)

theorem subsets_size {X : M} (h : Ic.omega M ≤ r) (l : k ≤ r)
    (u : Ic.card X ≤ r.exp) {f : A → M} (d : Df M f) (j : Function.Injective f)
    (p : ∀ a, incl (f a) X) (v : ∀ a, Ic.card (f a) ≤ k) :
    Ic.mk M A ≤ r.exp := by
  let t (a : A) : Fn M (El X) Prop := ⟨fun z => z.val ε f a,by fun_prop⟩
  have g (a : A) : compr (t a) = f a := by
    apply set_ext
    intro z
    constructor
    · intro l
      obtain ⟨y,rfl,w⟩ := (mem_compr (t a).df).mp l
      exact w
    intro b
    exact (mem_compr (t a).df).mpr ⟨⟨z,p a _ b⟩,rfl,b⟩
  refine enums_size h l ((Ic.mk_el _).trans_le u) (f := t) (by unfold t; fun_prop) ?_
    (fun a => (congrArg Ic.card (g a)).trans_le (v a))
  intro a b e
  exact j (by rw [← g a,e,g])

end
end Puente.Bounded
