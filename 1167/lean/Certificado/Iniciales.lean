import Certificado.Uniones

/-! A definable increasing copy of the initial ordinal in every large
subset. Its end segments have full internal size, even at singulars. -/
namespace Puente
open StdTypes Set
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] [Small M A] [LinearOrder A] [IWO M A]
  {k : Ic M} {X : Set A}

theorem IWO.copy (h : k ≤ Ic.mk M A) : ∃ f : k.V → A, Df M f ∧ StrictMono f := by
  obtain ⟨o,g,dg,hg,s,e⟩ := (IWO.wo (M := M) (α := A)).collapse
  have ho : Ic.mk M A ≤ Ic.card o.val := by
    rw [← Ic.mk_el]
    exact Ic.mk_le.mpr ⟨fun x => ⟨g x,(s _).mpr ⟨x,rfl⟩⟩,by fun_prop,
      fun _ _ he => hg (congrArg Subtype.val he)⟩
  have hl : k.val ≤ o :=
    le_of_not_gt fun l => not_lt_of_ge (h.trans ho) ((Ic.mem_iff o.property k).mp l)
  have ex : ∀ a : k.V, ∃ x, a.val.val = g x :=
    fun a => (s _).mp (a.property.trans_le hl)
  obtain ⟨f,df,hf⟩ := choice (M := M) (R := fun (a : k.V) x => a.val.val = g x) (by fun_prop) ex
  refine ⟨f,df,fun x y l => ?_⟩
  have m : x.val.val ε y.val.val := l
  rw [hf x,hf y] at m
  obtain ⟨a,ha,he⟩ := (e _ _).mp m
  exact (hg he).symm ▸ ha

theorem IWO.inside (dx : Df M (fun x => x ∈ X)) (h : k ≤ countIn M X) :
    ∃ f : k.V → A, Df M f ∧ StrictMono f ∧ ∀ x, f x ∈ X := by
  have : Fact (Df M (fun x => x ∈ X)) := ⟨dx⟩
  rw [count_sub] at h
  obtain ⟨g,dg,hg⟩ := IWO.copy h
  exact ⟨fun x => (g x).1,by fun_prop,fun _ _ l => hg l,fun x => (g x).2⟩

def Thin (M : Type) [SetModel M] {A : Type} [Cod M A] [Small M A] [LinearOrder A] (Y : Set A) :=
  ∀ x ∈ Y, num M (fun y => y ∈ Y ∧ y ≤ x) < countIn M Y

variable [StableOmega M]

theorem Ic.V_le (hi : Ic.omega M ≤ k) (x : k.V) : num M (fun y => y ≤ x) < k := by
  have h := num_one_more (M := M) (p := fun y => y ≤ x) (q := fun y => y < x)
    (by fun_prop) (by fun_prop) x fun _ e => e.eq_or_lt
  exact h.trans_lt (Ic.plus_lt_infinite hi (Ic.V_lt x))

theorem Thin.range (hi : Ic.omega M ≤ k) {f : k.V → A} (df : Df M f) (hf : StrictMono f) :
    Thin M (Set.range f) := by
  rintro _ ⟨x,rfl⟩
  rw [count_range df hf.injective,Ic.mk_V]
  have dr := df_range df
  refine lt_of_le_of_lt (num_range (p := fun y => y ≤ x)
    (by fun_prop) (by fun_prop) df ?_) (Ic.V_le hi x)
  rintro _ ⟨⟨y,rfl⟩,hy⟩
  exact ⟨y,hf.le_iff_le.mp hy,rfl⟩

theorem Ic.thin (hi : Ic.omega M ≤ k) : Thin M (Set.univ : Set k.V) := by
  intro x _
  rw [enum_in,Ic.mk_V]
  exact (num_mono (by simp; fun_prop) (by fun_prop) (fun _ h => h.2)).trans_lt (Ic.V_le hi x)

theorem Thin.extract (dx : Df M (fun x => x ∈ X)) (hi : Ic.omega M ≤ countIn M X) :
    ∃ Y ⊆ X, Df M (fun y => y ∈ Y) ∧ countIn M Y = countIn M X ∧ Thin M Y := by
  obtain ⟨f,df,hf,mem⟩ := IWO.inside dx (le_refl _)
  exact ⟨Set.range f,by rintro _ ⟨x,rfl⟩; exact mem x,df_range df,
    (count_range df hf.injective).trans (Ic.mk_V _),Thin.range hi df hf⟩

theorem Thin.tail (h : Thin M X) (dx : Df M (fun x => x ∈ X)) (hi : Ic.omega M ≤ countIn M X)
    {x : A} (hx : x ∈ X) : num M (fun y => y ∈ X ∧ x < y) = countIn M X := by
  refine le_antisymm (num_mono (by fun_prop) dx (fun _ e => e.1)) (le_of_not_gt fun l => ?_)
  have g := num_or_lt hi (by fun_prop : Df M (fun y => y ∈ X ∧ y ≤ x))
    (by fun_prop : Df M (fun y => y ∈ X ∧ x < y)) (h _ hx) l
  refine not_lt_of_ge (num_mono dx (by fun_prop) fun y hy => ?_) g
  exact (le_or_gt y x).imp (fun l => ⟨hy,l⟩) (fun l => ⟨hy,l⟩)

theorem Thin.noLast (h : Thin M X) (dx : Df M (fun x => x ∈ X)) (hi : Ic.omega M ≤ countIn M X) :
    Dlt.NoLast X := by
  intro x hx
  obtain ⟨y,hy⟩ := count_some (M := M) (X := {y | y ∈ X ∧ x < y})
    (by simp; fun_prop) (hi.trans_eq (h.tail dx hi hx).symm)
  exact ⟨y,hy⟩

theorem Ic.V_tail (hi : Ic.omega M ≤ k) (x : k.V) : num M (fun y => x < y) = k := by
  have h := (Ic.thin hi).tail (by simp; fun_prop)
    (hi.trans_eq ((enum_in M k.V).trans (Ic.mk_V k)).symm) (mem_univ x)
  rw [enum_in,Ic.mk_V] at h
  simpa only [mem_univ,true_and] using h

theorem Ic.V_gt (hi : Ic.omega M ≤ k) (x : k.V) : ∃ y, x < y :=
  ((Ic.thin hi).noLast (by simp; fun_prop)
    (hi.trans_eq ((enum_in M k.V).trans (Ic.mk_V k)).symm) x (mem_univ x)).imp fun _ h => h.2

end
end Puente
