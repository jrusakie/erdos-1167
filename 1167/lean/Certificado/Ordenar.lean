import Certificado.Particion
import Certificado.Aumento

/-!
Sorting the preimages of an *internally* two- or three-element set.
Only the prescribed finite arities, never the model's ω, are externalized.
-/
namespace Puente.Reading
open StdTypes Erdos1167.FO.Controls
open scoped Classical
noncomputable section

variable {M X : Type} [SetModel M] [Cod M X] [Small M X] [LinearOrder X]
  {s d : M} {n : ℕ}
local notation "E" => (SetModel.E (M := M))

omit [Cod M X] [Small M X] in
theorem increasing {p : X → Prop} {f : X → M}
    (h : ∀ a, a ε s → ∃ x, p x ∧ f x = a)
    (e : Fin n → El s) (i : Function.Injective e) :
    ∃ t : Fin n → X, StrictMono t ∧ (∀ j, p (t j)) ∧
       ∀ j, ∃ l, f (t l) = (e j).val := by
  choose v hv he using fun j => h (e j).val (e j).property
  have iv : Function.Injective v := fun j k eq => i (Subtype.ext
    ((he j).symm.trans ((congrArg f eq).trans (he k))))
  let S := Finset.univ.image v
  have c : S.card = n := by simp [S,Finset.card_image_of_injective _ iv]
  let t := S.orderEmbOfFin c
  refine ⟨t,t.strictMono,fun j => ?_,fun j => ?_⟩
  · obtain ⟨k,_,eq⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem c j)
    exact (show v k = t j from eq) ▸ hv k
  · have m : v j ∈ S := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    obtain ⟨k,hk⟩ : v j ∈ Set.range t := (S.range_orderEmbOfFin c).symm ▸
      (show v j ∈ (S : Set X) from m)
    exact ⟨k,(congrArg f hk).trans (he j)⟩

omit [Cod M X] [Small M X] in
theorem enumerate {p : X → Prop} {f : X → M}
    (h : ∀ a, a ε s → ∃ x, p x ∧ f x = a)
    (hs : Size E (numeral M n).val s) :
    ∃ t : Fin n → X, StrictMono t ∧ (∀ j, p (t j)) ∧
       ∀ a, a ε s ↔ ∃ j, f (t j) = a := by
  obtain ⟨e⟩ := (finite_size n s).mp hs
  obtain ⟨t,m,hp,ht⟩ := increasing h e e.injective
  choose r hr using ht
  have ir : Function.Injective r := fun j k eq => e.injective (Subtype.ext
    ((hr j).symm.trans ((congrArg (fun l => f (t l)) eq).trans (hr k))))
  refine ⟨t,m,hp,fun a => ⟨fun ha => ?_,?_⟩⟩
  · obtain ⟨j,hj⟩ := e.surjective ⟨a,ha⟩
    exact ⟨r j,(hr j).trans (congrArg Subtype.val hj)⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨k,rfl⟩ := Finite.surjective_of_injective ir j
    rw [hr]
    exact (e k).property

omit [LinearOrder X] in
theorem in_all {a : M} (h : a ε all M X) : ∃ x : X, cd x = a := by
  obtain ⟨x,e,_⟩ := (mem_compr (M := M) (p := fun _ : X => True) (by fun_prop)).mp h
  exact ⟨x,e.symm⟩

theorem pair_list (h : Sub E s (all M X)) (hs : Size E (numeral M 2).val s) :
    ∃ x y : X, x < y ∧ s = members M {x,y} := by
  obtain ⟨t,m,_,ht⟩ := enumerate (p := fun _ : X => True) (f := cd) (fun a ha => by
    obtain ⟨x,hx⟩ := in_all (h _ ha)
    exact ⟨x,trivial,hx⟩) hs
  refine ⟨t 0,t 1,m (by decide),set_ext fun a => ?_⟩
  rw [ht,mem_members]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨_,rfl,by fin_cases j <;> simp⟩
  · rintro ⟨x,rfl,hx|hx⟩
    · exact ⟨0,congrArg cd hx.symm⟩
    · exact ⟨1,congrArg cd hx.symm⟩

omit [Cod M X] [Small M X] in
theorem triple_list {p : X → Prop} {f : X → El d}
    (h : ∀ a, a ε s → ∃ x, p x ∧ (f x).val = a)
    (hs : Size E (numeral M 3).val s) :
    ∃ x y z, p x ∧ p y ∧ p z ∧ x < y ∧ y < z ∧ s = members M {f x,f y,f z} := by
  obtain ⟨t,m,hp,ht⟩ := enumerate (f := fun x => (f x).val) h hs
  refine ⟨t 0,t 1,t 2,hp 0,hp 1,hp 2,m (by decide),m (by decide),set_ext fun a => ?_⟩
  rw [ht,mem_members]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨f (t j),rfl,by fin_cases j <;> simp⟩
  · rintro ⟨x,rfl,rfl|rfl|rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

end
end Puente.Reading
