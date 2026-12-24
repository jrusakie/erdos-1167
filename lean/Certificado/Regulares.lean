import Certificado.Paleta
import Certificado.Separacion

/-!
Regular-size extraction in §23, by definable recursion in place of
external maximality. Also the case where a target exceeds the base.
-/
namespace Puente
open StdTypes Set Dlt
noncomputable section
namespace Dlt

variable {M Λ : Type} [SetModel M] [StableOmega M] [Cod M Λ] [Small M Λ]
  [LinearOrder Λ] [IWO M Λ] [WellFoundedLT Λ] [Nonempty Λ]
  {X : Set (Pt M Λ)} {a : Ic M} {r : ℕ}

theorem Mono.thin (h : Mono X) (dx : Df M (fun x => x ∈ X)) (reg : a.Regular)
    (hx : a ≤ countIn M X) :
    ∃ Y ⊆ X, Df M (fun y => y ∈ Y) ∧ countIn M Y = a ∧ Up Y := by
  obtain ⟨f,df,mf,hf⟩ := IWO.inside dx hx
  have h' := h.subset (Y := range f) (by rintro _ ⟨x,rfl⟩; exact hf x)
  have noLast : NoLast (range f) := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,l⟩ := Ic.V_gt reg.inf i
    exact ⟨_,⟨j,rfl⟩,mf l⟩
  let R (i j : a.V) := ∀ u v, j ≤ u → u < v → dl (f i) (f u) < dl (f u) (f v)
  obtain ⟨s,ds,hs⟩ := choice (M := M) (R := R) (by unfold R; fun_prop) fun i => by
    obtain ⟨_,⟨j,rfl⟩,_,st⟩ := h'.exists_stable noLast (mem_range_self i)
    exact ⟨j,fun u v l g => st _ (mem_range_self u) _ (mem_range_self v) (mf.monotone l) (mf g)⟩
  obtain ⟨g,dg,mg,hg⟩ := reg.spaced ds
  have de : Df M (fun i => f (g i)) := by fun_prop
  have me := mf.comp mg
  refine ⟨range (fun i => f (g i)),?_,df_range de,
    (count_range de me.injective).trans (Ic.mk_V _),?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hf _
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ l g'
    exact hs _ _ _ (hg i j (me.lt_iff_lt.mp l)).le (mg (me.lt_iff_lt.mp g'))

theorem regular_up (dx : Df M (fun x => x ∈ X)) (reg : a.Regular)
    (hx : a ≤ countIn M X)
    (h : (3 ≤ r ∧ Hom r X fun s => ¬ K [false,true] s) ∨
      (4 ≤ r ∧ Hom r X fun s => ¬ K [false,true,false] s)) :
    ∃ Z ⊆ X, Df M (fun z => z ∈ Z) ∧ countIn M Z = a ∧ Mono Z ∧ Up Z := by
  obtain ⟨Y,hy,dy,ey,m⟩ := lemma_23_5 dx (reg.inf.trans hx) (h.imp_right Or.inr)
  obtain ⟨Z,hz,dz,ez,u⟩ := m.thin dy reg (hx.trans_eq ey.symm)
  exact ⟨Z,hz.trans hy,dz,ez,m.subset hz,u⟩

end Dlt

namespace Partition
variable {M Γ : Type} [SetModel M] [Founded M] [Cod M Γ] {l : Ic M} {k : Γ → Ic M} {r : ℕ}

/-- A large target alone suffices, with one more colour of any allowed size. -/
theorem oversized [Nontrivial Γ] (hr : 2 ≤ r) (hi : Ic.omega M ≤ l)
    (low : ∀ i, Ic.nat M (r+1) ≤ k i) (a : Γ) (h : l < k a) :
    Fails l.exp (r+1) (Next k) := by
  classical
  have := l.V_pos hi
  obtain ⟨b,hb⟩ := exists_ne a
  refine via_points (fun s => if K [false,true] s then b else a) (by fun_prop)
    fun c X dx hx hom => ?_
  by_cases e : c = a
  · subst c
    have sz : l.succ ≤ countIn M X := (Ic.succ_le.mpr h).trans ((Ic.le_plus _).trans hx)
    obtain ⟨Y,_,dy,ey,_,u⟩ := regular_up (r := r+1) dx (Ic.regular_succ hi) sz
      (.inl ⟨by omega,fun s hs hsX hK => hb (by simpa only [hK,ite_true] using hom s hs hsX)⟩)
    have ne := count_some dy ((Ic.regular_succ hi).inf.trans_eq ey.symm)
    obtain ⟨D,dd,g,_⟩ := u.internal (r := r) (Q := fun _ => True) dy ne (fun _ _ _ => trivial)
    have l' : countIn M D ≤ l := (count_le dd).trans_eq (Ic.mk_V l)
    exact not_lt_of_ge ((ey.symm.trans_le g).trans ((Ic.plus_mono l').trans_eq (Ic.plus_infinite hi)))
      (Ic.lt_succ _)
  · refine not_const_01 (lemma_23_2 (r := r+1) (ext_size dx (low c) hx) (hom.imp fun s _ _ t => ?_))
    by_contra g
    simp only [g,ite_false] at t
    exact e t.symm

end Partition
end
end Puente
