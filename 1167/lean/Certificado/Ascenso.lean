import Certificado.Reduccion
import Certificado.Independencia

/-! Lifting colourings to a singular cardinal, and reducing the remaining
strictly smaller target in the case of triples to the regular case of pairs. -/
namespace Puente.Partition
open StdTypes Dlt Set
noncomputable section
variable {M Γ : Type} [SetModel M] [Founded M] [Cod M Γ] [Small M Γ]
  {l t : Ic M} {k : Γ → Ic M}

theorem projection (hi : Ic.omega M ≤ l) :
    ∃ q : l.V → l.cf.V, Df M q ∧ ∀ i, num M (fun x => q x = i) < l := by
  obtain ⟨s,ds,h⟩ := Ic.cofinal_map hi
  obtain ⟨q,dq,hq⟩ := choice (M := M) (R := fun x i => x ≤ s i) (by fun_prop) h
  refine ⟨q,dq,fun i => (num_mono (by fun_prop) (by fun_prop) ?_).trans_lt (Ic.V_le hi (s i))⟩
  intro x e
  exact e ▸ hq x

omit [Small M Γ] in
theorem transfer_up (sing : l.Singular) (a : Γ) (ha : l ≤ k a)
    (bad : Fails l.cf 2 (retarget k a l.cf)) : Fails l 2 k := by
  obtain ⟨q,dq,hq⟩ := projection sing.inf
  obtain ⟨f,df,hf⟩ := bad
  let g (s : Finset l.V) := if (s.image q).card = 1 then a else f (s.image q)
  refine ⟨g,by unfold g; fun_prop,?_⟩
  intro i X dx big h
  have pair := pairs.mp h
  have im : Hom 2 (q '' X) (fun s => f s = i) := by
    refine pairs.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
    have e := pair x hx y hy (fun e => ne (congrArg q e))
    simpa [g,Finset.card_pair ne] using e
  by_cases e : i = a
  · subst i
    refine hf a _ (df_image dx dq) ?_ im
    simp only [retarget,ite_true]
    by_contra! small
    exact (not_le.mpr (num_cover_lt sing.gt (df_image dx dq) dx
      (R := fun j x => q x = j) (by fun_prop) small (fun j _ => hq j)
      (fun x hx => ⟨_,⟨x,hx,rfl⟩,rfl⟩))) (ha.trans big)
  · have inj : InjOn q X := by
      intro x hx y hy eq
      by_contra ne
      exact e (by simpa [g,eq] using (pair x hx y hy ne).symm)
    exact hf _ _ (df_image dx dq) (by rw [count_image dx dq inj]; simpa [retarget,e] using big) im

theorem finite_lt [Finite Γ] : Ic.mk M Γ < Ic.omega M :=
  lt_of_not_ge fun h => (not_finite_iff_infinite.mpr (Ic.inf_iff.mp h)) inferInstance

theorem edm [Finite Γ] (ch : CHolds M) (hi : Ic.omega M ≤ l) (a : Γ) (ha : k a ≤ l)
    (small : ∀ i, i ≠ a → k i < Ic.omega M) (bad : Fails l 2 k) : False := by
  rcases Ic.dichotomy hi with reg|sing
  · exact edm_regular reg a ha small bad
  · have down := transfer_down ch sing (finite_lt.trans_le hi) a ha sing.gt
      (fun i ne => (small i ne).le) bad
    exact edm_regular (Ic.regular_cf hi) a (by simp [retarget])
      (fun i ne => by simp [retarget,ne,small i ne]) down

theorem triple_reduce (ch : CHolds M) (ht : Ic.omega M < t)
    (hc : Ic.mk M Γ < t) (hl : t < l) (bad : Fails l 3 k) : Fails t 2 k := by
  obtain ⟨f,bad⟩ := bad
  have df := bad.1
  let C : Tree.Labels M l.V Γ := ⟨fun z => f {z.1,z.2.1,z.2.2},by fun_prop⟩
  obtain ⟨y,e,de,me,h⟩ := Tree.long_path ch ht hc (hl.trans_eq (Ic.mk_V _).symm) C
  have bad' := bad.pull de me.injective
  let g (s : Finset t.V) := f (insert y (s.image e))
  refine ⟨g,by unfold g; fun_prop,fun i Y dy big hy => bad'.2 i Y dy big (hom3_iff.mpr ?_)⟩
  intro x hx z hz v _ xz zv
  have eq := h x z v (xz.trans zv) zv
  have col := pairs.mp hy x hx z hz xz.ne
  simp only [g,Finset.image_insert,Finset.image_singleton] at col
  dsimp only [C] at eq
  rw [Finset.insert_comm,Finset.pair_comm y (e z)] at col
  simpa using eq.trans col

end
end Puente.Partition
