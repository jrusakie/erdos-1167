import Fragmento.Conservativa

/-!
Cohen closure at a successor requires no inaccessibility. The common
upper bound on the sizes of all rows is μ. Specialization of the
arguments in Certificado.UnirCohen and Certificado.CerradoCohen.
-/
namespace Puente.Bounded.Collapse
open OAI.PartitionConsistency.ForcingQuotient Tables Cohen
noncomputable section
variable {M X J S : Type} [SetModel M] [Cod M X] [Small M X] {μ : Ic M}
  [Cod M J] [Small M J] [Cod M S] [Small M S] {p : Cohen μ.succ X}

theorem union (a : Ic.omega M ≤ μ) {s : J → Prop} (d : Df M s) (l : num M s < μ.succ)
    {f : J → Cohen μ.succ X} (df : Df M f) (v : ∀ i, s i → ∀ j, s j → Cohen.Compatible (f i) (f j)) :
    ∃ p : Cohen μ.succ X, ∀ x b, assigns p x b ↔ ∃ j, s j ∧ assigns (f j) x b := by
  let P : Fn M (X × Prop) Prop := ⟨fun z => ∃ j, s j ∧ (f j).val z,by fun_prop⟩
  have m : IsAssignment μ.succ P := by
    refine ⟨Ic.lt_succ_iff.mpr (num_cover a d P.df (R := fun j z => (f j).val z)
      (by fun_prop) (Ic.lt_succ_iff.mp l) (fun j _ => Ic.lt_succ_iff.mp (f j).property.1)
      (fun _ h => h)),?_⟩
    rintro x b c ⟨i,h,m⟩ ⟨j,t,r⟩
    exact v _ h _ t _ _ _ m r
  exact ⟨⟨P,m⟩,fun _ _ => Iff.rfl⟩

theorem lower (a : Ic.omega M ≤ μ) {s : J → Prop} (d : Df M s) (l : num M s < μ.succ)
    {f : J → Cohen μ.succ X} (df : Df M f) (v : ∀ i, s i → ∀ j, s j → Cohen.Compatible (f i) (f j))
    (h : ∀ i, s i → f i ≤ p) :
    ∃ q, q ≤ p ∧ ∀ i, s i → q ≤ f i := by
  obtain ⟨u,t⟩ := Collapse.union a d l df v
  have y : Cohen.Compatible u p := by
    intro x b c m n
    obtain ⟨i,w,e⟩ := (t x b).mp m
    exact (f i).property.2 _ _ _ e (h _ w _ n)
  obtain ⟨q,g,z⟩ := y.extend (a.trans_lt (Ic.lt_succ _))
  exact ⟨q,z,fun i w => g.trans (Cohen.le_iff.mpr fun x b m => (t _ _).mpr ⟨i,w,m⟩)⟩


theorem closure (a : Ic.omega M ≤ μ) (l : Ic.mk M J < μ.succ) {R : J → Cohen μ.succ X → Prop}
    (d : Df M (fun z : J × Cohen μ.succ X => R z.1 z.2))
    (h : ∀ i p, ∃ q, q ≤ p ∧ R i q) (p : Cohen μ.succ X) :
    ∃ q, q ≤ p ∧ ∀ i, ∃ r, q ≤ r ∧ R i r := by
  obtain ⟨lt,w⟩ := exists_WO (M := M) (α := J)
  have ex (i : J) (f : Fn M J (Cohen μ.succ X)) (u : ∀ j, lt j i → f j ≤ p ∧ R j (f j))
      (v : ∀ j, lt j i → ∀ t, lt t j → f j ≤ f t) :
      ∃ q, (q ≤ p ∧ R i q) ∧ ∀ j, lt j i → q ≤ f j := by
    have dd := w.df' (f := fun x : J => x) (g := fun _ => i) (by fun_prop) (by fun_prop)
    obtain ⟨b,hb,m⟩ := Collapse.lower a dd ((num_le dd).trans_lt l) f.df (by
      intro j x t y
      rcases w.tri j t with q|rfl|q
      · exact common (v t y j q) le_rfl
      · exact Cohen.compatible _
      exact common le_rfl (v j x t q)) (fun j e => (u _ e).1)
    obtain ⟨q,r,g⟩ := h i b
    exact ⟨q,⟨r.trans hb,g⟩,fun j e => r.trans (m _ e)⟩
  obtain ⟨f,u,v⟩ := w.chain p (Q := fun i q => q ≤ p ∧ R i q) (r := fun s t => t ≤ s)
    (by fun_prop) (by fun_prop) ex
  obtain ⟨b,hb,m⟩ := Collapse.lower a (p := p) (s := fun _ => True) (by fun_prop)
    (num_all.trans_lt l) f.df (by
      intro j _ t _
      rcases w.tri j t with q|rfl|q
      · exact common (v t _ q) le_rfl
      · exact Cohen.compatible _
      exact common le_rfl (v j _ q)) (fun j _ => (u j).1)
  exact ⟨b,hb,fun i => ⟨f i,m i trivial,(u i).2⟩⟩

variable (G : GenericFilter (Cohen μ.succ X)) [g : Fact (Gen M G)]

theorem simultaneous (a : Ic.omega M ≤ μ) (l : Ic.mk M J < μ.succ)
    {R : J → Cohen μ.succ X → Prop} (d : Df M (fun z : J × Cohen μ.succ X => R z.1 z.2))
    (h : ∀ i p, ∃ q, q ≤ p ∧ R i q) :
    ∃ q, Gm G q ∧ ∀ i, ∃ r, q ≤ r ∧ R i r :=
  g.out.meet (fun q => ∀ i, ∃ r, q ≤ r ∧ R i r) (by fun_prop) (Collapse.closure a l d h)

theorem old [Countable M] (a : Ic.omega M ≤ μ) (l : Ic.mk M J < μ.succ)
    (F : New M G J S) : Df M (fun i => dn (F (up i))) := by
  obtain ⟨_,_,T,_,_,_,z⟩ := onto F
  let D (i : J) (p : Cohen μ.succ X) := ∃ s, T.data (i,s,p)
  have df : Df M (fun z : J × Cohen μ.succ X => D z.1 z.2) := by
    exact Df.ex (T.df.comp (f := fun z : (J × Cohen μ.succ X) × S => (z.1.1,z.2,z.1.2)) (by fun_prop))
  obtain ⟨q,hq,w⟩ := Collapse.simultaneous G a l df (fun i => (T.row i).dense)
  have dv := T.df.comp (f := fun z : J × S => (z.1,z.2,q)) (by fun_prop)
  obtain ⟨f,d,u⟩ := choice dv (R := fun i s => (T.row i).forces q s) (by
    intro i
    obtain ⟨r,b,s,m⟩ := w i
    exact ⟨s,(T.row i).mono b m⟩)
  exact d.congr fun i => ((z _ _).mp ⟨q,hq,u i⟩).symm


theorem closed [Countable M] (a : Ic.omega M ≤ μ) : Old G μ :=
  fun _ _ _ _ _ _ l => Collapse.old G a (Ic.lt_succ_iff.mpr l)

end
end Puente.Bounded.Collapse
