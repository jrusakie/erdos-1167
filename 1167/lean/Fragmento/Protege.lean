import Fragmento.Conservativa

/-! Initial closure of the lower part above the chosen cut. A bound
for an internal chain is obtained by union followed by restriction.
The extension therefore adds no small-domain maps to a checked set. -/
namespace Puente.Bounded
open OAI.PartitionConsistency.ForcingQuotient Prepare Prepare.Schedule Tables
noncomputable section
variable {M A J S : Type} [SetModel M] [Cod M A] [Small M A] [Cod M J] [Small M J]
  [Cod M S] [Small M S] {c : Schedule M} {d : A → Prop} {f : A → M}

theorem directed (dd : Df M d) (df : Df M f) (len : Ic.mk M A ≤ c.low)
    (h : ∀ a, d a → c.Valid (f a))
    (chain : ∀ a, d a → ∀ b, d b → ∃ z, d z ∧ incl (f a) (f z) ∧ incl (f b) (f z)) :
    c.Valid (united d f) := by
  refine ⟨?_,fun j _ => ?_⟩
  · intro x hx
    obtain ⟨a,ha,e⟩ := (mem_united dd df).mp hx
    exact (h a ha).1 _ e
  have size := (num_le dd).trans_lt (len.trans_lt j.property.1)
  have terms {t : M} (e : t ε row (united d f) j.val) :
      ∃ a, d a ∧ t ε row (f a) j.val := by
    obtain ⟨a,ha,g⟩ := (mem_united dd df).mp (mem_row.mp e)
    exact ⟨a,ha,mem_row.mpr g⟩
  refine ⟨?_,?_,?_,?_⟩
  · refine Ic.covered_lt (c.inacc j) dd (f := fun a => pre (f a) j.val) (by fun_prop)
      size (fun a ha => (h a ha).span j) fun b hb => ?_
    obtain ⟨m,e⟩ := mem_pre.mp hb
    obtain ⟨a,ha,g⟩ := (mem_united dd df).mp m
    exact ⟨a,ha,mem_pre.mpr ⟨g,e⟩⟩
  · intro t ht
    obtain ⟨a,ha,e⟩ := terms ht
    exact ((h a ha).pass j).2.1 _ e
  · rw [Ic.card_set]
    exact Ic.covered_lt (c.inacc j) dd (f := fun a => row (f a) j.val) (by fun_prop)
      size (fun a ha => (h a ha).width j) fun _ => terms
  · intro r hr hr' t ht u hu
    obtain ⟨a,ha,g⟩ := terms ht
    obtain ⟨b,hb,e⟩ := terms hu
    obtain ⟨z,hz,m,n⟩ := chain _ ha _ hb
    exact (h z hz).check j _ hr ((pre_mono (sub_united dd df hz) _).trans hr')
      _ (row_mono m _ _ g) _ (row_mono n _ _ e)

theorem lowBound (p : c.Low) (len : Ic.mk M A ≤ c.low) (dd : Df M d)
    {t : A → c.Low} (dt : Df M t)
    (h : ∀ a, d a → t a ≤ p)
    (chn : ∀ a, d a → ∀ b, d b → t a ≤ t b ∨ t b ≤ t a) :
    ∃ r : c.Low, r ≤ p ∧ ∀ a, d a → r ≤ t a := by
  by_cases ne : ∃ a, d a
  · have df : Df M (fun a => (t a).val) := by fun_prop
    have v := directed dd df len (fun a _ => low_valid (t a).property) (by
      intro a ha b hb
      rcases chn a ha b hb with l|l
      · exact ⟨a,ha,incl.refl _,l⟩
      · exact ⟨b,hb,l,incl.refl _⟩)
    let w : c.Cond := ⟨_,v⟩
    have all (a) (ha : d a) : Schedule.cut w ≤ t a := by
      have l : w ≤ embed (t a) := sub_united dd df ha
      simpa only [cut_embed] using cut_mono l
    obtain ⟨a,ha⟩ := ne
    exact ⟨Schedule.cut w,(all _ ha).trans (h _ ha),all⟩
  · exact ⟨p,le_rfl,fun a ha => (ne ⟨a,ha⟩).elim⟩

theorem lowClosure (l : Ic.mk M J ≤ c.low) {R : J → c.Low → Prop}
    (d : Df M (fun z : J × c.Low => R z.1 z.2))
    (h : ∀ i p, ∃ q, q ≤ p ∧ R i q) (p : c.Low) :
    ∃ q, q ≤ p ∧ ∀ i, ∃ r, q ≤ r ∧ R i r := by
  obtain ⟨lt,w⟩ := exists_WO (M := M) (α := J)
  have ex (i : J) (f : Fn M J c.Low) (u : ∀ j, lt j i → f j ≤ p ∧ R j (f j))
      (v : ∀ j, lt j i → ∀ t, lt t j → f j ≤ f t) :
      ∃ q, (q ≤ p ∧ R i q) ∧ ∀ j, lt j i → q ≤ f j := by
    have dd := w.df' (f := fun x : J => x) (g := fun _ => i) (by fun_prop) (by fun_prop)
    obtain ⟨b,hb,m⟩ := lowBound p l dd f.df (fun j e => (u _ e).1) (by
      intro j x t y
      rcases w.tri j t with q|rfl|q
      · exact .inr (v t y j q)
      · exact .inl le_rfl
      exact .inl (v j x t q))
    obtain ⟨q,r,g⟩ := h i b
    exact ⟨q,⟨r.trans hb,g⟩,fun j e => r.trans (m _ e)⟩
  obtain ⟨f,u,v⟩ := w.chain p (Q := fun i q => q ≤ p ∧ R i q) (r := fun s t => t ≤ s)
    (by fun_prop) (by fun_prop) ex
  obtain ⟨b,hb,m⟩ := lowBound p l (d := fun _ => True) (by fun_prop) f.df
    (fun j _ => (u j).1) (by
      intro j _ t _
      rcases w.tri j t with q|rfl|q
      · exact .inr (v t j q)
      · exact .inl le_rfl
      exact .inl (v j t q))
  exact ⟨b,hb,fun i => ⟨f i,m i trivial,(u i).2⟩⟩

theorem lowOld [Countable M] (G : GenericFilter c.Low) [g : Fact (Gen M G)] :
    Old G c.low := by
  intro I S _ _ _ _ l F
  obtain ⟨_,_,T,_,_,_,z⟩ := onto F
  let D (i : I) (p : c.Low) := ∃ s, T.data (i,s,p)
  have df : Df M (fun z : I × c.Low => D z.1 z.2) := by
    exact Df.ex (T.df.comp (f := fun z : (I × c.Low) × S => (z.1.1,z.2,z.1.2)) (by fun_prop))
  obtain ⟨q,hq,w⟩ := g.out.meet (fun q => ∀ i, ∃ r, q ≤ r ∧ D i r) (by fun_prop)
    (lowClosure l df (fun i => (T.row i).dense))
  have dv := T.df.comp (f := fun z : I × S => (z.1,z.2,q)) (by fun_prop)
  obtain ⟨f,d,u⟩ := choice dv (R := fun i s => (T.row i).forces q s) (by
    intro i
    obtain ⟨r,b,s,m⟩ := w i
    exact ⟨s,(T.row i).mono b m⟩)
  exact d.congr fun i => ((z _ _).mp ⟨q,hq,u i⟩).symm

theorem cohenOld [Countable M] {k μ : Ic M} (G : GenericFilter (Cohen k A))
    [Fact (Gen M G)] (a : k.Inacc) (l : μ < k) : Old G μ :=
  fun _ _ _ _ _ _ hi => Cohen.old G a (hi.trans_lt l)

end
end Puente.Bounded
