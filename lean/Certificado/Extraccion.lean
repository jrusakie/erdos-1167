import Certificado.Filtros

/-! Extract the internal normal measure from the actual sentence SC. -/
namespace Puente
open Filter Erdos1167.Certificate Erdos1167.FO.Controls
noncomputable section
namespace Extract
variable {M : Type} [SetModel M] {P U K X : M}
local notation "E" => (SetModel.E (M := M))

def base (h : Internal.UltrafilterOn E P U) : Filter (El P) where
  sets := {s | ∃ Y, Y ε U ∧ ∀ x : El P, x.val ε Y → x ∈ s}
  univ_sets := ⟨P,h.1,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro a b ⟨Y,hY,hy⟩ hab
    exact ⟨Y,hY,fun x hx => hab (hy x hx)⟩
  inter_sets := by
    rintro a b ⟨Y,hY,hy⟩ ⟨Z,hZ,hz⟩
    obtain ⟨B,hB,f,g⟩ := h.2.2.2.1 Y hY Z hZ
    exact ⟨B,hB,fun x hx => ⟨hy x (f _ hx),hz x (g _ hx)⟩⟩

theorem sub {p : El P → Prop} (d : Df M p) : Sub E (compr p) P := by
  intro x hx
  obtain ⟨a,rfl,_⟩ := (mem_compr d).mp hx
  exact a.property

theorem large (h : Internal.UltrafilterOn E P U) {p : El P → Prop} (d : Df M p) :
    (∀ᶠ a in base h, p a) ↔ compr p ε U := by
  constructor
  · rintro ⟨Y,hY,hy⟩
    apply h.2.2.1 Y hY _ _ (sub d)
    intro x hx
    let a : El P := ⟨x,(h.2.1 _ hY).1 x hx⟩
    exact (cd_mem_compr d (a := a)).mpr (hy a hx)
  · exact fun g => ⟨_,g,fun _ hx => (cd_mem_compr d).mp hx⟩

theorem ultra (h : Internal.NormalFine E K X P U) : Ultra (Ic.card K) (base h.1) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply Filter.forall_mem_nonempty_iff_neBot.mp
    rintro _ ⟨Y,hY,hy⟩
    obtain ⟨hs,x,hx⟩ := h.1.2.1 _ hY
    exact ⟨_,hy ⟨x,hs _ hx⟩ hx⟩
  · have d : Df M (fun p : Fn M (El P) Prop => compr (fun a => p a) ε U) := by fun_prop
    exact d.congrP fun p => large _ p.df
  · intro p dp
    rcases h.1.2.2.2.2 _ (sub dp) with e | ⟨Z,hZ,e⟩
    · exact .inl ((large _ dp).mpr e)
    · exact .inr ⟨_,hZ,fun a ha hp => e _ ha ((cd_mem_compr dp (a := a)).mpr hp)⟩
  · intro I _ _ l p d g
    let f : I → M := fun i => compr (p i)
    have df : Df M f := Df.compr d
    have s : Sub E (img f) U := by
      intro x hx
      obtain ⟨i,rfl⟩ := (mem_img df).mp hx
      exact (large _ (d.sec i)).mp (g i)
    have n : ¬ Erdos1167.FO.Controls.Le E K (img f) := by
      rw [Reading.le,← Ic.card_le,not_le]
      apply lt_of_le_of_lt _ l
      rw [← Ic.mk_el,Ic.mk_le]
      exact Emb.of_surj (g := fun i => (⟨f i, (mem_img df).mpr ⟨i,rfl⟩⟩ : El (img f))) (by fun_prop) fun y => by
        obtain ⟨i,e⟩ := (mem_img df).mp y.property
        exact ⟨i,Subtype.ext e.symm⟩
    obtain ⟨B,hB,e⟩ := h.2.1 _ s n
    exact ⟨B,hB,fun a ha i => (cd_mem_compr (d.sec i) (a := a)).mp
      (e (f i) ((mem_img df).mpr ⟨i,rfl⟩) _ ha)⟩

def elts (a : El (pow X)) (b : El X) : Prop := b.val ε a.val

theorem size (a : El (pow X)) : num M (elts a) = Ic.card a.val := by
  have d : Df M (elts a) := by unfold elts; fun_prop
  unfold num
  congr 1
  apply set_ext
  intro x
  rw [mem_compr d]
  exact ⟨fun ⟨_,e,g⟩ => e.symm ▸ g,fun hx => ⟨⟨x,mem_pow.mp a.property _ hx⟩,rfl,hx⟩⟩

theorem normal (h : Internal.NormalFine E K X (pow X) U) :
    Normal (Ic.card K) (base h.1) elts := by
  obtain ⟨⟨B,hB,e⟩,fine,nor⟩ := h.2.2
  refine ⟨ultra h,by unfold elts; fun_prop,⟨B,hB,?_⟩,?_,?_⟩
  · intro a ha
    change num M (elts a) < Ic.card K
    rw [size,← not_le,Ic.card_le,← Reading.le]
    exact e _ ha
  · intro b
    obtain ⟨Y,hY,t⟩ := fine _ b.property
    exact ⟨Y,hY,fun a ha => t _ ha⟩
  · intro p d g
    let f : Fn M (El X) M := ⟨fun i => compr (p i),Df.compr d⟩
    have m : Internal.Maps E (cd f) X U := by
      refine ⟨Reading.funOn f,fun i y hi he => ?_⟩
      rw [(Reading.at_el f hi).mp he]
      exact (large h.1 (d.sec ⟨i,hi⟩)).mp (g _)
    obtain ⟨Y,hY,t⟩ := nor _ m
    refine ⟨Y,hY,fun a ha b hb => (cd_mem_compr (d.sec b) (a := a)).mp ?_⟩
    exact t _ ha _ hb (f b) ((Reading.at_graph f b _).mpr rfl)

end Extract

structure Super {M : Type} [SetModel M] (k : Ic M) : Prop where
  uncountable : Ic.omega M < k
  localMeasure : ∀ X : M, ∃ D : Filter (El (pow X)), Normal k D Extract.elts

theorem internal_super {M : Type} [SetModel M] {K : M}
    (h : Internal.Supercompact SetModel.E K) : Super (Ic.card K) := by
  obtain ⟨⟨w,hw,g⟩,f⟩ := h
  rw [Reading.omega_iff] at hw
  subst w
  refine ⟨?_,fun X => ?_⟩
  · rwa [Ic.omega,← not_le,Ic.card_le,← Reading.le]
  · obtain ⟨P,e,U,hU⟩ := f X
    rw [Reading.pow_iff] at e
    subst P
    exact ⟨_,Extract.normal hU⟩

end
end Puente
