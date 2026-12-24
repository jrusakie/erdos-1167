import Certificado.Tamanos

/-!
Arbitrary internal colourings, including objects with irrelevant extra
edges. A named function on all finite subsets agrees on the required
layer. In the other direction the code on the layer is constructed.
-/
namespace Puente.Reading
open StdTypes Erdos1167.FO.Controls
noncomputable section
variable {M : Type} [SetModel M] {d I F Y : M} {n : ℕ}
local notation "E" => (SetModel.E (M := M))

def Represents (F : M) (n : ℕ) (c : Finset (El d) → El I) :=
  ∀ s : Finset (El d), s.card = n → ∀ i : M, Edge E F (members M s) i ↔ i = (c s).val

theorem sub_members {s : Finset (El d)} :
    Sub E (members M s) Y ↔ ∀ a ∈ s, a.val ε Y := by
  constructor
  · exact fun h a ha => h _ ((cd_members s a).mpr ha)
  · intro h x hx
    obtain ⟨a,rfl,ha⟩ := (mem_members _ x).mp hx
    exact h a ha

theorem members_sub (s : Finset (El d)) : Sub E (members M s) d :=
  sub_members.mpr fun a _ => a.property

theorem Represents.colouring {c : Finset (El d) → El I} (h : Represents F n c) :
    Colouring E F d (numeral M n).val I := by
  rintro s ⟨hs,hk⟩
  obtain ⟨t,rfl,hc⟩ := finite_sub n hs hk
  exact ⟨_,(c t).property,h t hc⟩

variable [StableOmega M]

theorem represent [Nonempty (El I)] (h : Colouring E F d (numeral M n).val I) :
    ∃ c : Finset (El d) → El I, Df M c ∧ Represents F n c := by
  let R (s : Finset (El d)) (i : El I) := s.card = n → Edge E F (members M s) i.val
  have hR : Df M (fun z : Finset (El d) × El I => R z.1 z.2) := by
    unfold R
    fun_prop
  have ht (s : Finset (El d)) (e : s.card = n) := h (members M s)
    ⟨members_sub s,(size_members s n).mpr e.symm⟩
  obtain ⟨c,dc,hc⟩ := choice (R := R) hR fun s => by
    by_cases hs : s.card = n
    · obtain ⟨i,hi,he⟩ := ht s hs
      exact ⟨⟨i,hi⟩,fun _ => (he i).mpr rfl⟩
    · exact ⟨Classical.arbitrary _,fun e => (hs e).elim⟩
  refine ⟨c,dc,fun s hs j => ?_⟩
  obtain ⟨i,_,he⟩ := ht s hs
  rw [he,(he _).mp (hc s hs)]

theorem present {c : Finset (El d) → El I} (hc : Df M c) (n : ℕ) :
    ∃ F, Represents F n c := by
  let g (s : Finset (El d)) := pr (members M s) (c s).val
  have hg : Df M g := by unfold g; fun_prop
  refine ⟨img g,fun s _ i => ?_⟩
  rw [edge,mem_img hg]
  constructor
  · rintro ⟨t,he⟩
    obtain ⟨hs,e⟩ := pr_inj.mp he
    rw [members_injective.mp hs]
    exact e
  · rintro rfl
    exact ⟨s,rfl⟩

def MonoLayer {X Γ : Type} (c : Finset X → Γ) (n : ℕ) (i : Γ) (W : X → Prop) : Prop :=
  ∀ s : Finset X, (∀ a ∈ s, W a) → s.card = n → c s = i

omit [StableOmega M] in
theorem Represents.hom {c : Finset (El d) → El I} (h : Represents F n c)
    (hy : Sub E Y d) (i : El I) :
    Homog E F Y (numeral M n).val i.val ↔ MonoLayer c n i (fun x => x.val ε Y) := by
  constructor
  · intro hh s hs e
    have hc := hh _ ⟨sub_members.mpr hs,(size_members s n).mpr e.symm⟩
    exact Subtype.ext ((h s e _).mp hc).symm
  · rintro hh s ⟨hs,hk⟩
    obtain ⟨t,rfl,he⟩ := finite_sub (d := d) n (fun a ha => hy a (hs a ha)) hk
    exact (h t he _).mpr (congrArg Subtype.val (hh t (sub_members.mp hs) he)).symm

/-- All functions and candidate homogeneous sets must be internal. -/
def Part (M : Type) [SetModel M] [StableOmega M] {Γ X : Type}
    [Cod M Γ] [Cod M X] [Small M X] (R : M → M → Prop)
    (n : ℕ) (targets : Γ → M) : Prop :=
  ∀ c : Finset X → Γ, Df M c → ∃ i W, Df M W ∧ R (targets i) (compr W) ∧ MonoLayer c n i W

omit [StableOmega M] in
theorem subset_set (p : El d → Prop) (hp : Df M p) :
    Sub E (compr p) d := by
  intro x hx
  obtain ⟨a,rfl,_⟩ := (mem_compr hp).mp hx
  exact a.property

omit [StableOmega M] in
theorem set_subset (hy : Sub E Y d) :
    compr (M := M) (fun x : El d => x.val ε Y) = Y := by
  refine set_ext fun x => ?_
  rw [mem_compr (by fun_prop)]
  constructor
  · rintro ⟨a,rfl,ha⟩
    exact ha
  · exact fun h => ⟨⟨x,hy x h⟩,rfl,h⟩

theorem arrow_iff [Nonempty (El I)] (R : M → M → Prop) (T : Fn M (El I) M) :
    Arrow E R d (numeral M n).val I (cd T) ↔ Part M (X := El d) R n T := by
  constructor
  · intro ha c dc
    obtain ⟨F,hF⟩ := present dc n
    obtain ⟨i,hi,t,ht,Y,hY,hsize,hh⟩ := ha F hF.colouring
    rw [(at_el T hi).mp ht] at hsize
    refine ⟨⟨i,hi⟩,fun x => x.val ε Y,by fun_prop,?_,(hF.hom hY _).mp hh⟩
    rw [set_subset hY]
    exact hsize
  · intro ha F hF
    obtain ⟨c,dc,hc⟩ := represent hF
    obtain ⟨i,W,dW,hsize,hh⟩ := ha c dc
    have hW := subset_set W dW
    refine ⟨i.val,i.property,_,(at_graph T i _).mpr rfl,_,hW,hsize,(hc.hom hW i).mpr ?_⟩
    intro s hs
    exact hh s (fun a ha => (cd_mem_compr dW).mp (hs a ha))

end
end Puente.Reading
