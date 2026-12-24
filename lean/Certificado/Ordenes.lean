import Puente.Ordinales
import Puente.GCH

/-!
Von Neumann collapse of an arbitrary internally well-ordered set.
All order arguments use definable induction or internal recursion.
No well-foundedness or standardness assumption is used.
-/
namespace Puente
noncomputable section
variable {M : Type} [SetModel M] {α β γ : Type} [Cod M α] [Cod M β] [Cod M γ]

def slice (p : α → Prop) (f : α → β) : M :=
  compr (fun b => ∃ a, p a ∧ b = f a)

theorem slice_ex [Small M α] {p : α → Prop} {f : α → β} (dp : Df M p) (df : Df M f) :
    ∃ B : M, ∀ x, x ε B ↔ ∃ b, x = cd b ∧ ∃ a, p a ∧ b = f a := by
  refine compr_ex (p := fun b => ∃ a, p a ∧ b = f a) (by fun_prop) (img f) ?_
  rintro _ ⟨a,_,rfl⟩
  exact (mem_img df).mpr ⟨a,rfl⟩

theorem mem_slice [Small M α] {p : α → Prop} {f : α → β} (dp : Df M p) (df : Df M f)
    {x : M} : x ε slice p f ↔ ∃ a, p a ∧ x = cd (f a) := by
  unfold slice
  rw [mem_compr' (slice_ex dp df)]
  exact ⟨fun ⟨_,h,a,ha,e⟩ => ⟨a,ha,e ▸ h⟩,fun ⟨a,h,e⟩ => ⟨_,e,a,h,rfl⟩⟩

@[fun_prop] theorem Df.slice [Small M α] {p : γ → α → Prop} {f : γ → α → β}
    (dp : Df M (fun z : γ × α => p z.1 z.2)) (df : Df M (fun z : γ × α => f z.1 z.2)) :
    Df M (fun c => (Puente.slice (p c) (f c) : M)) :=
  Df.compr' (p := fun c b => ∃ a, p c a ∧ b = f c a) (by fun_prop)
    fun c => slice_ex (dp.sec c) (df.sec c)

/-- A definable copy as a genuine ordinal of the model, with the exact
initial segment at every point. -/
theorem WO.collapse [Small M α] {r : α → α → Prop} (hr : WO M r) :
    ∃ (o : Od M) (f : α → M), Df M f ∧ Function.Injective f ∧
      (∀ x, x ε o.val ↔ ∃ a, x = f a) ∧ (∀ b x, x ε f b ↔ ∃ a, r a b ∧ x = f a) := by
  classical
  have dr := hr.df
  obtain ⟨f,df,hf⟩ := hr.rec_ex (emp : M)
    (H := fun a g => slice (fun b => r b a) g)
    (Df.slice (p := fun (z : α × Fn M α M) b => r b z.1) (f := fun z b => z.2 b)
      (dr.comp (f := fun z : (α × Fn M α M) × α => (z.2,z.1.1)) (by fun_prop)) (by fun_prop))
  have eq : ∀ b x, x ε f b ↔ ∃ a, r a b ∧ x = f a := by
    intro b x
    obtain ⟨dd,e⟩ := hf b
    change f b = slice (fun a => r a b) (cut r emp b f) at e
    rw [e,mem_slice (hr.df' Df.id (Df.const b)) dd]
    exact exists_congr fun a => and_congr_right fun ha => by simp [cut,ha,cd_self]
  have lt : ∀ a b, r a b → f a ε f b := fun a b h => (eq b _).mpr ⟨a,h,rfl⟩
  have inj : Function.Injective f := by
    intro a b h
    rcases hr.tri a b with l|e|g
    · exact (mem_irrefl (f b) (by have h' := lt a b l; rwa [h] at h')).elim
    · exact e
    · exact (mem_irrefl (f a) (by have h' := lt b a g; rwa [h.symm] at h')).elim
  have rg : ∀ x, x ε img f ↔ ∃ a, x = f a := fun _ => mem_img df
  refine ⟨⟨img f,?_,?_⟩,f,df,inj,rg,eq⟩
  · intro y hy z hz
    obtain ⟨a,rfl⟩ := (rg y).mp hy
    obtain ⟨b,_,rfl⟩ := (eq a _).mp hz
    exact (rg _).mpr ⟨b,rfl⟩
  · intro y hy z hz u hu
    obtain ⟨a,rfl⟩ := (rg y).mp hy
    obtain ⟨b,hb,rfl⟩ := (eq a _).mp hz
    obtain ⟨c,hc,rfl⟩ := (eq b _).mp hu
    exact lt _ _ (hr.trans hc hb)

theorem Emb.ordinal [Small M α] : ∃ o : Od M, Emb M α (El o.val) := by
  obtain ⟨_,hr⟩ := exists_WO (α := α) (M := M)
  obtain ⟨o,f,df,hi,rg,_⟩ := hr.collapse
  exact ⟨o,fun a => ⟨f a,(rg _).mpr ⟨a,rfl⟩⟩,by fun_prop,fun _ _ h =>
    hi (congrArg Subtype.val h)⟩

theorem Emb.of_subset {a b : M} (h : ∀ x, x ε a → x ε b) : Emb M (El a) (El b) :=
  ⟨fun x => ⟨x.1,h _ x.2⟩,by fun_prop,fun _ _ e => Subtype.ext (congrArg (@Subtype.val M (fun x => x ε b)) e)⟩

theorem Od.mono {a b : Od M} (h : a ≤ b) : Emb M (El a.val) (El b.val) :=
  h.eq_or_lt.elim (fun e => e ▸ Emb.refl _) (fun e => Emb.of_subset (b.2.1 _ e))

theorem Od.order (a : Od M) : WO M (fun x y : El a.val => x.1 ε y.1) :=
  Od.wo.pull (f := fun x : El a.val => ⟨x.val,a.2.mem x.2⟩)
    (by fun_prop) (fun _ _ e => Subtype.ext (congrArg (@Subtype.val M On) e))

end
end Puente
