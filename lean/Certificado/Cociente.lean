import Certificado.Preservacion

/-!
Genericity from meeting the coded dense sets, restriction of a generic,
and the quotient dense set criterion. No transitivity or well-foundedness.
-/
namespace Puente
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section

variable {M A P : Type} [SetModel M] [Cod M A] [Cod M P] [Small M P] [Preorder P] [DfOrder M P]

theorem Gen.of_meet {G : GenericFilter P} (d : ∀ D : P → Prop, Df M D →
    (∀ p, ∃ q, q ≤ p ∧ D q) → ∃ p, Gm G p ∧ D p) : Gen M G := by
  refine ⟨⟨fun n φ v => d _ ?_ ((atom M P).decisions_dense φ v),
    fun n φ v => d _ ?_ ((atom M P).witnesses_dense φ v)⟩,d⟩
  · exact (force_df (P := P) φ (v := fun i (_ : P) => v i) (f := id) (fun i => by fun_prop)
      (by fun_prop)).or (force_df (P := P) (.neg φ) (v := fun i (_ : P) => v i) (f := id)
        (fun i => by fun_prop) (by fun_prop))
  · refine Df.or (Df.ex ?_) (force_df (P := P) (.neg (.ex φ)) (v := fun i (_ : P) => v i)
      (f := id) (fun i => by fun_prop) (by fun_prop))
    refine (force_df (P := P) φ (γ := P × M) (v := Fin.snoc (fun i _ => v i) (fun z => z.2))
      (f := fun z => z.1) (fun i => ?_) (by fun_prop)).congr fun z => ?_
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; fun_prop
      · simp only [Fin.snoc_castSucc]; fun_prop
    · congr 1; funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem Gen.avoid {G : GenericFilter P} (h : Gen M G) {D : P → Prop} (d : Df M D)
    (n : ∀ p, Gm G p → ¬D p) : ∃ p, Gm G p ∧ ∀ q, q ≤ p → ¬D q := by
  obtain ⟨p,hp,e⟩ := h.meet (fun p => D p ∨ ∀ q, q ≤ p → ¬D q) (by fun_prop) fun p => by
    by_cases w : ∃ q, q ≤ p ∧ D q
    · obtain ⟨q,l,a⟩ := w
      exact ⟨q,l,.inl a⟩
    · exact ⟨p,le_rfl,.inr fun q l a => w ⟨q,l,a⟩⟩
  exact ⟨p,hp,e.resolve_left (n p hp)⟩

namespace Prepare.Schedule
variable {c : Schedule M}

@[ext] structure Low (c : Schedule M) where
  val : M
  property : val ε c.L c.last

instance : Cod M c.Low := via M (fun p : c.Low => (⟨p.val,p.property⟩ : El (c.L c.last)))
  ⟨fun _ _ h => Low.ext (congrArg (fun z : El (c.L c.last) => z.val) h),
    fun p => ⟨⟨p.val,p.property⟩,rfl⟩⟩

instance : Small M c.Low := Small.of_mem (c.L c.last) fun p => p.property

instance : PartialOrder c.Low where
  le p q := incl q.val p.val
  le_refl _ := incl.refl _
  le_trans _ _ _ a b := b.trans a
  le_antisymm _ _ a b := Low.ext (b.antisymm a)

@[fun_prop] theorem low_df {x : A → c.Low} (d : Df M x) : Df M (fun a => (x a).val) := d
@[fun_prop] theorem low_mk {x : A → M} (d : Df M x) (h : ∀ a, x a ε c.L c.last) :
    Df M (fun a => (⟨x a,h a⟩ : c.Low)) := d

instance : DfOrder M c.Low where
  le' := by change Df M (fun z : c.Low × c.Low => incl z.2.val z.1.val); fun_prop

def cut (p : c.Cond) : c.Low := ⟨pre p.val c.k,p.property.below c.last⟩
def embed (r : c.Low) : c.Cond := ⟨r.val,low_valid r.property⟩

@[fun_prop] theorem cut_df {p : A → c.Cond} (d : Df M p) : Df M (fun a => cut (p a)) := by
  unfold cut; fun_prop
@[fun_prop] theorem embed_df {p : A → c.Low} (d : Df M p) : Df M (fun a => embed (p a)) := d

@[simp] theorem cut_embed (r : c.Low) : cut (embed r) = r := Low.ext (low_eq r.property)
theorem cut_mono {p q : c.Cond} (e : p ≤ q) : cut p ≤ cut q := pre_mono e _
theorem below_cut (p : c.Cond) : p ≤ embed (cut p) := pre_sub _ _

theorem refine_cut (p : c.Cond) (r : c.Low) (l : r ≤ cut p) :
    ∃ q, q ≤ p ∧ cut q = r := by
  refine ⟨⟨_,p.property.fill r.property l⟩,incl.left _ _,Low.ext ?_⟩
  change pre (un p.val r.val) c.last.val = r.val
  rw [pre_un,low_eq r.property]
  exact (incl.join l (incl.refl _)).antisymm (incl.right _ _)

def lowerFilter (G : GenericFilter c.Cond) : GenericFilter c.Low where
  carrier := {r | Gm G (embed r)}
  lower' := fun _ _ h g => Gm.up g h
  nonempty' := by
    obtain ⟨p,e⟩ := Gm.ne G
    exact ⟨cut p,e.up (below_cut p)⟩
  directed' := by
    intro r hr s hs
    obtain ⟨p,hp,h1,h2⟩ := Gm.dir (show Gm G (embed r) from hr) hs
    exact ⟨cut p,hp.up (below_cut p),(cut_mono h1).trans_eq (cut_embed r),
      (cut_mono h2).trans_eq (cut_embed s)⟩

theorem projected {G : GenericFilter c.Cond} {p : c.Cond} (g : Gm G p) :
    Gm (lowerFilter G) (cut p) := g.up (below_cut p)

theorem lower_gen {G : GenericFilter c.Cond} (hG : Gen M G) : Gen M (lowerFilter G) := by
  apply Gen.of_meet
  intro D d e
  obtain ⟨p,hp,h⟩ := hG.meet (fun p => D (cut p)) (by fun_prop) fun p => by
    obtain ⟨r,l,g⟩ := e (cut p)
    obtain ⟨q,w,u⟩ := refine_cut p r l
    exact ⟨q,w,u.symm ▸ g⟩
  exact ⟨_,projected hp,h⟩

end Prepare.Schedule
end
end Puente
