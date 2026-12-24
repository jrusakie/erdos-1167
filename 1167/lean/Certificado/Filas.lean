import Certificado.Terminos

/-! Initial restrictions and rows. The order used below is reverse
literal inclusion of the sets of tagged terms. -/
namespace Puente.Prepare
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {p q t x y R : M} {i j : Ic M}

def row (p : M) (i : Ic M) : M := compr (fun t => pr i.set t ε p)
def pre (p : M) (i : Ic M) : M := pick p (fun x => ∃ j : Ic M, j < i ∧ ∃ t, x = pr j.set t)
def tag (i : Ic M) (R : M) : M := send R (pr i.set)

theorem second (h : pr x t ε p) : t ε sUn (sUn p) :=
  mem_sUn.mpr ⟨upair x t,mem_sUn.mpr ⟨_,h,mem_upair.mpr (.inr rfl)⟩,mem_upair.mpr (.inr rfl)⟩

@[fun_prop] theorem row_df {p : A → M} {i : A → Ic M} (dp : Df M p) (di : Df M i) :
    Df M (fun a => row (p a) (i a)) :=
  Df.raw (p := fun a t => pr (i a).set t ε p a) (by fun_prop)
    (fun a => sUn (sUn (p a))) fun _ _ => second

@[fun_prop] theorem pre_df {p : A → M} {i : A → Ic M} (dp : Df M p) (di : Df M i) :
    Df M (fun a => pre (p a) (i a)) := by unfold pre; fun_prop

@[fun_prop] theorem tag_df {R : A → M} {i : A → Ic M} (di : Df M i) (dR : Df M R) :
    Df M (fun a => tag (i a) (R a)) := by unfold tag; fun_prop

@[simp] theorem mem_row : t ε row p i ↔ pr i.set t ε p :=
  mem_raw (by fun_prop) (sUn (sUn p)) fun _ => second

theorem mem_pre : x ε pre p i ↔ x ε p ∧ ∃ j : Ic M, j < i ∧ ∃ t, x = pr j.set t :=
  mem_pick (by fun_prop)

theorem mem_tag : x ε tag i R ↔ ∃ t, t ε R ∧ x = pr i.set t := mem_send (by fun_prop)

theorem label : i.set = j.set ↔ i = j :=
  ⟨fun h => Subtype.ext (Subtype.ext h),fun e => e ▸ rfl⟩

@[simp] theorem pr_pre : pr j.set t ε pre p i ↔ pr j.set t ε p ∧ j < i := by
  rw [mem_pre]
  simp only [pr_inj,label]
  exact and_congr_right fun _ =>
    ⟨fun ⟨_,l,_,e,_⟩ => e.symm ▸ l,fun l => ⟨_,l,t,rfl,rfl⟩⟩

@[simp] theorem pr_tag : pr j.set t ε tag i R ↔ j = i ∧ t ε R := by
  rw [mem_tag]
  simp only [pr_inj,label]
  exact ⟨fun ⟨_,h,e,g⟩ => ⟨e,g.symm ▸ h⟩,fun ⟨e,h⟩ => ⟨_,h,e,rfl⟩⟩

theorem card_tag : Ic.card (tag i R) ≤ Ic.card R := Ic.card_send (by fun_prop)

theorem pre_sub (p : M) (i : Ic M) : incl (pre p i) p := fun _ h => (mem_pre.mp h).1

theorem pre_mono (e : incl p q) (i : Ic M) : incl (pre p i) (pre q i) :=
  fun _ h => mem_pre.mpr ⟨e _ (mem_pre.mp h).1,(mem_pre.mp h).2⟩

theorem row_mono (e : incl p q) (i : Ic M) : incl (row p i) (row q i) :=
  fun _ h => mem_row.mpr (e _ (mem_row.mp h))

theorem pre_le (p : M) (e : i ≤ j) : incl (pre p i) (pre p j) := by
  intro x hx
  obtain ⟨h,a,l,t,rfl⟩ := mem_pre.mp hx
  exact pr_pre.mpr ⟨h,l.trans_le e⟩

theorem pre_pre (p : M) (e : i ≤ j) : pre (pre p j) i = pre p i := by
  apply incl.antisymm (pre_mono (pre_sub _ _) _)
  exact fun _ h => mem_pre.mpr ⟨pre_le p e _ h,(mem_pre.mp h).2⟩

theorem row_pre (p : M) (e : i < j) : row (pre p j) i = row p i := by
  apply set_ext
  simp only [mem_row,pr_pre,e,and_true,implies_true]

theorem row_pre_empty (p : M) (e : j ≤ i) : row (pre p j) i = emp := by
  apply set_ext
  simp only [mem_row,pr_pre,not_lt.mpr e,and_false,not_mem_emp,iff_self,implies_true]

theorem pre_un (p q : M) (i : Ic M) : pre (un p q) i = un (pre p i) (pre q i) := by
  apply set_ext
  intro x
  simp only [mem_pre,mem_un,or_and_right]

theorem row_un (p q : M) (i : Ic M) : row (un p q) i = un (row p i) (row q i) := by
  apply set_ext
  simp only [mem_row,mem_un,iff_self,implies_true]

theorem row_tag (i : Ic M) (R : M) : row (tag i R) i = R := by
  apply set_ext
  simp only [mem_row,pr_tag,true_and,iff_self,implies_true]

theorem pre_tag (R : M) (e : i ≤ j) : pre (tag j R) i = emp := by
  apply incl.antisymm _ (incl.empty _)
  intro x hx
  obtain ⟨h,a,l,t,rfl⟩ := mem_pre.mp hx
  exact (l.not_ge ((pr_tag.mp h).1.symm ▸ e)).elim

theorem un_empty (x : M) : un x emp = x :=
  (incl.join (incl.refl _) (incl.empty _)).antisymm (incl.left _ _)
theorem empty_un (x : M) : un emp x = x :=
  (incl.join (incl.empty _) (incl.refl _)).antisymm (incl.right _ _)

end
end Puente.Prepare
