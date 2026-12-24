import Certificado.Filas

/-!
Easton iteration as a set. Form the set of lower conditions at a stage
from the actual preceding sets by internal well-ordered recursion.
-/
namespace Puente.Prepare
noncomputable section

variable {M A : Type} [SetModel M] [Cod M A]

structure Schedule (M : Type) [SetModel M] where
  k : Ic M
  high : k.Inacc
  low : Ic M
  lt : low < k
  depth : ℕ

namespace Schedule
variable (c : Schedule M)

def active (i : Ic M) := c.low < i ∧ i ≤ c.k ∧ i.Inacc

instance : Fact (Df M c.active) := ⟨by unfold active; fun_prop⟩
abbrev J := {i : Ic M // c.active i}
instance : Small M c.J :=
  Small.of_mem c.k.succ.set fun i => Ic.lt_def.mp (Ic.lt_succ_iff.mpr i.property.2.1)

def last : c.J := ⟨c.k,c.lt,le_rfl,c.high⟩

theorem upper (i : c.J) : i ≤ c.last := i.property.2.1
theorem inacc (i : c.J) : i.val.Inacc := i.property.2.2
def W (i : c.J) := coords c.depth i.val.set

@[fun_prop] theorem W_df {i : A → c.J} (di : Df M i) : Df M (fun a => c.W (i a)) := by
  unfold W
  fun_prop

def Pass (l : Fn M c.J M) (p : M) (i : c.J) :=
  Ic.card (pre p i.val) < i.val ∧ Allowed i.val.set (l i) (c.W i) (pre p i.val) (row p i.val)

def Run (l : Fn M c.J M) (d : c.J → Prop) (p : M) :=
  (∀ a, a ε p → ∃ i : c.J, d i ∧ ∃ t, a = pr i.val.set t) ∧
  ∀ i, d i → c.Pass l p i

def Start (l : Fn M c.J M) (j : c.J) (p : M) :=
  c.Run l (fun i => i < j) p ∧ Ic.card p < j.val

@[fun_prop] theorem pass_df {l : A → Fn M c.J M} {p : A → M} {i : A → c.J}
    (dl : Df M l) (dp : Df M p) (di : Df M i) : Df M (fun a => c.Pass (l a) (p a) (i a)) := by
  unfold Pass
  fun_prop

@[fun_prop] theorem run_df {l : A → Fn M c.J M} {d : A → c.J → Prop} {p : A → M}
    (dl : Df M l) (dd : Df M (fun z : A × c.J => d z.1 z.2)) (dp : Df M p) :
    Df M (fun a => c.Run (l a) (d a) (p a)) := by
  unfold Run
  fun_prop

@[fun_prop] theorem start_df {l : A → Fn M c.J M} {j : A → c.J} {p : A → M}
    (dl : Df M l) (dj : Df M j) (dp : Df M p) :
    Df M (fun a => c.Start (l a) (j a) (p a)) := by
  unfold Start
  fun_prop

def alphabet (l : Fn M c.J M) (i : c.J) := tag i.val (pool (l i) (c.W i))

@[fun_prop] theorem alphabet_df {l : A → Fn M c.J M} {i : A → c.J} (dl : Df M l)
    (di : Df M i) : Df M (fun a => c.alphabet (l a) (i a)) := by unfold alphabet; fun_prop

theorem letter {l : Fn M c.J M} {p a : M} {d : c.J → Prop} (h : c.Run l d p) (e : a ε p) :
    ∃ i, d i ∧ a ε c.alphabet l i := by
  obtain ⟨i,hi,t,rfl⟩ := h.1 _ e
  exact ⟨i,hi,pr_tag.mpr ⟨rfl,(h.2 _ hi).2.1 _ (mem_row.mpr e)⟩⟩

def book (l : Fn M c.J M) : M := pow (sUn (img (c.alphabet l)))

theorem bounded {l : Fn M c.J M} {d : c.J → Prop} {p : M} (h : c.Run l d p) : p ε c.book l := by
  apply mem_pow.mpr
  intro a ha
  obtain ⟨i,_,e⟩ := c.letter h ha
  exact mem_sUn.mpr ⟨_,(mem_img (by fun_prop : Df M (c.alphabet l))).mpr ⟨i,rfl⟩,e⟩

def stage (j : c.J) (l : Fn M c.J M) : M := compr (c.Start l j)

theorem mem_stage {j : c.J} {l : Fn M c.J M} {p : M} :
    p ε c.stage j l ↔ c.Start l j p :=
  mem_raw (by fun_prop) (c.book l) fun _ h => c.bounded h.1

theorem stage_df : Df M (fun z : c.J × Fn M c.J M => c.stage z.1 z.2) :=
  Df.raw (p := fun z : c.J × Fn M c.J M => c.Start z.2 z.1)
    (by fun_prop) (fun z => c.book z.2) fun _ _ h => c.bounded h.1

theorem congr {l r : Fn M c.J M} {j : c.J} (e : ∀ i, i < j → l i = r i) (p : M) :
    c.Start l j p ↔ c.Start r j p := by
  unfold Start Run Pass
  exact and_congr_left fun _ => and_congr_right fun _ =>
    forall_congr' fun i => imp_congr_right fun h => by rw [e i h]

theorem construct : ∃ l : Fn M c.J M, ∀ j p, p ε l j ↔ c.Start l j p := by
  obtain ⟨f,df,hf⟩ := (IWO.wo (M := M) (α := c.J)).rec_ex (emp : M) (H := c.stage) c.stage_df
  refine ⟨⟨f,df⟩,fun j p => ?_⟩
  obtain ⟨d,e⟩ := hf j
  change p ε f j ↔ _
  rw [e,c.mem_stage]
  apply c.congr
  intro i hi
  simp [cut,hi]

def L := c.construct.choose
theorem lower {i : c.J} {p : M} : p ε c.L i ↔ c.Start c.L i p := c.construct.choose_spec _ _

def Valid (p : M) := c.Run c.L (fun _ => True) p

@[fun_prop] theorem valid_df {p : A → M} (dp : Df M p) : Df M (fun a => c.Valid (p a)) := by
  unfold Valid
  fun_prop

def poset : M := compr c.Valid
theorem mem {p : M} : p ε c.poset ↔ c.Valid p := mem_raw (by fun_prop) (c.book c.L) fun _ => c.bounded

end Schedule
end
end Puente.Prepare
