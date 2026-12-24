import Puente.Suelo
import Transfer.Main

/-!
The names lemma over an arbitrary, possibly externally ill-founded
countable model. The same row semantics as in Erdos1167.PName is used.
The whole ternary relation must be coded in the ground model.
-/
open OAI.PartitionConsistency OAI.PartitionConsistency.ForcingQuotient
open OAI.PartitionConsistency.SetLanguage OAI.PartitionConsistency.Formula
open Erdos1167
namespace Puente.Tables
noncomputable section

variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]
  {X S : Type} [Cod M X] [Small M X] [Cod M S] [Small M S]

/-- The order on the internal type is inherited from the presented preorder.
The decision relation has an actual set of the model as its code. -/
structure Table (M P X S : Type) [SetModel M] [Cod M P] [Preorder P] [Cod M X] [Cod M S] where
  row : X → PName P S
  df : Df M (fun z : X × S × P => (row z.1).forces z.2.2 z.2.1)

def Table.data (c : Table M P X S) : Fn M (X × S × P) Prop :=
  ⟨_,c.df⟩

omit hP in
theorem Table.coded (c : Table M P X S) :
    ∃ B : M, ∀ x s p, (cd (x,s,p) : M) ε B ↔ (c.row x).forces p s := by
  exact ⟨compr (fun z : X × S × P => (c.row z.1).forces z.2.2 z.2.1),
    fun _ _ _ => cd_mem_compr c.df⟩

variable (M P X) in
def domain : M := full P (img (ck M P : X → M))

variable (X S) in
def Typed (p : P) (τ : M) : Prop :=
  Fo ![τ,domain M P X,domain M P S] p (mapsTo 0 1 2)

def Entry (p : P) (τ : M) (x : X) (s : S) : Prop :=
  MemF p (opN P (ck M P x) (ck M P s)) τ

variable {p q : P} {τ : M} {G : GenericFilter P}

theorem Typed.mono (h : Typed X S p τ) (hq : q ≤ p) : Typed X S q τ :=
  (atom M P).force_mono _ _ hq h

omit hP in
theorem Entry.mono {x : X} {s : S} (h : Entry p τ x s) (hq : q ≤ p) : Entry q τ x s :=
  MemF.mono hq h

@[fun_prop] theorem df_entry {A : Type} [Cod M A] {f : A → P} {g : A → M}
    {x : A → X} {s : A → S} (hf : Df M f) (hg : Df M g) (hx : Df M x) (hs : Df M s) :
    Df M (fun a => Entry (f a) (g a) (x a) (s a)) := by
  unfold Entry
  fun_prop

variable (X S) in
@[fun_prop] theorem df_typed {A : Type} [Cod M A] {f : A → P} {g : A → M}
    (hf : Df M f) (hg : Df M g) : Df M (fun a => Typed X S (f a) (g a)) := by
  let v : Fin 3 → A → M := ![g,fun _ => domain M P X,fun _ => domain M P S]
  have hv : ∀ i, Df M (v i) := by
    intro i
    fin_cases i
    · exact hg
    · exact Df.const _
    · exact Df.const _
  refine (force_df (mapsTo 0 1 2).toBasic hv hf).congrP fun a => ?_
  have eq : (fun i => v i a) = ![g a,domain M P X,domain M P S] := by
    funext i; fin_cases i <;> rfl
  rw [eq]
  rfl

section
variable [hG : Fact (Gen M G)]

theorem typed_truth :
    IsMap (vl G τ) (ckN M G X) (ckN M G S) ↔ ∃ p, Gm G p ∧ Typed X S p τ := by
  let v : Fin 3 → M := ![τ,domain M P X,domain M P S]
  exact (rd_mapsTo' (vl G ∘ v) 0 1 2).symm.trans (tr hG.out (mapsTo 0 1 2) v)

theorem entry_truth {x : X} {s : S} :
    pr (vl G (ck M P x)) (vl G (ck M P s)) ε vl G τ ↔ ∃ p, Gm G p ∧ Entry p τ x s := by
  rw [pr_vl]
  exact vl_mem_vl

theorem Typed.realize (h : Typed X S p τ) (hp : Gm G p) :
    IsMap (vl G τ) (ckN M G X) (ckN M G S) := typed_truth.mpr ⟨p,hp,h⟩

theorem Entry.realize {x : X} {s : S} (h : Entry p τ x s) (hp : Gm G p) :
    pr (vl G (ck M P x)) (vl G (ck M P s)) ε vl G τ := entry_truth.mpr ⟨p,hp,h⟩
end

variable [Countable M]

theorem Typed.unique (h : Typed X S p τ) (hq : q ≤ p) {x : X} {s t : S}
    (hs : Entry q τ x s) (ht : Entry q τ x t) : s = t := by
  obtain ⟨G,hg,hG⟩ := exists_gen M q
  have : Fact (Gen M G) := ⟨hG⟩
  have hf := h.realize (hg.up hq)
  exact ck_inj (hf.uniq (mem_ckN.mpr ⟨x,rfl⟩) (hs.realize hg) (ht.realize hg))

theorem Typed.dense (h : Typed X S p τ) (x : X) (hq : q ≤ p) :
    ∃ r ≤ q, ∃ s : S, Entry r τ x s := by
  obtain ⟨G,hg,hG⟩ := exists_gen M q
  have : Fact (Gen M G) := ⟨hG⟩
  have hf := h.realize (hg.up hq)
  have hx : vl G (ck M P x) ε ckN M G X := mem_ckN.mpr ⟨x,rfl⟩
  obtain ⟨y,hy,_⟩ := hf.tot _ hx
  obtain ⟨s,rfl⟩ := mem_ckN.mp (hf.ran _ _ hx hy)
  obtain ⟨v,hv,he⟩ := entry_truth.mp hy
  obtain ⟨r,_,hr,hrv⟩ := hg.dir hv
  exact ⟨r,hr,s,he.mono hrv⟩

/-- All rows at once, using a definable default *only* off the compatible
region. No assumption of an inhabitant of X or S, and no global typing. -/
theorem simultaneous (h : Typed X S p τ) :
    ∃ c : Table M P X S, ∀ x q, q ≤ p → ∀ s,
      (c.row x).forces q s ↔ Entry q τ x s := by
  classical
  by_cases hx : Nonempty X
  · obtain ⟨_,_,d,_⟩ := h.dense (Classical.choice hx) le_rfl
    let D : X → P → S → Prop := fun x q s => q ≤ p ∧ Entry q τ x s
    obtain ⟨c,hc,_⟩ := exists_name_of_table p d D (fun _ _ _ hd => hd.1)
      (fun _ _ _ _ hr hd => ⟨hr.trans hd.1,hd.2.mono hr⟩)
      (fun _ _ _ _ hs ht => h.unique hs.1 hs.2 ht.2) (fun x q hq => by
        obtain ⟨r,hr,s,hs⟩ := h.dense x hq
        exact ⟨r,hr,s,hr.trans hq,hs⟩)
    have df : Df M (fun z : X × S × P => (c z.1).forces z.2.2 z.2.1) := by
      simp only [hc,D]
      fun_prop
    refine ⟨⟨c,df⟩,fun x q hq s => ?_⟩
    exact (hc x q s).trans ⟨fun hs => hs.elim And.right
      (fun hd => (hd.1 ⟨q,le_rfl,hq⟩).elim),fun he => Or.inl ⟨hq,he⟩⟩
  · let c : X → PName P S := fun x => (hx ⟨x⟩).elim
    have df : Df M (fun z : X × S × P => (c z.1).forces z.2.2 z.2.1) :=
      (Df.const False).congrP fun z => (hx ⟨z.1⟩).elim
    exact ⟨⟨c,df⟩,fun x => (hx ⟨x⟩).elim⟩

def Corresponds (p : P) (c : Table M P X S) (τ : M) : Prop :=
  ∀ q ≤ p, ∀ x s, (c.row x).Val q s ↔ Entry q τ x s

theorem cover (h : Typed X S p τ) : ∃ c : Table M P X S, Corresponds p c τ := by
  obtain ⟨c,hc⟩ := simultaneous h
  refine ⟨c,fun q hq x s => ⟨fun hv => ?_,fun he => PName.val_of_forces ((hc _ _ hq _).mpr he)⟩⟩
  refine MemF.dense fun r hr => ?_
  obtain ⟨t,ht,u,hu⟩ := (c.row x).dense r
  have e := hv t (ht.trans hr) u hu
  subst u
  exact ⟨t,ht,(hc x t (ht.trans (hr.trans hq)) s).mp hu⟩

end
end Puente.Tables
