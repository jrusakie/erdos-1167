import Certificado.Tablas

/-!
The extension functions are exactly values of the coded tables. In particular
the target of surjectivity is Fn of the **extension**, not Fn of the ground
model, and not the full external function space of a countable structure.
-/
open OAI.PartitionConsistency OAI.PartitionConsistency.ForcingQuotient
open Erdos1167
namespace Puente.Tables
noncomputable section

variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]
  {X S : Type} [Cod M X] [Small M X] [Cod M S] [Small M S]
  {G : GenericFilter P} [hG : Fact (Gen M G)]

def Table.Hit (c : Table M P X S) (G : GenericFilter P) (x : X) (s : S) : Prop :=
  ∃ p, Gm G p ∧ (c.row x).forces p s

omit [Small M P] hP [Small M X] [Small M S] hG in
theorem Table.hit_unique {c : Table M P X S} {x : X} {s t : S}
    (hs : c.Hit G x s) (ht : c.Hit G x t) : s = t := by
  obtain ⟨p,hp,hs⟩ := hs
  obtain ⟨q,hq,ht⟩ := ht
  obtain ⟨r,_,hr,hr'⟩ := hp.dir hq
  exact (c.row x).func ((c.row x).mono hr hs) ((c.row x).mono hr' ht)

omit [Small M X] [Small M S] in
theorem Table.hit_exists (c : Table M P X S) (x : X) : ∃ s, c.Hit G x s := by
  have d : Df M (fun p : P => ∃ s, (c.row x).forces p s) := by
    have H : Df M (fun z : P × S => (c.row x).forces z.1 z.2) :=
      c.df.comp (f := fun z : P × S => (x,z.2,z.1)) (by fun_prop)
    fun_prop
  obtain ⟨p,hp,s,hs⟩ := hG.out.meet _ d (c.row x).dense
  exact ⟨s,p,hp,hs⟩

abbrev New (M : Type) [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P]
    [DfOrder M P] (G : GenericFilter P) [Fact (Gen M G)] (X S : Type)
    [Cod M X] [Small M X] [Cod M S] [Small M S] :=
  Fn (Ext M G) (Ck M G X) (Ck M G S)

/-- The graph predicate is definable in the extension by a ground name.
The choice of values is justified by uniqueness, not by external closure. -/
theorem Table.value (c : Table M P X S) :
    ∃ F : New M G X S, ∀ x s, c.Hit G x s ↔ s = dn (F (up x)) := by
  choose f hf using fun x : X => c.hit_exists (G := G) x
  have eq : ∀ x s, c.Hit G x s ↔ s = f x :=
    fun x s => ⟨fun h => hit_unique h (hf x),fun h => h.symm ▸ hf x⟩
  let g : Ck M G X → Ck M G S := fun x => up (f (dn x))
  have hg : Df (Ext M G) g := by
    refine Df.of_unique (p := fun x s => c.Hit G (dn x) (dn s)) ?_ ?_
    · exact Df.gen₂ (S := fun x s p => (c.row x).forces p s) c.df
    · intro x s
      exact (eq (dn x) (dn s)).trans ⟨fun h => Ck.ext h,fun h => congrArg dn h⟩
  exact ⟨⟨g,hg⟩,eq⟩

theorem mem_code {N : Type} [SetModel N] {A B : Type} [Cod N A] [Small N A] [Cod N B]
    {F : Fn N A B} {z : N} :
    z ε cd F ↔ ∃ x, z = pr (cd x) (cd (F x)) := mem_img (fn_code_df F)

theorem map_of_new (F : New M G X S) : IsMap (cd F) (ckN M G X) (ckN M G S) := by
  constructor
  · intro z hz
    obtain ⟨x,rfl⟩ := mem_code.mp hz
    exact ⟨_,_,mem_ckN.mpr ⟨dn x,rfl⟩,rfl⟩
  · intro x hx
    obtain ⟨a,rfl⟩ := mem_ckN.mp hx
    refine ⟨cd (F (up a)),(mem_code (F := F)).mpr ⟨up a,rfl⟩,?_⟩
    intro z hz
    obtain ⟨y,hy⟩ := mem_code.mp hz
    obtain ⟨he,hz'⟩ := pr_inj.mp hy
    have e : up a = y := cd_inj.mp he
    exact hz'.trans (congrArg (fun t => cd (F t)) e.symm)
  · intro x y _ hy
    obtain ⟨a,ha⟩ := mem_code.mp hy
    rw [(pr_inj.mp ha).2]
    exact mem_ckN.mpr ⟨dn (F a),rfl⟩

/-- No spurious map objects occur in the range of a bounded quantifier. -/
theorem new_of_map {z : Ext M G} (h : IsMap z (ckN M G X) (ckN M G S)) :
    ∃ F : New M G X S, z = cd F := by
  have ht : ∀ x : Ck M G X, ∃ s : Ck M G S, pr (cd x) (cd s) ε z := by
    intro x
    have hx : (cd x : Ext M G) ε ckN M G X := mem_ckN.mpr ⟨dn x,rfl⟩
    obtain ⟨y,hy,_⟩ := h.tot _ hx
    obtain ⟨s,rfl⟩ := mem_ckN.mp (h.ran _ _ hx hy)
    exact ⟨up s,hy⟩
  choose f hf using ht
  have df : Df (Ext M G) f := by
    refine Df.of_unique (p := fun x s => pr (cd x) (cd s) ε z) (by fun_prop) ?_
    intro x s
    exact ⟨fun hs => cd_inj.mp (h.uniq (mem_ckN.mpr ⟨dn x,rfl⟩) hs (hf x)),
      fun e => e.symm ▸ hf x⟩
  let F : New M G X S := ⟨f,df⟩
  refine ⟨F,set_ext fun t => ?_⟩
  rw [mem_code]
  constructor
  · intro ht'
    obtain ⟨x,y,hx,rfl⟩ := h.dom t ht'
    obtain ⟨a,rfl⟩ := mem_ckN.mp hx
    exact ⟨up a,congrArg (pr _) (h.uniq hx ht' (hf (up a)))⟩
  · rintro ⟨x,rfl⟩
    exact hf x

/-- Every new internal function, including one not coded by any old
function, has a single ground table. The construction also exhibits a
local condition where its ordinary name is known to have the right type. -/
theorem onto [Countable M] (F : New M G X S) :
    ∃ (τ : M) (p : P) (c : Table M P X S),
      Gm G p ∧ Typed X S p τ ∧ (cd F : Ext M G) = vl G τ ∧
      ∀ x s, c.Hit G x s ↔ s = dn (F (up x)) := by
  obtain ⟨τ,he⟩ := vl_surj (cd F : Ext M G)
  have ht := map_of_new F
  rw [he] at ht
  obtain ⟨p,hp,hτ⟩ := typed_truth.mp ht
  obtain ⟨c,hc⟩ := simultaneous hτ
  refine ⟨τ,p,c,hp,hτ,he,fun x s => ?_⟩
  have aux : c.Hit G x s ↔ pr (vl G (ck M P x)) (vl G (ck M P s)) ε vl G τ := by
    rw [entry_truth]
    constructor
    · rintro ⟨q,hq,hq'⟩
      obtain ⟨r,hr,hrq,hrp⟩ := hq.dir hp
      exact ⟨r,hr,(hc x r hrp s).mp ((c.row x).mono hrq hq')⟩
    · rintro ⟨q,hq,hq'⟩
      obtain ⟨r,hr,hrq,hrp⟩ := hq.dir hp
      exact ⟨r,hr,(hc x r hrp s).mpr (hq'.mono hrq)⟩
  rw [aux,← he]
  exact (mem_cd_fn (M := Ext M G) (F := F) (a := up x) (b := up s)).trans
    ⟨fun h => congrArg dn h,fun h => Ck.ext h⟩

end
end Puente.Tables
