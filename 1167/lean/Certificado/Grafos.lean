import Certificado.Valores

/-!
Inverse translation. The graph name is defined by separation from the image
of a ground product. This part adapts the ordered-pair construction in
Puente.Df.gen₂ (jrusakie/erdos-1176 aebbeadb, Apache 2.0) to return the
name itself. The generic readings yield forced equality of whole graphs.
-/
open OAI.PartitionConsistency OAI.PartitionConsistency.ForcingQuotient
open OAI.PartitionConsistency.SetLanguage
open Erdos1167
namespace Puente.Tables
noncomputable section

variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]
  {X S : Type} [Cod M X] [Small M X] [Cod M S] [Small M S]
  {G : GenericFilter P} {p : P} {τ : M}

def Table.graph (c : Table M P X S) : M :=
  nm fun π r => ∃ x s, π = opN P (ck M P x) (ck M P s) ∧ (c.row x).forces r s

omit hP in
theorem Table.children (c : Table M P X S) {π : M} {r : P} :
    Ch c.graph π r ↔ ∃ x s, π = opN P (ck M P x) (ck M P s) ∧ (c.row x).forces r s := by
  let R : M → P → Prop := fun π r =>
    ∃ x s, π = opN P (ck M P x) (ck M P s) ∧ (c.row x).forces r s
  have hR : Df M (fun z : M × P => R z.1 z.2) := by
    have H := c.df.comp (f := fun z : ((M × P) × X) × S => (z.1.2,z.2,z.1.1.2)) (by fun_prop)
    fun_prop
  refine ch_nm hR (img (fun z : X × S => opN P (ck M P z.1) (ck M P z.2))) ?_
  rintro _ _ ⟨x,s,rfl,_⟩
  exact (mem_img (by fun_prop)).mpr ⟨(x,s),rfl⟩

section
variable [hG : Fact (Gen M G)]

theorem Table.graph_mem (c : Table M P X S) {z : Ext M G} :
    z ε vl G c.graph ↔ ∃ x s, c.Hit G x s ∧ z = pr (vl G (ck M P x)) (vl G (ck M P s)) := by
  rw [mem_vl]
  constructor
  · rintro ⟨π,r,hπ,hr,rfl⟩
    obtain ⟨x,s,rfl,hxs⟩ := c.children.mp hπ
    exact ⟨x,s,⟨r,hr,hxs⟩,(pr_vl _ _).symm⟩
  · rintro ⟨x,s,⟨r,hr,hrs⟩,rfl⟩
    exact ⟨_,r,c.children.mpr ⟨x,s,rfl,hrs⟩,hr,pr_vl _ _⟩

theorem Table.graph_edge (c : Table M P X S) {x : X} {s : S} :
    pr (vl G (ck M P x)) (vl G (ck M P s)) ε vl G c.graph ↔ c.Hit G x s := by
  rw [c.graph_mem]
  constructor
  · rintro ⟨y,t,h,he⟩
    obtain ⟨hx,hs⟩ := pr_inj.mp he
    rw [ck_inj hx,ck_inj hs]
    exact h
  · exact fun h => ⟨x,s,h,rfl⟩

theorem Table.graph_value (c : Table M P X S) (F : New M G X S)
    (h : ∀ x s, c.Hit G x s ↔ s = dn (F (up x))) : vl G c.graph = cd F := by
  apply set_ext
  intro z
  rw [c.graph_mem,mem_code]
  constructor
  · rintro ⟨x,s,hxs,rfl⟩
    rw [(h x s).mp hxs]
    exact ⟨up x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨dn x,dn (F x),(h _ _).mpr rfl,rfl⟩

theorem Table.graph_map (c : Table M P X S) :
    IsMap (vl G c.graph) (ckN M G X) (ckN M G S) := by
  obtain ⟨F,hF⟩ := c.value (G := G)
  rw [c.graph_value F hF]
  exact map_of_new F

end

variable [Countable M]

theorem typed_of_generics
    (h : ∀ (G : GenericFilter P) [Fact (Gen M G)], Gm G p →
      IsMap (vl G τ) (ckN M G X) (ckN M G S)) : Typed X S p τ := by
  refine force_dense (mapsTo 0 1 2).toBasic fun q hq => ?_
  obtain ⟨G,hg,hG⟩ := exists_gen M q
  have : Fact (Gen M G) := ⟨hG⟩
  obtain ⟨v,hv,he⟩ := typed_truth.mp (h G (hg.up hq))
  obtain ⟨r,_,hr,hrv⟩ := hg.dir hv
  exact ⟨r,hr,he.mono hrv⟩

theorem Table.graph_typed (c : Table M P X S) (p : P) : Typed X S p c.graph :=
  typed_of_generics fun _ _ _ => c.graph_map

theorem present (c : Table M P X S) (p : P) : Corresponds p c c.graph := by
  intro q _ x s
  constructor
  · intro h
    refine MemF.dense fun r hr => ?_
    obtain ⟨t,ht,u,hu⟩ := (c.row x).dense r
    have e := h _ (ht.trans hr) _ hu
    subst u
    exact ⟨t,ht,MemF.of_ch (c.children.mpr ⟨x,s,rfl,hu⟩) le_rfl⟩
  · intro he r hr u hu
    obtain ⟨G,hg,hG⟩ := exists_gen M r
    have : Fact (Gen M G) := ⟨hG⟩
    exact Table.hit_unique ⟨r,hg,hu⟩ (c.graph_edge.mp (he.realize (hg.up hr)))

theorem typed_ext {σ : M} (hτ : Typed X S p τ) (hσ : Typed X S p σ)
    (e : ∀ q ≤ p, ∀ x : X, ∀ s : S, Entry q τ x s ↔ Entry q σ x s) : EqF p τ σ := by
  refine EqF.dense fun q hq => ?_
  obtain ⟨G,hg,hG⟩ := exists_gen M q
  have : Fact (Gen M G) := ⟨hG⟩
  have hp := hg.up hq
  obtain ⟨F,hF⟩ := new_of_map (hτ.realize hp)
  obtain ⟨H,hH⟩ := new_of_map (hσ.realize hp)
  have he : F = H := by
    apply Fn.ext'
    intro x
    have hx : (cd (x,F x) : Ext M G) ε cd F := mem_cd_fn.mpr rfl
    rw [← hF,cd_pair,cd_ck,cd_ck] at hx
    obtain ⟨v,hv,hv'⟩ := entry_truth.mp hx
    obtain ⟨t,ht,htv,htp⟩ := hv.dir hp
    have hm := ((e t htp _ _).mp (hv'.mono htv)).realize ht
    rw [hH] at hm
    exact mem_cd_fn.mp hm
  obtain ⟨v,hv,heq⟩ := vl_eq.mp (hF.trans (he ▸ hH.symm : (cd F : Ext M G) = vl G σ))
  obtain ⟨r,_,hr,hrv⟩ := hg.dir hv
  exact ⟨r,hr,heq.mono hrv⟩

/-- An arbitrary name typed only at p is forced equal at p to the graph
made from one simultaneous, ground-coded family of rows. -/
theorem local_graph (h : Typed X S p τ) :
    ∃ c : Table M P X S, EqF p τ c.graph ∧ Corresponds p c τ := by
  obtain ⟨c,hc⟩ := cover h
  refine ⟨c,typed_ext h (c.graph_typed p) ?_,hc⟩
  exact fun q hq x s => (hc q hq x s).symm.trans (present c p q hq x s)

end
end Puente.Tables
