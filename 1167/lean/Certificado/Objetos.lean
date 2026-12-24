import Certificado.Finitos

/-!
Arbitrary internal sets as types, and the exact reading of graphs.
In particular the bijections and the injections missing a point used by
the sentence Q must themselves be maps coded in the model.
-/
namespace Puente.Reading
open Erdos1167.FO.Controls
noncomputable section

variable {M : Type} [SetModel M] {d b f x y : M}
local notation "E" => (SetModel.E (M := M))

theorem opair {p : M} : IsOPair E p x y ↔ p = pr x y := by
  refine Iff.trans ?_ isPr_iff
  simp only [IsOPair,IsPair,IsPr,or_self]

theorem edge : Edge E f x y ↔ pr x y ε f := by
  simp only [Edge,opair,exists_eq_right]

theorem graph {X Y : Type} [Cod M X] [Cod M Y] [Small M X] (g : Fn M X Y) (p : M) :
    p ε cd g ↔ ∃ a : X, p = pr (cd a) (cd (g a)) :=
  mem_img (fn_code_df g)

theorem at_graph {X Y : Type} [Cod M X] [Cod M Y] [Small M X] (g : Fn M X Y)
    (a : X) (y : M) : Edge E (cd g) (cd a) y ↔ y = cd (g a) := by
  rw [edge,graph]
  simp [pr_inj,cd_inj]

theorem in_graph {X Y : Type} [Cod M X] [Cod M Y] [Small M X] (g : Fn M X Y)
    (x y : M) : Edge E (cd g) x y ↔ ∃ a, x = cd a ∧ y = cd (g a) := by
  rw [edge,graph]
  simp only [pr_inj]

theorem at_el {Y : Type} [Cod M Y] (g : Fn M (El d) Y)
    (hx : x ε d) : Edge E (cd g) x y ↔ y = cd (g ⟨x,hx⟩) :=
  at_graph g ⟨x,hx⟩ y

theorem funOn {Y : Type} [Cod M Y] (g : Fn M (El d) Y) : FunOn E (cd g) d := by
  refine ⟨fun p hp => ?_,fun x hx => ⟨_,(at_el g hx).mpr rfl,fun _ => (at_el g hx).mp⟩⟩
  obtain ⟨a,rfl⟩ := (graph g p).mp hp
  exact ⟨a.val,_,a.property,opair.mpr rfl⟩

theorem to_fn (h : FunOn E f d) : ∃ g : Fn M (El d) M, f = cd g := by
  obtain ⟨g,dg,hg⟩ := choice (M := M) (R := fun (a : El d) (y : M) => pr a.val y ε f)
    (by fun_prop) fun a => by
      obtain ⟨y,hy,_⟩ := h.2 _ a.property
      exact ⟨y,edge.mp hy⟩
  let G : Fn M (El d) M := ⟨g,dg⟩
  refine ⟨G,set_ext fun p => ?_⟩
  rw [graph]
  constructor
  · intro hp
    obtain ⟨x,y,hx,he⟩ := h.1 p hp
    obtain ⟨z,_,hz⟩ := h.2 x hx
    have eq := (hz y ⟨p,hp,he⟩).trans (hz _ (edge.mpr (hg ⟨x,hx⟩))).symm
    exact ⟨⟨x,hx⟩,(opair.mp he).trans (congrArg (pr x) eq)⟩
  · rintro ⟨a,rfl⟩
    exact hg a

theorem inj_graph (g : Fn M (El d) (El b)) (hi : Function.Injective g) :
    IsInj E (cd g) d b := by
  refine ⟨⟨funOn g,fun x y hx hy => ?_⟩,fun x z y hx hz h => ?_⟩
  · rw [(at_el g hx).mp hy]
    exact (g _).property
  · have h' := ((at_el g hx).mp h.1).symm.trans ((at_el g hz).mp h.2)
    exact congrArg Subtype.val (hi (cd_inj.mp h'))

theorem get_inj (h : IsInj E f d b) :
    ∃ g : Fn M (El d) (El b), f = cd g ∧ Function.Injective g := by
  obtain ⟨g,rfl⟩ := to_fn h.1.1
  let t (a : El d) : El b := ⟨g a,h.1.2 _ _ a.property ((at_graph g a _).mpr rfl)⟩
  let G : Fn M (El d) (El b) := ⟨t,Df.subMk g.df _⟩
  refine ⟨G,?_,fun a a' e => Subtype.ext (h.2 _ _ (g a) a.property a'.property ?_)⟩
  · exact set_ext fun p => (graph g p).trans (graph G p).symm
  · exact ⟨(at_graph g a _).mpr rfl,(at_graph g a' _).mpr (congrArg Subtype.val e)⟩

theorem le : Erdos1167.FO.Controls.Le E d b ↔ Emb M (El d) (El b) := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨g,_,hi⟩ := get_inj h
    exact ⟨_,g.df,hi⟩
  · rintro ⟨g,dg,hi⟩
    exact ⟨_,inj_graph ⟨g,dg⟩ hi⟩

theorem size : Size E d b ↔ ∃ g : Fn M (El d) (El b), Function.Bijective g := by
  constructor
  · rintro ⟨f,h,s⟩
    obtain ⟨g,rfl,hi⟩ := get_inj h
    refine ⟨g,hi,fun y => ?_⟩
    obtain ⟨x,hx,he⟩ := s y.val y.property
    exact ⟨⟨x,hx⟩,Subtype.ext ((at_el g hx).mp he).symm⟩
  · rintro ⟨g,hi,hs⟩
    refine ⟨_,inj_graph g hi,fun y hy => ?_⟩
    obtain ⟨x,hx⟩ := hs ⟨y,hy⟩
    exact ⟨x.val,x.property,(at_graph g x _).mpr (congrArg Subtype.val hx).symm⟩

theorem le1 : Le1 E d b ↔ ∃ g : Fn M (El d) (El b), Function.Injective g ∧
    ∃ y : El b, ∀ x, g x ≠ y := by
  constructor
  · rintro ⟨f,h,y,hy,miss⟩
    obtain ⟨g,rfl,hi⟩ := get_inj h
    exact ⟨g,hi,⟨y,hy⟩,fun a e => miss a.val a.property
      ((at_graph g a _).mpr (congrArg Subtype.val e).symm)⟩
  · rintro ⟨g,hi,y,miss⟩
    exact ⟨_,inj_graph g hi,y.val,y.property,fun x hx e =>
      miss ⟨x,hx⟩ (Subtype.ext ((at_el g hx).mp e).symm)⟩

theorem omega_iff {w : M} : IsOmega E w ↔ w = omega M :=
  (realize_isOmega E ![w] 0).symm.trans (rd_isOmega ![w] 0)

theorem pow_iff {a : M} : IsPow E a d ↔ a = pow d :=
  ⟨fun h => set_ext fun x => (h x).trans mem_pow.symm,fun h => h ▸ fun _ => mem_pow⟩

end
end Puente.Reading
