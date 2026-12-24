import Fragmento.Segmento
import Fragmento.Interior

/-! All standard object axioms on the segment. In both schemes
the parameters are arbitrary members of the segment. The image
is taken only after the formula has been relativized. -/
namespace Puente.Bounded.Slice
open Erdos1167.Certificate Erdos1167.FO.Controls OAI.PartitionConsistency Formula
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k : Ic M} {Y : M}
local notation "E" => (SetModel.E (M := M))
local notation "RelY" => (rel Y)

theorem final_df {m : ℕ} {v : A → Fin m → El Y} {x : A → El Y}
    (d : ∀ i, Df M (fun a => (v a i).val)) (e : Df M (fun a => (x a).val)) :
    ∀ i : Fin (m+1), Df M (fun a => ((Fin.snoc (v a) (x a) : Fin (m+1) → El Y) i).val) := by
  intro i
  refine Fin.lastCases ?_ (fun _ => ?_) i
  · simp only [Fin.snoc_last]; exact e
  · simp only [Fin.snoc_castSucc]; exact d _

namespace Segment
variable (s : Segment k Y)
include s

theorem separation {m : ℕ} (φ : Formula (m+1)) (v : Fin m → El Y) (a : El Y) :
    ∃ b, ∀ x, RelY x b ↔ RelY x a ∧ Realize RelY (Fin.snoc v x) φ := by
  let p (x : El Y) := RelY x a ∧ Realize RelY (Fin.snoc v x) φ
  have d : Df M p := by
    refine Df.and (by unfold rel; fun_prop) (real_df φ (v := fun x => Fin.snoc v x) ?_)
    exact final_df (v := fun _ => v) (x := fun x : El Y => x)
      (fun _ => by fun_prop) (by fun_prop)
  have e : incl (compr p) a.val := by
    intro z hz
    obtain ⟨i,rfl,l⟩ := (mem_compr d).mp hz
    exact l.1
  exact ⟨⟨_,s.subset a.property e⟩,fun x => cd_mem_compr d⟩

theorem replacement {m : ℕ} (φ : Formula (m+2)) (v : Fin m → El Y) (a : El Y)
    (h : ∀ x, RelY x a → ∃ y, Realize RelY (Fin.snoc (Fin.snoc v x) y) φ ∧
      ∀ z, Realize RelY (Fin.snoc (Fin.snoc v x) z) φ → z = y) :
    ∃ b, ∀ y, RelY y b ↔ ∃ x, RelY x a ∧ Realize RelY (Fin.snoc (Fin.snoc v x) y) φ := by
  let i (x : El a.val) : El Y := ⟨x.val,s.trans a.property x.property⟩
  let p (x : El a.val) (y : El Y) := Realize RelY (Fin.snoc (Fin.snoc v (i x)) y) φ
  have d : Df M (fun z : El a.val × El Y => p z.1 z.2) := by
    apply real_df φ (v := fun z : El a.val × El Y => Fin.snoc (Fin.snoc v (i z.1)) z.2)
    refine final_df (A := El a.val × El Y) (v := fun z => Fin.snoc v (i z.1))
      (x := fun z => z.2) ?_ (by fun_prop)
    exact final_df (v := fun _ => v) (x := fun z : El a.val × El Y => i z.1)
      (fun _ => by fun_prop) (by unfold i; fun_prop)
  obtain ⟨f,df,hf⟩ := Puente.choice (M := M) (R := p) d
    (fun x => (h (i x) x.property).imp fun _ e => e.1)
  have dg : Df M (fun x => (f x).val) := by fun_prop
  have l := (Ic.card_img dg).trans_lt ((Ic.mk_el _).trans_lt (s.size a.property))
  have g : incl (img (fun x => (f x).val)) Y := by
    intro y hy
    obtain ⟨x,rfl⟩ := (mem_img dg).mp hy
    exact (f x).property
  refine ⟨⟨_,s.close g l⟩,fun y => ⟨fun hy => ?_,?_⟩⟩
  · obtain ⟨x,r⟩ := (mem_img dg).mp hy
    have e : y = f x := Subtype.ext r
    subst y
    exact ⟨i x,x.property,hf x⟩
  · rintro ⟨x,hx,u⟩
    obtain ⟨w,_,v⟩ := h x hx
    let j : El a.val := ⟨x.val,hx⟩
    have e := (v y u).trans (v (f j) (hf j)).symm
    exact (mem_img dg).mpr ⟨j,congrArg Subtype.val e⟩

theorem selection (A : El Y) (h : ∀ a, RelY a A → ∃ x, RelY x a) :
    ∃ f, FunOn RelY f A ∧ ∀ a, RelY a A → ∃ y, Edge RelY f a y ∧ RelY y a := by
  have w := (Internal.zfc_iff E).mp SetModel.ax
  obtain ⟨f,df,e⟩ := w.choice A.val (by
    intro a ha
    obtain ⟨x,hx⟩ := h ⟨a,s.trans A.property ha⟩ ha
    exact ⟨_,hx⟩)
  let B : El Y := ⟨_,s.union A.property⟩
  have g : Internal.Maps E f A.val B.val := by
    refine ⟨df,fun a b ha hb => ?_⟩
    obtain ⟨y,hy,r⟩ := e a ha
    obtain ⟨v,_,u⟩ := df.2 a ha
    rw [(u _ hb).trans (u _ hy).symm]
    exact mem_sUn.mpr ⟨a,ha,r⟩
  refine ⟨⟨f,s.closed.frame.graph (x := A) (y := B) g⟩,s.closed.frame.funOn.mpr df,fun i hi => ?_⟩
  obtain ⟨y,l,m⟩ := e _ hi
  exact ⟨⟨_,s.trans i.property m⟩,s.closed.frame.edge.mpr l,m⟩

theorem zfc : Internal.ZFC (rel Y) := by
  have w := (Internal.zfc_iff E).mp SetModel.ax
  refine ⟨?_,?_,?_,?_,?_,?_,?_,s.separation,s.replacement,s.selection⟩
  · intro a b h
    refine Subtype.ext (set_ext fun x => ⟨fun e => ?_,fun e => ?_⟩)
    · exact (h ⟨_,s.trans a.property e⟩).mp e
    · exact (h ⟨_,s.trans b.property e⟩).mpr e
  · exact ⟨⟨emp,s.trans s.naturales isInd_omega.1⟩,fun x => not_mem_emp _⟩
  · exact fun a b => ⟨⟨_,s.closed.pair a.property b.property⟩,fun _ =>
      mem_upair.trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)⟩
  · intro A
    refine ⟨⟨_,s.union A.property⟩,fun x => ?_⟩
    exact mem_sUn.trans ⟨fun ⟨y,g,e⟩ => ⟨⟨_,s.trans A.property g⟩,g,e⟩,
      fun ⟨y,g,e⟩ => ⟨_,g,e⟩⟩
  · exact fun A => ⟨⟨_,s.closed.powers A.property⟩,s.closed.frame.power.mpr rfl⟩
  · refine ⟨⟨_,s.naturales⟩,⟨⟨_,s.trans s.naturales isInd_omega.1⟩,isInd_omega.1,
      fun _ => not_mem_emp _⟩,fun x hx => ?_⟩
    exact ⟨⟨_,s.trans s.naturales (isInd_omega.2 _ hx)⟩,isInd_omega.2 _ hx,
      fun z => mem_suc.trans (or_congr Iff.rfl Subtype.ext_iff.symm)⟩
  · rintro a ⟨x,hx⟩
    obtain ⟨y,hy,d⟩ := w.foundation a.val ⟨x.val,hx⟩
    exact ⟨⟨_,s.trans a.property hy⟩,hy,fun z hz => d z.val hz⟩

end Segment
end
end Puente.Bounded.Slice
