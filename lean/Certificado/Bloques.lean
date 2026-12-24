import Certificado.Recursion

/-!
Large disjoint blocks with constant incoming columns at a singular
strong limit. Sizes are chosen inside the recursion, after counting
the actual union of previous blocks.
-/
namespace Puente
open StdTypes Set
noncomputable section
variable {M Γ : Type} [SetModel M] [Founded M] [Cod M Γ] [Small M Γ]
  {l b : Ic M} {k : Γ → Ic M} {f : Finset l.V → Γ}

namespace Ic
abbrev seg (x : l.V) := num M (fun y => y < x)
omit [Founded M] in
theorem seg_mono {x y : l.V} (h : x ≤ y) : seg x ≤ seg y :=
  num_mono (by fun_prop) (by fun_prop) fun _ e => e.trans_le h

omit [Founded M] in
theorem seg_at (h : b < l) : seg (⟨b.val,h⟩ : l.V) = b := by
  have e : compr (M := M) (fun y : l.V => y < (⟨b.val,h⟩ : l.V)) = b.set := by
    refine set_ext fun z => ?_
    rw [mem_compr (by fun_prop : Df M (fun y : l.V => y < (⟨b.val,h⟩ : l.V)))]
    constructor
    · rintro ⟨y,rfl,hy⟩
      exact hy
    · intro hz
      exact ⟨⟨⟨z,b.on.mem hz⟩,l.on.1 _ h _ hz⟩,rfl,hz⟩
  rw [seg,num,e,card_set]

end Ic

namespace Partition

abbrev Block (l : Ic M) := Fn M l.V Prop

def Together (f : Finset l.V → Γ) (a : Γ) (B : Block l) :=
  ∀ x, B x → ∀ y, B y → x < y → f {x,y} = a

def Incoming (f : Finset l.V → Γ) (D : l.V → Prop) (B : Block l) :=
  ∀ x, D x → ∀ y, B y → x ≠ y ∧ ∀ z, B z → f {x,y} = f {x,z}

theorem one_block (ch : CHolds M) (sing : l.Singular) (hc : Ic.mk M Γ < l)
    (a : Γ) (hb : Ic.omega M ≤ b) (bl : b < l) (top : ∀ i, i ≠ a → k i ≤ b)
    (bad : Bad k 2 f) {D : l.V → Prop} (dD : Df M D) (ss : num M D < l) :
    ∃ B : Block l, b < num M B ∧ num M B < l ∧ Together f a B ∧ Incoming f D B := by
  have df := bad.1
  have : Fact (Df M D) := ⟨dD⟩
  let R := Fn M {x // D x} Γ
  have sm : Ic.mk M R < l := Ic.strong_fn ch sing (by rw [← num_sub]; exact ss) hc
  let m := max (max b (num M D)) (max (Ic.mk M Γ) (Ic.mk M R))
  have bm : b ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have dm : num M D ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have gm : Ic.mk M Γ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have rm : Ic.mk M R ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have mi := hb.trans bm
  have ml := sing.limit mi (show m < l from max_lt (max_lt bl ss) (max_lt hc sm))
  obtain ⟨i,X,dx,flat,big⟩ := erdos_rado ch (mi.trans_lt m.lt_succ) (Ic.regular_succ mi)
    (gm.trans_lt m.lt_succ) (ml.trans_eq (Ic.mk_V _).symm)
    (f := fun x y => f {x,y}) (by fun_prop)
  have e : i = a := by
    by_contra ne
    exact bad.2 i X dx ((top i ne).trans (bm.trans (m.lt_succ.le.trans big))) (hom2_iff.mpr flat)
  subst i
  have rest : m < num M (fun x => x ∈ X ∧ ¬ D x) := by
    by_contra! h
    have u := num_or mi (by fun_prop) dD h dm
    exact (not_le.mpr m.lt_succ) (big.trans ((num_mono dx (by fun_prop) (fun x hx =>
      or_iff_not_imp_right.mpr fun hn => ⟨hx,hn⟩)).trans u))
  let row (y : l.V) : R := ⟨fun x => f {x.val,y},by fun_prop⟩
  have dr : Df M row := by unfold row R; apply Df.lam; fun_prop
  obtain ⟨r,_,large⟩ := little_fibre mi (by fun_prop) dr (q := fun _ => True) (by fun_prop)
    (num_all.trans_le rm) (fun _ _ => trivial) rest
  obtain ⟨j,dj,ij,hj⟩ := count_exact (X := {x | (x ∈ X ∧ ¬ D x) ∧ row x = r})
    (by fun_prop) (Ic.succ_le.mpr large)
  have sz : countIn M (range j) = m.succ := (count_range dj ij).trans (Ic.mk_V _)
  refine ⟨⟨fun x => x ∈ range j,df_range dj⟩,bm.trans_lt (m.lt_succ.trans_eq sz.symm),
    sz.trans_lt ml,?_,?_⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ lt
    exact flat _ (hj x).1.1 _ (hj y).1.1 lt
  · rintro x hx _ ⟨y,rfl⟩
    refine ⟨fun e => (hj y).1.2 (e ▸ hx),?_⟩
    rintro _ ⟨z,rfl⟩
    exact congrFun (congrArg Fn.toFun ((hj y).2.trans (hj z).2.symm)) ⟨x,hx⟩

end Partition
end
end Puente
