import Certificado.Excepcion

/-! A long regular monotone sequence in the lexicographic order
stabilizes coordinate by coordinate under the indicated size bounds. -/
namespace Puente.Lex
open StdTypes Set
noncomputable section
variable {M J A : Type} [SetModel M] [Founded M]
  [Cod M J] [Small M J] [LinearOrder J] [IWO M J]
  [Cod M A] [Small M A] [LinearOrder A] [IWO M A] {l : Ic M}

def Tail (f : l.V → J → A) (j : J) (b : l.V) :=
  ∀ x y, b < x → b < y → f x j = f y j

omit [Founded M] [LinearOrder J] [IWO M J] [LinearOrder A] [IWO M A] [Small M A] in
theorem uniform (reg : l.Regular) (sm : Ic.mk M J < l)
    {f : l.V → J → A} (df : Df M (fun z : l.V × J => f z.1 z.2))
    {p : J → Prop} (dp : Df M p) (h : ∀ i, p i → ∃ b, Tail f i b) :
    ∃ b, ∀ i, p i → Tail f i b := by
  have := l.V_pos reg.inf
  obtain ⟨g,dg,hg⟩ := choose_part dp (R := Tail f) (by unfold Tail; fun_prop) h
  obtain ⟨b,hb⟩ := reg.bdd_map sm dg
  exact ⟨b,fun i hi x y l m => hg i hi x y ((hb i).trans l) ((hb i).trans m)⟩

theorem stable (reg : l.Regular) (sm : Ic.mk M J < l)
    {f : l.V → J → A} (df : Df M (fun z : l.V × J => f z.1 z.2))
    (h : ∀ j, (∀ x y, x < y → (∀ i, i < j → f x i = f y i) → f y j ≤ f x j) ∨
      (num M (fun a => ∃ x, f x j = a) < l ∧
        ∀ x y, x < y → (∀ i, i < j → f x i = f y i) → f x j ≤ f y j)) :
    ∃ x y, x < y ∧ ∀ j, f x j = f y j := by
  have all (j : J) : ∃ b, Tail f j b := by
    have wf : WellFounded ((· < ·) : J → J → Prop) := IWO.wf M
    induction j using wf.induction with
    | h j ih =>
      obtain ⟨b,hb⟩ := uniform reg sm df (p := fun i => i < j) (by fun_prop) ih
      have pre (x y : l.V) (bx : b < x) (by' : b < y) : ∀ i, i < j → f x i = f y i :=
        fun i l => hb i l x y bx by'
      rcases h j with down|⟨size,up⟩
      · obtain ⟨x,bx⟩ := Ic.V_gt reg.inf b
        obtain ⟨_,⟨u,bu,rfl⟩,lo⟩ := IWO.min (M := M)
          (p := fun a => ∃ x, b < x ∧ f x j = a) (by fun_prop) ⟨_,x,bx,rfl⟩
        have eq (z : l.V) (uz : u < z) : f z j = f u j :=
          le_antisymm (down _ _ uz (pre _ _ bu (bu.trans uz))) (lo _ ⟨z,bu.trans uz,rfl⟩)
        exact ⟨u,fun x y ux uy => (eq x ux).trans (eq y uy).symm⟩
      · obtain ⟨a,_,big⟩ := big_fibre reg (p := fun x => b < x) (by fun_prop)
          (f := fun x => f x j) (by fun_prop) (by fun_prop) size
          (fun x _ => ⟨x,rfl⟩) (Ic.V_tail reg.inf b).ge
        have co := Ic.full_cof (by fun_prop) big
        obtain ⟨u,⟨bu,hu⟩,_⟩ := co b
        have eq (z : l.V) (uz : u < z) : f z j = a := by
          obtain ⟨z',l⟩ := Ic.V_gt reg.inf z
          obtain ⟨w,⟨bw,hw⟩,zw⟩ := co z'
          exact le_antisymm ((up _ _ (l.trans_le zw) (pre _ _ (bu.trans uz) bw)).trans_eq hw)
            (hu.ge.trans (up _ _ uz (pre _ _ bu (bu.trans uz))))
        exact ⟨u,fun x y ux uy => (eq x ux).trans (eq y uy).symm⟩
  obtain ⟨b,hb⟩ := uniform reg sm df (p := fun _ => True) (by fun_prop) (fun j _ => all j)
  obtain ⟨x,bx⟩ := Ic.V_gt reg.inf b
  obtain ⟨y,xy⟩ := Ic.V_gt reg.inf x
  exact ⟨x,y,xy,fun j => hb j trivial _ _ bx (bx.trans xy)⟩

end
end Puente.Lex
