import Certificado.Preparada

/-! Regular successors and countable cofinality without standardness.
Here a countable sequence has the model's own omega as its domain. -/
namespace Puente
noncomputable section

variable {M A : Type} [SetModel M] [Cod M A] [Small M A] {k : Ic M}

theorem Om.strict {A : Type} [Cod M A] [Small M A] [LinearOrder A] [IWO M A]
    {f : Om M → A} (df : Df M f) (h : ∀ i, f i < f (succ i)) : StrictMono f :=
  fun i _ l => (h i).trans_le (mono_of_succ (r := (· ≤ ·)) df (by fun_prop)
    (fun _ => le_rfl) (fun a b => a.trans b) (fun _ => (h _).le) (succ_le.mpr l))

theorem Emb.of_unbounded [LinearOrder A] [IWO M A] [Nonempty A] (h : ∀ x : A, ∃ y, x < y) :
    Emb M (Om M) A := by
  obtain ⟨step,d,u⟩ := choice (M := M) (R := fun x y : A => x < y) (by fun_prop) h
  obtain ⟨f,df,_,e⟩ := Om.rec_ex' (M := M) (Classical.arbitrary A) (F := fun _ a => step a) (by fun_prop)
  exact ⟨f,df,(Om.strict df (fun i => (u _).trans_eq (e i).symm)).injective⟩

namespace Ic

theorem regular_next (hi : omega M ≤ k) : k.succ.Regular := by
  have a := hi.trans_lt (lt_succ k)
  refine ⟨a.le,le_antisymm (cf_le _) (succ_le.mpr (lt_of_not_ge ?_))⟩
  intro h
  obtain ⟨p,c,e⟩ := cof_set k.succ
  have big := num_cover hi p.df (q := fun _ : k.succ.V => True) (by fun_prop)
    (R := fun y x => x ≤ y) (by fun_prop) (e.trans_le h)
    (fun y _ => lt_succ_iff.mp (le_small a y)) (fun b _ => c b)
  rw [num_all,mk_V] at big
  exact not_le.mpr (lt_succ k) big

theorem later (hi : omega M < k) (x : k.V) : ∃ y, x < y := by
  by_contra! h
  have t := (num_mono (M := M) (p := fun _ => True) (q := fun y => y ≤ x)
    (by fun_prop) (by fun_prop) (fun y _ => h y)).trans_lt (le_small hi x)
  rw [num_all,mk_V] at t
  exact lt_irrefl _ t

theorem cf_ge_omega (hi : omega M < k) : omega M ≤ k.cf := by
  obtain ⟨p,c,e⟩ := k.cof_set
  have : Fact (Df M p) := ⟨p.df⟩
  obtain ⟨x,hx,_⟩ := c (k.V_pos hi.le).some
  have : Nonempty {y // p y} := ⟨⟨x,hx⟩⟩
  rw [← e,num_sub,infinite]
  refine Emb.of_unbounded fun y => ?_
  obtain ⟨z,l⟩ := later hi y.val
  obtain ⟨w,hw,g⟩ := c z
  exact ⟨⟨w,hw⟩,l.trans_le g⟩

theorem cf_of_seq (hi : omega M < k) {f : Om M → Ic M} (df : Df M f)
    (l : ∀ n, f n < k) (h : ∀ b, b < k → ∃ n, b < f n) : k.cf = omega M := by
  let g (n : Om M) : k.V := ⟨(f n).val,l n⟩
  have dg : Df M g := by unfold g; fun_prop
  let p (x : k.V) := ∃ i, g i = x
  have dp : Df M p := by unfold p; fun_prop
  have c : Cof p := by
    intro x
    obtain ⟨n,u⟩ := h _ ((mem_iff x.val.property k).mp x.2)
    refine ⟨_,⟨n,rfl⟩,le_of_not_gt fun w => ?_⟩
    exact u.not_ge ((card_set (f n)).symm.trans_le (card_le.mpr (Od.mono
      (show (f n).val ≤ x.val from w.le))))
  exact le_antisymm ((cf_le_num dp c).trans ((num_range (p := fun _ => True)
    (by fun_prop) dp dg (fun _ ⟨n,e⟩ => ⟨n,trivial,e⟩)).trans_eq (num_all.trans (mk_el _))))
    (cf_ge_omega hi)

theorem below_beth (hi : omega M ≤ k) {b : Ic M} (l : b < k.beth) : ∃ n, b < k.stage n := by
  by_contra! e
  exact l.not_ge (k.beth_le (hi.trans (k.stage_zero.symm.trans_le (e _))) e)

theorem beth_cf (hi : omega M ≤ k) : k.beth.cf = omega M :=
  cf_of_seq (hi.trans_lt k.lt_beth) (k.stage_df Df.id) k.stage_lt fun _ => below_beth hi

theorem beth_limit (hi : omega M ≤ k) (i : Ic M) (l : i < k.beth) : i.exp < k.beth := by
  obtain ⟨n,h⟩ := below_beth hi l
  exact (exp_mono h.le).trans_lt ((k.stage_succ n).symm.trans_lt (k.stage_lt _))

end Ic
end
end Puente
