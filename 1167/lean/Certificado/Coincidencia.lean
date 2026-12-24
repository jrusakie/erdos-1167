import Certificado.ConservaMag

/-! A collision for small *sequences* of names gives the strong limit. -/
namespace Puente.Mag.Sequence
noncomputable section
variable {M S I : Type} [SetModel M] [Cod M S] [Small M S] [Cod M I] [Small M I]
  {k χ : Ic M} {c : Sequence k χ} {p : Raw k} {a : Point k}

abbrev Patterns (c : Sequence k χ) (a : Point k) (I S : Type) [Cod M I] [Cod M S] :=
  Fn M (c.Cond a × I × S) Prop

theorem same_pattern (T : Fn M (k.V × I) (Code k S)) (h : ∀ i, c.Name (cap k) (T i))
    (si : Ic.mk M I < k) (ss : Ic.mk M S < k)
    (v : c.Adm (cap k) p) (m : p.1 a) (mx : ∀ y, p.1 y → y ≤ a) :
    ∃ r, c.Adm (cap k) r ∧ r ≼ p ∧ ∃ x y, x ≠ y ∧
      ∀ q, c.Adm (cap k) q → q ≼ r → ∀ i, ∃ d, c.Adm (cap k) d ∧ d ≼ q ∧
        ∃ s, T (x,i) (d,s) ∧ T (y,i) (d,s) := by
  let u := Ic.mk M (Patterns c a I S)
  have su : u < k := by
    have d := c.card_low (v.below m)
    rw [num_sub] at d
    unfold u Patterns
    rw [← Ic.exp_mk]
    exact c.a.limit _ (c.a.prod d (c.a.prod si ss))
  have l := c.a.limit u su
  obtain ⟨f,df,j⟩ := Ic.mk_le.mp ((Ic.mk_V _).trans_le (l.le.trans_eq (Ic.mk_V _).symm))
  let J := u.exp.V
  obtain ⟨B,dB,g⟩ := choice (M := M)
    (R := fun z : J × I => fun b => c.Pure (cap k) (T (f z.1,z.2)) b) (by fun_prop)
    (fun z => (h _).pure fun _ => ss.trans_eq (cap_width _).symm)
  let H : Sub k := ⟨fun x => p.2 x ∧ ∀ z, B z x,by fun_prop⟩
  have b : c.Big (cap k) H := v.big.inter (big_meet
    (fun _ => (c.a.prod ((Ic.mk_V _).trans_lt l) si).trans_eq (cap_width _).symm)
    (B := fun z x => B z x) (by fun_prop) fun z => (g z).1)
  let F (z : J) : Patterns c a I S :=
    ⟨fun t => T (f z,t.2.1) (c.stem (cap k) a t.1.val H,t.2.2),by fun_prop⟩
  have dF : Df M F := by unfold F; apply Df.lam; fun_prop
  have w : ¬Function.Injective F := fun inj =>
    (Ic.lt_exp u).not_ge ((Ic.mk_V _).ge.trans (Ic.mk_le.mpr ⟨F,dF,inj⟩))
  unfold Function.Injective at w
  push Not at w
  obtain ⟨x,y,e,t⟩ := w
  have ma := v.below m
  have r := (v.cut m).stem ma b
  refine ⟨_,r,(stem_mono _ _ _ (.refl _) (C := H) (B := p.2) (fun _ o _ => o.1)).trans
    (v.at_max m mx),f x,f y,j.ne t,?_⟩
  intro q hq z i
  obtain ⟨qa,_,upp⟩ := from_stem (v.cut m) z
  have pure := (g (x,i)).shrink (h _) b (fun _ h => h.2 _)
  obtain ⟨r,hr,d,s,p1⟩ := pure.2 _ ma _ (hq.cut qa)
  have p2 : T (f y,i) (c.stem (cap k) a r H,s) :=
    (iff_of_eq (congrFun (congrArg Fn.toFun e) (⟨r,hr⟩,i,s))).mp p1
  have f1 := hq.replace qa hr
  have f2 := replace_stem hq hr qa upp
  exact ⟨_,f1,replace_refines d,s,(h _).mono _ (hr.stem ma b) _ f1 f2 _ p1,
    (h _).mono _ (hr.stem ma b) _ f1 f2 _ p2⟩

end
end Puente.Mag.Sequence
