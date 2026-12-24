import Certificado.Marcas

/-!
Preservation by a collision argument. Once a last point a is fixed,
a lower condition and a small value have fewer than λ possibilities.
Use pure decision simultaneously on a larger, still small set of rows.
-/
namespace Puente.Mag.Sequence
noncomputable section
variable {M S I : Type} [SetModel M] [Cod M S] [Small M S] [Cod M I] [Small M I]
  {k χ : Ic M} {c : Sequence k χ} {p : Raw k} {a : Point k}

theorem collision (T : Fn M I (Code k S))
    (h : ∀ i, c.Name (cap k) (T i)) (si : Ic.mk M I < k) (ss : Ic.mk M S < k)
    (v : c.Adm (cap k) p) (m : p.1 a) (mx : ∀ y, p.1 y → y ≤ a)
    (l : Ic.mk M (c.Cond a × S) < Ic.mk M I) :
    ∃ r, c.Adm (cap k) r ∧ r ≼ p ∧ ∃ x y, x ≠ y ∧ ∃ s, T x (r,s) ∧ T y (r,s) := by
  obtain ⟨B,dB,g⟩ := choice (M := M) (R := fun i b => c.Pure (cap k) (T i) b) (by fun_prop)
    (fun i => (h i).pure fun _ => ss.trans_eq (cap_width _).symm)
  let H : Sub k := ⟨fun x => p.2 x ∧ ∀ i, B i x,by fun_prop⟩
  have b : c.Big (cap k) H := v.big.inter (big_meet (fun _ => si.trans_eq (cap_width _).symm)
    (B := fun i x => B i x) (by fun_prop) fun i => (g i).1)
  have ex (i : I) : ∃ z : c.Cond a × S, z.1.val ≼ cut a p ∧
      T i (c.stem (cap k) a z.1.val H,z.2) := by
    obtain ⟨q,hq,d,s,z⟩ := ((g i).shrink (h i) b (fun _ l => l.2 i)).2 _ (v.below m) _ (v.cut m)
    exact ⟨(⟨q,hq⟩,s),d,z⟩
  obtain ⟨f,df,u⟩ := choice (M := M) (R := fun i (z : c.Cond a × S) =>
    z.1.val ≼ cut a p ∧ T i (c.stem (cap k) a z.1.val H,z.2)) (by fun_prop) ex
  have w : ¬Function.Injective f := fun j => Ic.mk_lt.mp l ⟨f,df,j⟩
  unfold Function.Injective at w
  push Not at w
  obtain ⟨x,y,e,t⟩ := w
  exact ⟨_,(f x).1.property.stem (v.below m) b,
    (stem_mono _ _ _ (u x).1 (C := H) (B := p.2) (fun _ o _ => o.1)).trans
      (v.at_max m mx),x,y,t,_,(u x).2,by rw [e]; exact (u y).2⟩

theorem repeated (T : Fn M k.V (Code k S)) (h : ∀ i, c.Name (cap k) (T i))
    (ss : Ic.mk M S < k) (v : c.Adm (cap k) p) :
    ∃ r, c.Adm (cap k) r ∧ r ≼ p ∧ ∃ x y, x ≠ y ∧ ∃ s, T x (r,s) ∧ T y (r,s) := by
  have i := (χ.V_pos c.high.le).some
  obtain ⟨y,q,g,r,m,_⟩ := v.add_at (Or.inl rfl) (c.active_cap i) (c.active_cap i).n.valid.full
  obtain ⟨a,ma,mx⟩ := Fnt.max q.1.df g.fin ⟨y,m⟩
  have small : Ic.mk M (c.Cond a × S) < k := by
    have d := c.card_low (g.below ma)
    rw [num_sub] at d
    exact (Ic.pair_le (le_max_left (Ic.omega M) (max (Ic.mk M (c.Cond a)) (Ic.mk M S)))
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))).trans_lt
      (max_lt c.a.uncountable (max_lt d ss))
  let u := Ic.mk M (c.Cond a × S)
  have l := c.a.limit u small
  obtain ⟨f,df,j⟩ := Ic.mk_le.mp ((Ic.mk_V _).trans_le (l.le.trans_eq (Ic.mk_V _).symm))
  let F : Fn M u.exp.V (Code k S) := ⟨fun x => T (f x),by fun_prop⟩
  obtain ⟨w,z,le,x,b,d,s,w1,w2⟩ := collision F (c := c) (fun x => h (f x))
    ((Ic.mk_V _).trans_lt l) ss g ma mx ((Ic.lt_exp u).trans_eq (Ic.mk_V _).symm)
  exact ⟨w,z,le.trans r,f x,f b,j.ne d,s,w1,w2⟩

end
end Puente.Mag.Sequence
