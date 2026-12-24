import Certificado.GrafoTernas

/-! The two alternatives for the first-order arrow on triples.
At colour zero the missing point is absorbed by the infinite cardinal.
At any other colour the requirement is exactly four elements. -/
namespace Puente.Reading
open StdTypes Erdos1167.FO.Controls
open scoped Classical
noncomputable section

variable {M X : Type} [SetModel M] [Cod M X] [Small M X] [LinearOrder X] {L : M}
local notation "E" => (SetModel.E (M := M))

theorem accept_triples (hL : Ic.omega M ≤ Ic.card L) (bound : Ic.mk M X ≤ (Ic.card L).exp)
    (tr : Triples (Ic.card L) X (Om.zero (M := M))) :
    Erdos1167.FO.Controls.Arrow E (Le1 E) (pow L) (numeral M 3).val (omega M)
      (cd (targets L)) := by
  rw [Ic.exp_eq,← Ic.mk_el] at bound
  obtain ⟨f,df,hf⟩ := Ic.mk_le.mp bound
  intro F hF
  obtain ⟨c,dc,hc⟩ := read_layer hF
  let g (x y z : X) := c (triple f x y z)
  have dg : Df M (fun t : X × X × X => g t.1 t.2.1 t.2.2) := dc.comp (triple_df df)
  by_cases four : NoFour g Om.zero
  · obtain ⟨p,dp,sz,m⟩ := tr g dg (symmetric f c) four
    let q (a : El (pow L)) := ∃ x, p x ∧ f x = a
    have dq : Df M q := by unfold q; fun_prop
    have large : Ic.card L ≤ num M q := sz.trans (num_inj dp dq df
      (fun x hx => ⟨x,hx,rfl⟩) (fun _ _ _ _ eq => hf eq))
    have cover (a) (ha : a ε compr q) : ∃ x, p x ∧ (f x).val = a := by
      obtain ⟨b,rfl,x,hx,rfl⟩ := (mem_compr dq).mp ha
      exact ⟨x,hx,rfl⟩
    refine ⟨_,(Om.zero (M := M)).property,targets L Om.zero,
      (at_graph (targets L) Om.zero _).mpr rfl,compr q,?_,?_,pull hc cover m⟩
    · intro a ha
      obtain ⟨x,_,rfl⟩ := cover a ha
      exact (f x).property
    · rw [targets_zero,Ic.le1,Ic.plus_infinite hL]
      exact large
  · unfold NoFour at four
    push Not at four
    obtain ⟨x,y,z,u,xy,yz,zu,i,a,b,h,d,ni⟩ := four
    let S : Finset (El (pow L)) := {f x,f y,f z,f u}
    have hS : Size E (numeral M 4).val (members M S) := by
      apply (size_members _ 4).mpr
      simp [S,hf.eq_iff,xy.ne,yz.ne,zu.ne,(xy.trans yz).ne,(yz.trans zu).ne,
        (xy.trans (yz.trans zu)).ne]
    have cover (r) (hr : r ε members M S) :
        ∃ v, v ∈ ({x,y,z,u} : Finset X) ∧ (f v).val = r := by
      obtain ⟨w,rfl,hw⟩ := (mem_members _ _).mp hr
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl|rfl|rfl
      · exact ⟨x,by simp,rfl⟩
      · exact ⟨y,by simp,rfl⟩
      · exact ⟨z,by simp,rfl⟩
      · exact ⟨u,by simp,rfl⟩
    refine ⟨i.val,i.property,targets L i,(at_graph _ i _).mpr rfl,
      members M S,members_sub S,?_,pull hc cover (four_choices xy yz zu a b h d)⟩
    rw [targets_other ni,Ic.le1_iff,Ic.card_le]
    obtain ⟨e,he⟩ := size.mp hS
    exact ⟨e,e.df,he.1⟩

end
end Puente.Reading
