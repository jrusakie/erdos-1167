import Certificado.Transversales

/-! The exact combinatorial interface from Lemma 1.4(c) used by the walks. -/
namespace Puente.Transversal
open StdTypes Set
noncomputable section
variable {M : Type} [SetModel M] {t u : Ic M}

structure Net (t u : Ic M) (E : t.cf.V → u.V → u.V → Prop) : Prop where
  df : Df M (fun z : t.cf.V × u.V × u.V => E z.1 z.2.1 z.2.2)
  symm : ∀ i x y, E i x y → E i y x
  irr : ∀ i x, ¬ E i x x
  tri : ∀ i x y z, E i x y → E i x z → E i y z → False
  hit : ∀ X : Set u.V, Df M (fun x => x ∈ X) → t ≤ countIn M X →
    ∃ b, ∀ z, b < z → ∃ x ∈ X, x < z ∧ ∃ i, E i x z

theorem net_local (lc : ArithmeticAt t) (e : u = t.succ) :
    ∃ E, Net t u E := by
  subst u
  obtain ⟨m,K,h⟩ := schedule lc
  obtain ⟨B,hB⟩ := links lc h
  let E (i : t.cf.V) (x y : t.succ.V) := (x < y ∧ B y i x) ∨ (y < x ∧ B x i y)
  have sym (i x y) : E i x y → E i y x := Or.symm
  have up (i x y) (l : x < y) (h : E i x y) := (h.resolve_right (fun k => l.asymm k.1)).2
  have tri (i x y z) (xy : x < y) (yz : y < z) (a : E i x y) (b : E i x z) (c : E i y z) :
      False := ((hB z).2 i).1 _ _ (up _ _ _ (xy.trans yz) b) (up _ _ _ yz c) xy yz (up _ _ _ xy a)
  refine ⟨E,by unfold E; fun_prop,sym,fun i x => by simp [E],?_,?_⟩
  · intro i x y z a b c
    have ne (x y) (h : E i x y) : x ≠ y := by rintro rfl; simp [E] at h
    rcases lt_or_gt_of_ne (ne x y a) with xy|yx
    · rcases lt_or_gt_of_ne (ne y z c) with yz|zy
      · exact tri i x y z xy yz a b c
      · rcases lt_or_gt_of_ne (ne x z b) with xz|zx
        · exact tri i x z y xz zy b a (sym _ _ _ c)
        · exact tri i z x y zx xy (sym _ _ _ b) (sym _ _ _ c) a
    · rcases lt_or_gt_of_ne (ne x z b) with xz|zx
      · exact tri i y x z yx xz (sym _ _ _ a) c b
      · rcases lt_or_gt_of_ne (ne y z c) with yz|zy
        · exact tri i y z x yz zx c (sym _ _ _ a) (sym _ _ _ b)
        · exact tri i z y x zy yx (sym _ _ _ c) (sym _ _ _ b) (sym _ _ _ a)
  · intro X dx big
    obtain ⟨g,dg,ig,hg⟩ := count_exact dx big
    obtain ⟨b,hb⟩ := h.due ⟨g,dg⟩ ig
    refine ⟨b,?_⟩
    intro z l
    obtain ⟨i,hi⟩ := hb z l
    obtain ⟨x,hx⟩ := ((hB z).2 i).2 _ hi
    have xz := h.prior _ _ _ hi x
    exact ⟨g x,hg x,xz,i,Or.inl ⟨xz,hx⟩⟩

theorem net [Founded M] (ch : CHolds M) (sing : t.Singular) (e : u = t.succ) :
    ∃ E, Net t u E :=
  net_local ⟨sing.gt,fun _ l => Ic.strong ch sing l,ch t sing.inf⟩ e

theorem Net.bounded {E : t.cf.V → u.V → u.V → Prop} (h : Net t u E)
    (hi : Ic.omega M ≤ u) (reg : u.Regular) (le : t ≤ u)
    {p : u.V → Prop} (dp : Df M p) (free : ∀ x, p x → ∀ y, p y → ∀ i, ¬ E i x y)
    [StableOmega M] : ∃ b, ∀ x, p x → x < b := by
  refine not_cof.mp fun co => ?_
  obtain ⟨b,hb⟩ := h.hit {x | p x} dp (le.trans (reg.large dp co))
  obtain ⟨y,l⟩ := Ic.V_gt hi b
  obtain ⟨z,hz,yz⟩ := co y
  obtain ⟨x,hx,_,i,edge⟩ := hb z (l.trans_le yz)
  exact free _ hx _ hz i edge

end
end Puente.Transversal
