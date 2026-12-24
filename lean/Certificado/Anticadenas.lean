import Certificado.PequenosCohen

/-! Two colours of indices suffice to rule out a large antichain.
Three mutually conflicting conditions with the same pair of indices
would give the middle condition two different bits at one coordinate. -/
namespace Puente.Cohen
noncomputable section
variable {M X W : Type} [SetModel M] [Cod M X] [Small M X] {k v : Ic M}
  [Cod M W] [Small M W] [LinearOrder W] [IWO M W]

theorem triangle (hi : Ic.omega M ≤ v) (hw : v.exp < Ic.mk M W)
    {f : W → Cohen k X} (d : Df M f) (s : ∀ i, num M (f i).val ≤ v) :
    ∃ i j, i < j ∧ Compatible (f i) (f j) := by
  by_contra! h
  have : Nonempty v.V := v.V_pos hi
  obtain ⟨g,dg,hg⟩ := choice (M := M) (R := fun i (g : Fn M (X × Prop) v.V) =>
      ∀ x, (f i).val x → ∀ y, (f i).val y → g x = g y → x = y) (by fun_prop)
    (fun i => num_bound (f i).val.df ((s i).trans_eq (Ic.mk_V _).symm))
  let C (z : W × W) (u : v.V × v.V) := z.1 < z.2 → ∃ x b c, b ≠ c ∧
    assigns (f z.1) x b ∧ assigns (f z.2) x c ∧ g z.1 (x,b) = u.1 ∧ g z.2 (x,c) = u.2
  obtain ⟨F,dF,m⟩ := choice (M := M) (R := C) (by unfold C; fun_prop) (by
    rintro ⟨i,j⟩
    by_cases l : i < j
    · have a := h i j l
      unfold Compatible at a
      push Not at a
      obtain ⟨x,b,c,p,q,r⟩ := a
      exact ⟨(g i (x,b),g j (x,c)),fun _ => ⟨x,b,c,r,p,q,rfl,rfl⟩⟩
    exact ⟨(this.some,this.some),fun e => (l e).elim⟩)
  obtain ⟨e,u,_,j,z⟩ := ER.pairs hi (Ic.pair_le hi (Ic.mk_V v).le (Ic.mk_V v).le)
    hw (f := fun i j => F (i,j)) dF
  have large := hi.trans_lt v.lt_succ
  let i := (v.succ.V_pos large.le).some
  obtain ⟨b,t⟩ := Ic.later large i
  obtain ⟨c,l⟩ := Ic.later large b
  have x (a b : v.succ.V) (p : a < b) : C (e a,e b) u := (z _ _ p) ▸ m _
  obtain ⟨y,d₁,d₂,n₁,m₁,m₂,b₁,b₂⟩ := x _ _ t (j t)
  obtain ⟨w,d₃,d₄,n,m₃,m₄,b₃,b₄⟩ := x _ _ (t.trans l) (j (t.trans l))
  obtain ⟨r,d₅,d₆,n₂,m₅,m₆,b₅,b₆⟩ := x _ _ l (j l)
  have h₁ := hg _ _ m₁ _ m₃ (b₁.trans b₃.symm)
  have h₂ := hg _ _ m₄ _ m₆ (b₄.trans b₆.symm)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₂
  have h₃ := (f (e b)).property.2 _ _ _ m₂ m₅
  -- The conflicts on the outside pair have opposite bits to those
  -- on the middle row, which is impossible for a binary alphabet.
  subst d₅
  apply n
  apply propext
  constructor
  · intro l
    by_contra m
    exact n₂ (propext (iff_of_false (fun u => n₁ (propext (iff_of_true l u))) m))
  · intro l
    by_contra m
    exact n₁ (propext (iff_of_false m (fun u => n₂ (propext (iff_of_true u l)))))

end
end Puente.Cohen
