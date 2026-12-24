import Certificado.Magidor

/-! Read a family of lower names at the first record of a given rank.
The mark is persistent and unique, but need not be present yet. -/
namespace Puente.Mag.Sequence
noncomputable section
variable {M S A : Type} [SetModel M] [Cod M S] [Small M S] [Cod M A]
  {k χ : Ic M} (c : Sequence k χ) {e : Point k} {a : k.V} {p q : Raw k}
  {i : χ.V}

abbrev Lower (k : Ic M) (S : Type) [Cod M S] [Small M S] := Fn M k.V (Code k S)

def ValidLower (t : Lower k S) := ∀ a, c.Name (inc a) (t a)

def component (t : Lower k S) (i : χ.V) : Code k S :=
  ⟨fun z => ∀ q, c.Adm (cap k) q → q ≼ z.1 → ∀ a, c.Mark q i (inc a) →
    ∀ x, t a (cut (inc a) q,x) → x = z.2,by fun_prop⟩

@[fun_prop] theorem df_component {t : A → Lower k S} {i : A → χ.V} (d : Df M t) (u : Df M i) :
    Df M (fun x => c.component (t x) (i x)) := by
  unfold component; apply Df.lam; fun_prop

variable {c} {t : Lower k S} {x : S}

theorem cut_replace (h : c.Adm e q) (p : Raw k) :
    cut e (replaceBelow e q p) = q := by
  refine Prod.ext (Fn.ext' fun y => propext ?_) (Fn.ext' fun y => propext ?_)
  · exact ⟨fun u => u.1.resolve_right (fun v => u.2.not_ge v.2),
      fun u => ⟨Or.inl u,h.below u⟩⟩
  exact ⟨fun u => u.1.resolve_right (fun v => u.2.not_ge v.2),
    fun u => ⟨Or.inl u,h.lt _ u⟩⟩

theorem ValidLower.at_mark (d : c.ValidLower t) (h : c.Adm (cap k) p)
    (m : c.Mark p i (inc a)) :
    c.component t i (p,x) ↔ t a (cut (inc a) p,x) := by
  constructor
  · intro r
    refine (d a).close _ (h.cut m.1) x ?_
    intro u v l
    obtain ⟨w,g,f,s,z⟩ := (d a).dense u v
    have e := replace_refines (f.trans l)
    have b := h.replace m.1 g
    have eq : s = x := r _ b e a (m.mono e) _ (by rw [cut_replace g]; exact z)
    exact ⟨w,g,f,eq ▸ z⟩
  intro r q g f b v s z
  have E := inc_inj (v.unique g (m.mono f))
  subst b
  exact (d a).unique _ (g.cut v.1) s x z
    ((d a).mono _ (h.cut m.1) _ (g.cut v.1) (cut_mono _ f) _ r)

theorem ValidLower.appear (d : c.ValidLower t) (h : c.Adm (cap k) p) (i : χ.V) :
    ∃ q, c.Adm (cap k) q ∧ q ≼ p ∧ ∃ a s, c.Mark q i (inc a) ∧ t a (cut (inc a) q,s) := by
  obtain ⟨r,g,f,b,m⟩ := h.mark i
  obtain ⟨a,rfl⟩ := as_inc (g.below m.1)
  obtain ⟨w,v,e,s,z⟩ := (d a).dense _ (g.cut m.1)
  have l := replace_refines e
  exact ⟨_,g.replace m.1 v,l.trans f,a,s,m.mono l,by rw [cut_replace v]; exact z⟩

theorem ValidLower.name (d : c.ValidLower t) (i : χ.V) :
    c.Name (cap k) (c.component t i) := by
  constructor
  · intro p h
    obtain ⟨q,g,f,a,s,m,r⟩ := d.appear h i
    exact ⟨q,g,f,s,(d.at_mark g m).mpr r⟩
  · intro p _ q _ l s v r b f
    exact v _ b (f.trans l)
  · intro p h s z v w
    obtain ⟨q,g,f,a,x,m,e⟩ := d.appear h i
    exact (v q g f a m x e).symm.trans (w q g f a m x e)
  intro p h s v q g f a m x e
  obtain ⟨r,b,l,z⟩ := v q g f
  exact z r b (.refl _) a (m.mono l) _
    ((d a).mono _ (g.cut m.1) _ (b.cut (l.1 _ m.1)) (cut_mono _ l) _ e)

end
end Puente.Mag.Sequence
