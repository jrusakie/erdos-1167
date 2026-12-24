import Certificado.Agrupar

/-! Mask the irrelevant part of a lower code, and compare the two
regular forcing relations whenever the tail is safe. -/
namespace Puente.Mag.Sequence
noncomputable section
variable {M S A : Type} [SetModel M] [Cod M S] [Small M S] [Cod M A]
  {k χ : Ic M} (c : Sequence k χ) {e : Point k} {a : k.V} {p q : Raw k}
  {t : Code k S} {x : S} {B : Sub k}

def restrictCode (e : Point k) (t : Code k S) : Code k S :=
  ⟨fun z => c.Adm e z.1 ∧ t z,by fun_prop⟩

@[fun_prop] theorem df_restrictCode {e : A → Point k} {t : A → Code k S}
    (d : Df M e) (g : Df M t) :
    Df M (fun x => c.restrictCode (e x) (t x)) := by
  unfold restrictCode; apply Df.lam; fun_prop

def lowerCode (t : Code k S) (B : Sub k) (a : k.V) : Code k S :=
  c.restrictCode (inc a) (c.lowCode (cap k) (inc a) B t)

@[fun_prop] theorem df_lowerCode {t : A → Code k S} {b : A → Sub k} {a : A → k.V}
    (d : Df M t) (f : Df M b) (g : Df M a) :
    Df M (fun x => c.lowerCode (t x) (b x) (a x)) := by unfold lowerCode; fun_prop

def Safe (p : Raw k) (a : k.V) (B : Sub k) :=
  ∀ x, p.2 x → inc a < x → B x

variable {c}

theorem Name.restrict (h : c.Name e t) : c.Name e (c.restrictCode e t) := by
  constructor
  · intro p v
    obtain ⟨q,g,z,x,l⟩ := h.dense _ v
    exact ⟨q,g,z,x,g,l⟩
  · exact fun p v q g z x l => ⟨g,h.mono _ v _ g z x l.2⟩
  · exact fun p v x y g z => h.unique _ v _ _ g.2 z.2
  exact fun p v x l => ⟨v,h.close _ v x fun _ g z =>
    (l _ g z).imp fun _ f => ⟨f.1,f.2.1,f.2.2.2⟩⟩

theorem Pure.lower (h : c.Pure (cap k) t B) (d : c.Name (cap k) t) (a : k.V) :
    c.Name (inc a) (c.lowerCode t B a) := (h.name d (inc_lt a)).restrict

theorem Safe.mono (h : Safe p a B) (g : q ≼ p) : Safe q a B :=
  fun _ e => h _ (g.2 _ e)

theorem Pure.iff_lower (h : c.Pure (cap k) t B) (d : c.Name (cap k) t)
    (v : c.Adm (cap k) p) (m : p.1 (inc a)) (s : Safe p a B) :
    t (p,x) ↔ c.lowerCode t B a (cut (inc a) p,x) := by
  have g := h.lower d a
  constructor
  · intro u
    refine g.close _ (v.cut m) _ ?_
    intro r j b
    obtain ⟨w,n,f,z,l⟩ := g.dense r j
    have e := replace_refines (f.trans b)
    have r0 := v.replace m n
    have r1 := replace_stem (B := B) v n m (fun _ q y => ⟨s _ q y,c.active_cap _⟩)
    have eq := d.unique _ r0 x z (d.mono _ v _ r0 e _ u)
      (d.mono _ (n.stem (inc_lt a) h.1) _ r0 r1 _ l.2)
    exact ⟨w,n,f,eq.symm ▸ l⟩
  intro u
  exact d.mono _ ((v.cut m).stem (inc_lt a) h.1) _ v
    (to_stem m (.refl _) (fun _ q y => ⟨v.lt _ q,s _ q y,c.active_cap _⟩)) _ u.2

end
end Puente.Mag.Sequence
