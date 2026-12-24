import Certificado.Adelanto

/-! Locating the first point whose rank reaches i. -/
namespace Puente.Mag.Sequence
noncomputable section
variable {M : Type} [SetModel M] {k χ : Ic M} (c : Sequence k χ)
  {e a b : Point k} {i : χ.V} {p : Raw k} {L H : Sub k}

def guide (i : χ.V) (L H : Sub k) : Sub k :=
  ⟨fun x => (c.o x < i → L x) ∧ (c.o x = i → H x) ∧ (i < c.o x → c.U x i H),by fun_prop⟩

variable {c}

theorem big_guide (r : c.Active e i) (h : Likes (c.U e i) H)
    (g : ∀ b, H b → c.o b = i ∧ c.Big b L) : c.Big e (c.guide i L H) := by
  intro j u
  have v := u.n.valid
  rcases lt_trichotomy j i with m|rfl|m
  · have t : c.U e j L := (c.coh e i r j m L).mpr (r.n.valid.mono h (by fun_prop) (by
      intro b l
      obtain ⟨e,z⟩ := g b l
      exact (likes_iff _ _).mp (z _ (Or.inr (m.trans_eq e.symm)))))
    exact v.mono (v.inter (c.rank _ _ u) ((likes_iff _ _).mpr t)) (c.guide i L H).df
      fun _ s => ⟨fun _ => s.2,fun e => (m.ne (s.1.symm.trans e)).elim,
        fun l => (m.asymm (l.trans_eq s.1)).elim⟩
  · exact v.mono (v.inter (c.rank _ _ u) h) (c.guide _ L H).df fun _ s =>
      ⟨fun l => (l.ne s.1).elim,fun _ => s.2,fun l => (l.ne' s.1).elim⟩
  · have t := (c.coh _ _ u _ m H).mp ((likes_iff _ _).mp h)
    exact v.mono (v.inter (c.rank _ _ u) t) (c.guide i L H).df fun _ s =>
      ⟨fun l => (m.asymm (s.1.symm.trans_lt l)).elim,
        fun f => (m.ne (f.symm.trans s.1)).elim,fun _ => s.2⟩

theorem Adm.first (h : c.Adm e p) (m : p.1 a) (r : c.Active e i)
    (z : Likes (c.U e i) H) (g : ∀ x, p.2 x → a < x → c.guide i L H x) :
    ∃ q b, c.Adm e q ∧ q ≼ p ∧ q.1 b ∧ H b ∧ a < b ∧
      ∀ y, q.1 y → a < y → y < b → c.o y < i := by
  obtain ⟨x,⟨l,s⟩,v⟩ := IWO.min (M := M) (p := fun b => a < b ∧ (b = e ∨ p.1 b ∧ i ≤ c.o b))
    (by fun_prop) ⟨e,h.below m,Or.inl rfl⟩
  have prior (y) (u : p.1 y) (d : a < y) (t : y < x) : c.o y < i :=
    lt_of_not_ge fun f => t.not_ge (v _ ⟨d,Or.inr ⟨u,f⟩⟩)
  have step (s : x = e ∨ p.1 x) (u : c.Active x i) (b : Likes (c.U x i) H) :
      ∃ q b, c.Adm e q ∧ q ≼ p ∧ q.1 b ∧ H b ∧ a < b ∧
        ∀ y, q.1 y → a < y → y < b → c.o y < i := by
    obtain ⟨y,q,hq,f,o,t,_,j,w,k⟩ := h.add_at s u b
    exact ⟨q,y,hq,f,o,j,w _ m l,fun b hb ab by' =>
      prior _ (((k _).mp hb).resolve_right by'.ne) ab (by'.trans t)⟩
  rcases s with rfl|⟨u,t⟩
  · exact step (Or.inl rfl) r z
  have d := g x (h.sub _ u) l
  rcases t.eq_or_lt with q|q
  · exact ⟨p,x,h,.refl _,u,d.2.1 q.symm,l,prior⟩
  exact step (Or.inr u) (Or.inr q) ((likes_iff _ _).mpr (d.2.2 q))

end
end Puente.Mag.Sequence
