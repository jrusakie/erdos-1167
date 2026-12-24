import Certificado.Grandes

/-! Internal finite stems. Finiteness is computed using the model's ω. -/
namespace Puente
noncomputable section
namespace Fnt
variable {M A : Type} [SetModel M] [Cod M A] {s t : A → Prop}

theorem cons (h : Fnt M s) (a : A) : Fnt M (fun x => s x ∨ x = a) := by
  classical
  obtain ⟨n,e,w⟩ := h
  refine ⟨Om.succ n,⟨fun i => if i = n then a else e i,by fun_prop⟩,?_⟩
  rintro x (hx|rfl)
  · obtain ⟨i,l,rfl⟩ := w _ hx
    exact ⟨i,l.trans (Om.lt_succ_self _),by simp [l.ne]⟩
  exact ⟨n,Om.lt_succ_self _,by simp⟩

theorem or [Small M A] (h : Fnt M s) (dt : Df M t) (g : Fnt M t) :
    Fnt M (fun x => s x ∨ t x) := by
  obtain ⟨e,d,r⟩ : ∃ v, Df M v ∧ (∀ x, s x → v x) ∧ Fnt M v := by
    obtain ⟨n,u,f⟩ := h
    exact ⟨fun x => ∃ i, i < n ∧ u i = x,by fun_prop,f,n,u,fun _ l => l⟩
  suffices Fnt M (fun x => e x ∨ t x) from this.mono fun _ a => a.imp_left (r.1 _)
  refine ind (Q := fun p => Fnt M (fun x => e x ∨ p x)) (by fun_prop) ?_ ?_ ⟨t,dt⟩ g
  · intro p z
    exact r.2.mono fun x a => a.resolve_right (z x)
  intro p q a ih he
  exact (ih.cons a).mono fun x l => (or_assoc).mpr (l.imp_right (he x).mp)

theorem max [Small M A] [LinearOrder A] [IWO M A] (d : Df M s) (h : Fnt M s)
    (e : ∃ x, s x) : ∃ x, s x ∧ ∀ y, s y → y ≤ x := by
  refine ind (Q := fun p => (∃ x, p x) → ∃ x, p x ∧ ∀ y, p y → y ≤ x)
    (by fun_prop) ?_ ?_ ⟨s,d⟩ h e
  · rintro p z ⟨x,hx⟩; exact (z x hx).elim
  intro p q a ih r _
  by_cases ep : ∃ x, p x
  · obtain ⟨x,hx,hg⟩ := ih ep
    rcases le_total a x with l|l
    · exact ⟨x,(r _).mpr (Or.inl hx),fun y m =>
        ((r y).mp m).elim (hg y) fun e => e.trans_le l⟩
    exact ⟨a,(r _).mpr (Or.inr rfl),fun y m =>
        ((r y).mp m).elim (fun k => (hg y k).trans l) Eq.le⟩
  exact ⟨a,(r _).mpr (Or.inr rfl),fun y m =>
    (((r y).mp m).resolve_left fun l => ep ⟨y,l⟩).le⟩

end Fnt
end
end Puente
