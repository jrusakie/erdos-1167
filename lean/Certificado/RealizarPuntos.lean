import Certificado.Rondas

/-! The exact equations on a chosen level. The pair of parameters
in the second equation may even be repeated. -/
namespace Puente.Points
open StdTypes Tuples Cohen
noncomputable section
variable {M W B C D : Type} [SetModel M] [Cod M W] [Small M W] [LinearOrder W]
  [Cod M B] [Small M B] [Cod M C] [Small M C] [Cod M D] [Small M D]
  {k : Ic M} {m : Scheme k W} {H : Family k W B} {b : First m H}
  {K : Limits k W C} {c : Second b K} {U : Unary k W D}
  {Z : W → Prop} {y w : W} {i : k.V}

structure Basic (b : First m H) (Z : W → Prop) (y w : W) (i : k.V) : Prop where
  near : ∀ z, Z z → H (![z,w,y],i) = b.L (y,z,i)
  same : ∀ x, Z x → ∀ z, Z z → H (![x,z,w],i) = H (![x,z,y],i)

structure Middle (c : Second b K) (Z : W → Prop) (y w : W) (i : k.V) : Prop
    extends Basic b Z y w i where
  left : ∀ z, Z z → K (z,w,i) = K (z,y,i)
  right : ∀ z, Z z → K (w,z,i) = K (y,z,i)
  pair : (K (y,w,i),K (w,y,i),b.L (y,w,i)) = c.T (y,y,i)

theorem basic (b : First m H) (l : Slot Z y w)
    (e : ∀ z, add Z y z → A0 H b.L (y,z,w,i))
    (d : ∀ t, Within (add Z y) t → H (move y w t,i) = H (t,i)) : Basic b Z y w i := by
  refine ⟨fun z u => (e z (.inr u)).2,?_⟩
  intro x a z g
  have E : move y w ![x,z,y] = ![x,z,w] := by
    funext j
    fin_cases j
    · exact l.fixed a
    · exact l.fixed g
    exact here _ _
  have f := d ![x,z,y] (triple_in (.inr a) (.inr g) (.inl rfl))
  rwa [E] at f

theorem middle (c : Second b K) (l : Slot Z y w)
    (e : ∀ z, add Z y z → A1 H b.L K c.T (y,z,w,i))
    (d : ∀ t, Within (add Z y) t →
      times H (pairData b.L K) (move y w t,i) = times H (pairData b.L K) (t,i)) :
    Middle c Z y w i := by
  have base := basic b l (i := i) (fun _ u => (e _ u).1)
    (fun _ h => congrArg Prod.fst (d _ h))
  have g (z) (u : Z z) : K (z,w,i) = K (z,y,i) ∧ K (w,z,i) = K (y,z,i) := by
    have r := d ![z,y,z] (triple_in (.inr u) (.inl rfl) (.inr u))
    rw [move_mid l u u] at r
    exact ⟨congrArg (fun t => t.2.1) r,congrArg (fun t => t.2.2.1) r⟩
  exact ⟨base,fun _ u => (g _ u).1,fun _ u => (g _ u).2,(e _ (.inl rfl)).2⟩

variable [IWO M W]

theorem First.hit (b : First m H) (d : Df M Z) (r : b.p.Request y Z) (i : k.V) :
    ∃ w, Gap b.p.R y Z w ∧ Basic b Z y w i := by
  obtain ⟨w,a,e,f⟩ := b.ready.realize m.a b.cap (Z := ⟨Z,d⟩) r i
  exact ⟨w,a,basic b (a.slot r.2.2.1) e f⟩

theorem Second.hit (c : Second b K) (d : Df M Z) (r : c.p.Request y Z) (i : k.V) :
    ∃ w, Gap c.p.R y Z w ∧ Middle c Z y w i := by
  obtain ⟨w,a,e,f⟩ := c.ready.realize m.a c.cap (Z := ⟨Z,d⟩) r i
  exact ⟨w,a,middle c (a.slot r.2.2.1) e f⟩

omit [Small M D] in
theorem Third.hit (s : Third c U) (d : Df M Z) (r : s.p.Request y Z) (i : k.V) :
    ∃ w, Gap s.p.R y Z w ∧ Middle c Z y w i ∧ U (w,i) = U (y,i) := by
  obtain ⟨w,a,e,f⟩ := s.ready.realize m.a s.cap (Z := ⟨Z,d⟩) r i
  refine ⟨w,a,middle c (a.slot r.2.2.1) e (fun _ h => congrArg Prod.fst (f _ h)),?_⟩
  have t := congrArg Prod.snd (f ![y,y,y] (triple_in (.inl rfl) (.inl rfl) (.inl rfl)))
  change U (changeAt y w y,i) = U (y,i) at t
  rwa [here] at t

end
end Puente.Points
