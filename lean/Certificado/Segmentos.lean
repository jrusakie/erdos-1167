import Certificado.Ascenso

/-! Colour an initial segment of the successor by injecting it into
the predecessor and projecting to its cofinality. All monochromatic
sets have size at most the successor of a fixed small fibre.
-/
namespace Puente.Partition
open StdTypes Set
noncomputable section
variable {M W J : Type} [SetModel M] [Founded M] [Cod M W] [Small M W]
   [LinearOrder W] [IWO M W] {l v : Ic M}

omit [Founded M] in
theorem segment_bound {X : Set W} (dx : Df M (fun x => x ∈ X))
    (h : ∀ y ∈ X, num M (fun x => x ∈ X ∧ x < y) ≤ v) : countIn M X ≤ v.succ := by
  by_contra! big
  obtain ⟨e,de,m,he⟩ := IWO.inside dx (le_refl _)
  let t : (countIn M X).V := ⟨v.succ.val,big⟩
  have sm := num_inj (p := fun i => i < t) (q' := fun x => x ∈ X ∧ x < e t)
    (by fun_prop) (by fun_prop) de (fun i l => ⟨he _,m l⟩) (fun _ _ _ _ eq => m.injective eq)
  exact (not_le.mpr v.lt_succ) ((Ic.seg_at big).ge.trans (sm.trans (h _ (he t))))

omit [Founded M] in
theorem segments (hi : Ic.omega M ≤ l) :
    ∃ p : l.succ.V → Fn M l.succ.V l.V, Df M p ∧
      ∀ y x, x < y → ∀ z, z < y → p y x = p y z → x = z :=
  choice (M := M) (R := fun (y : l.succ.V) (p : Fn M l.succ.V l.V) =>
    ∀ x, x < y → ∀ z, z < y → p x = p z → x = z)
    (by fun_prop) fun y => num_bound_V (by fun_prop) hi (Ic.lt_succ_iff.mp (Ic.V_lt y))

theorem segment_colour (sing : l.Singular) :
    ∃ (c : l.succ.V → l.succ.V → l.cf.V) (b : l.cf.V → Ic M),
      Df M (fun z : l.succ.V × l.succ.V => c z.1 z.2) ∧ Df M b ∧
      (∀ j, Ic.omega M ≤ b j ∧ b j < l) ∧
      ∀ i (X : Set l.succ.V), Df M (fun x => x ∈ X) → Flat c i X → countIn M X ≤ b i := by
  obtain ⟨p,dp,hp⟩ := segments sing.inf
  obtain ⟨q,dq,hq⟩ := projection sing.inf
  let c (x y : l.succ.V) := q (p y x)
  let b (i : l.cf.V) := (max (Ic.omega M) (num M (fun x => q x = i))).succ
  refine ⟨c,b,by unfold c; fun_prop,by unfold b; fun_prop,
    fun j => ⟨(le_max_left _ _).trans (Ic.lt_succ _).le,
    sing.limit (le_max_left _ _) (max_lt sing.gt (hq j))⟩,?_⟩
  intro i X dx h
  refine segment_bound dx fun y hy => le_trans ?_ (le_max_right _ _)
  exact num_inj (by fun_prop) (by fun_prop) (p y).df
    (fun x hx => h _ hx.1 _ hy hx.2) (fun x hx z hz => hp y _ hx.2 _ hz.2)

def Wide (M : Type) [SetModel M] {W J : Type} [Cod M W] [Small M W] [LinearOrder W]
    (l : Ic M) (c : W → W → J) := ∀ i (X : Set W), Df M (fun x => x ∈ X) →
      l ≤ countIn M X → Flat c i X → False

theorem wide (sing : l.Singular) :
    ∃ c : l.succ.V → l.succ.V → l.cf.V, Df M (fun z : l.succ.V × l.succ.V => c z.1 z.2) ∧
      Wide M l c := by
  obtain ⟨c,b,dc,_,hb,h⟩ := segment_colour sing
  exact ⟨c,dc,fun i X dx big flat => (not_le.mpr (hb i).2) (big.trans (h i X dx flat))⟩

omit [IWO M W] in
theorem Wide.tail {c : W → W → J} (hc : Wide M l c) (hi : Ic.omega M ≤ l)
    {e : l.V → W} (de : Df M e) (me : StrictMono e) (u : l.V) (i : J)
    (h : ∀ x y, u < x → x < y → c (e x) (e y) = i) : False := by
  have d : Df M (fun x => x ∈ {x | u < x}) := by fun_prop
  refine hc i _ (df_image d de) ?_ ?_
  · rw [count_image d de me.injective.injOn]
    exact (Ic.V_tail hi u).ge
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,_,rfl⟩ l
    exact h x y hx (me.lt_iff_lt.mp l)

end
end Puente.Partition
