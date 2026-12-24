import Certificado.Perfiles

/-! A large set of points approached from the left with cofinality κ,
and a separate reserve immediately to the right of each working point. -/
namespace Puente.Cohen
noncomputable section
variable {M W : Type} [SetModel M] [Cod M W] [Small M W] [LinearOrder W]
  [IWO M W] {k v : Ic M}

def Gap {B : Type} [LinearOrder B] (R : B → Prop) (y : B) (Z : B → Prop) (w : B) :=
  R w ∧ w < y ∧ ∀ z, Z z → z < y → z < w

def Plenty (k : Ic M) (S : W → Prop) (y : W) :=
  ∀ Z : Fn M W Prop, (∀ z, Z z → S z) → num M Z < k → k ≤ num M (Gap S y Z)

structure Reserve {B : Type} [LinearOrder B] (R S : B → Prop) : Prop where
  sub : ∀ x, S x → R x
  spare : ∀ y, S y → ∃ z, R z ∧ y < z ∧ ∀ x, S x → y < x → z < x

theorem unbounded_tail (a : Ic.omega M < k) (b : k.V) : k ≤ num M (fun x => b < x) := by
  by_contra! h
  have g := num_union a (by fun_prop) (by fun_prop) (Ic.le_small a b) h
  refine g.not_ge ?_
  refine ((Ic.mk_V k).symm.trans (num_all (M := M)).symm).trans_le ?_
  exact num_mono (by fun_prop) (by fun_prop) fun _ _ => le_or_gt _ _

theorem plenty_of_sequence (a : k.Inacc) {S : W → Prop} (d : Df M S)
    {f : k.V → W} (df : Df M f) (j : StrictMono f) (p : ∀ i, S (f i))
    {y : W} (l : ∀ i, f i < y) (c : ∀ z, S z → z < y → ∃ i, z < f i) : Plenty k S y := by
  intro Z h s
  have := k.V_pos a.inf
  obtain ⟨g,dg,hg⟩ := choose_part (M := M) (p := fun z => Z z ∧ z < y)
    (R := fun z i => z < f i) (by fun_prop) (by fun_prop)
    (fun z hz => c _ (h _ hz.1) hz.2)
  obtain ⟨b,hb⟩ := Ic.cf_bdd_on (by fun_prop : Df M (fun z => Z z ∧ z < y))
    (((num_mono (by fun_prop) Z.df fun _ u => u.1).trans_lt s).trans_eq a.eq.symm) dg
  refine (unbounded_tail a.uncountable b).trans (num_inj (by fun_prop)
    (by unfold Gap; fun_prop) df ?_ (fun _ _ _ _ h => j.injective h))
  exact fun i w => ⟨p i,l i,fun z t v =>
    (hg z ⟨t,v⟩).trans (j ((hb _ ⟨t,v⟩).trans w))⟩

theorem above (a : k.Inacc) (r : v.Regular) (l : k < v)
    {e : v.V → W} (d : Df M e) (j : StrictMono e) (x : v.V) :
    ∃ b, x < b ∧ Plenty k (fun y => y ∈ Set.range e) (e b) := by
  obtain ⟨f,df,m,h,_⟩ := Ic.spaced r.inf (A := k.V)
    (fun i => ((Ic.V_lt i).trans l).trans_eq r.eq.symm)
    (Df.const x) (Df.id (α := v.V))
  obtain ⟨b,hb,w⟩ := IWO.min (M := M) (p := fun b => ∀ i, f i < b)
    (by fun_prop) (Ic.cf_bdd_map (((Ic.mk_V k).trans_lt l).trans_eq r.eq.symm) df)
  obtain ⟨i⟩ := k.V_pos a.inf
  refine ⟨b,(h i).trans_lt (hb i),plenty_of_sequence a (df_range d)
    (d.comp df) (j.comp m) (fun u => ⟨_,rfl⟩) (fun u => j (hb u)) ?_⟩
  rintro _ ⟨u,rfl⟩ z
  have ub := j.lt_iff_lt.mp z
  by_contra! p
  apply ub.not_ge
  apply w
  intro i
  obtain ⟨s,t⟩ := Ic.later a.uncountable i
  exact (m t).trans_le (j.le_iff_le.mp (p s))

theorem enough (a : k.Inacc) (r : v.Regular) (l : k < v)
    {e : v.V → W} (de : Df M e) (j : StrictMono e) :
    ∃ f : v.V → W, Df M f ∧ StrictMono f ∧ ∀ i, f i ∈ Set.range e ∧
      Plenty k (fun z => z ∈ Set.range e) (f i) := by
  have d := df_range de
  obtain ⟨g,dg,hg⟩ := choice (M := M) (R := fun x b => x < b ∧
    Plenty k (fun z => z ∈ Set.range e) (e b))
    (by unfold Plenty Gap; fun_prop) (above a r l de j)
  obtain ⟨p,dp,_,_,hp⟩ := Ic.spaced r.inf
    (fun i : v.V => (Ic.V_lt i).trans_eq r.eq.symm) Df.id dg
  refine ⟨e ∘ g ∘ p,de.comp (dg.comp dp),?_,fun i => ⟨⟨_,rfl⟩,(hg _).2⟩⟩
  exact fun _ y w => j ((hp _ _ w).trans (hg (p y)).1)

omit [Small M W] [IWO M W] in
theorem reserve (r : v.Regular) (hi : Ic.omega M < v)
    {e : v.V → W} (d : Df M e) (j : StrictMono e) :
    ∃ f : v.V → W, Df M f ∧ StrictMono f ∧
      Reserve (fun y => y ∈ Set.range e) (fun y => y ∈ Set.range f) := by
  obtain ⟨s,ds,h⟩ := choice (M := M) (R := fun x y : v.V => x < y)
    (by fun_prop) (Ic.later hi)
  obtain ⟨p,dp,m,_,hp⟩ := Ic.spaced r.inf
    (fun i : v.V => (Ic.V_lt i).trans_eq r.eq.symm) Df.id ds
  refine ⟨e ∘ p,d.comp dp,j.comp m,⟨?_,?_⟩⟩
  · rintro _ ⟨_,rfl⟩; exact ⟨_,rfl⟩
  rintro _ ⟨i,rfl⟩
  refine ⟨e (s (p i)),⟨_,rfl⟩,j (h _),?_⟩
  rintro _ ⟨u,rfl⟩ v
  exact j (hp i u ((j.comp m).lt_iff_lt.mp v))

end
end Puente.Cohen
