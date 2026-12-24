import Certificado.SeguridadMag

/-! A column of typical points. For a fixed level the points are
chosen in order, against both the previous region and all earlier
points of the same column. -/
namespace Puente.Points
open StdTypes Tuples Cohen
noncomputable section
variable {M W : Type} [SetModel M] [Cod M W] [Small M W] [LinearOrder W]
  {k : Ic M}

abbrev Region (M W : Type) [SetModel M] [Cod M W] := Fn M W Prop
abbrev Column (k : Ic M) (W : Type) [Cod M W] := Fn M k.V W
abbrev Index (k : Ic M) (W : Type) [Cod M W] [Small M W] := k.V × W × Region M W
abbrev Columns (k : Ic M) (W : Type) [Cod M W] [Small M W] := Fn M (Index k W) (Column k W)

def prior (p : Window k W) (B : Region M W) (y : W) (f : Column k W) (j : k.V) (z : W) :=
  p.R z ∧ z ≠ y ∧ (B z ∨ ∃ l, l < j ∧ f l = z)

omit [LinearOrder W] in
theorem prior_request (a : k.Inacc) (p : Window k W) (B : Region M W)
    (s : num M B < k) {y : W} (h : p.Y y) (f : Column k W) (j : k.V) :
    p.Request y (prior p B y f j) := by
  refine ⟨h,fun _ e => e.1,fun e => e.2.1 rfl,?_⟩
  have t : num M (fun z => ∃ l, l < j ∧ f l = z) < k :=
    (num_range (p := fun l => l < j) (by fun_prop) (by fun_prop) f.df
      (fun _ x => x)).trans_lt (Ic.V_lt j)
  exact (num_mono (by unfold prior; fun_prop) (by fun_prop) (fun _ e => e.2.2)).trans_lt
    (num_union a.uncountable B.df (by fun_prop) s t)

def Works (p : Window k W) (R : W → (W → Prop) → k.V → W → Prop)
    (F : Columns k W) :=
  ∀ a y, ∀ B : Region M W, p.Y y → num M B < k →
    let f := F (a,y,B)
    StrictMono f ∧ ∀ j, Gap p.R y (prior p B y f j) (f j) ∧ R y (prior p B y f j) a (f j)

variable [IWO M W]

theorem make_columns (a : k.Inacc) (p : Window k W)
    {R : W → (W → Prop) → k.V → W → Prop}
    (d : Df M (fun z : Index k W × W => R z.1.2.1 z.1.2.2 z.1.1 z.2))
    (hit : ∀ y, ∀ Z : W → Prop, Df M Z → p.Request y Z → ∀ i, ∃ w, Gap p.R y Z w ∧ R y Z i w) :
    ∃ F : Columns k W, Works p R F := by
  let T (u : Index k W) (j : k.V) (f : Column k W) (w : W) :=
    p.Y u.2.1 → num M u.2.2 < k →
      Gap p.R u.2.1 (prior p u.2.2 u.2.1 f j) w ∧ R u.2.1 (prior p u.2.2 u.2.1 f j) u.1 w
  have dt : Df M (fun z : Index k W × k.V × Column k W × W =>
      T z.1 z.2.1 z.2.2.1 z.2.2.2) := by
    let V (z : Index k W × k.V × Column k W × W) : Region M W :=
      ⟨prior p z.1.2.2 z.1.2.1 z.2.2.1 z.2.1,by unfold prior; fun_prop⟩
    have dV : Df M V := by unfold V; apply Df.lam; unfold prior; fun_prop
    exact Df.imp (by fun_prop) (Df.imp (by fun_prop) (Df.and
      (by unfold Gap prior; fun_prop)
      (d.comp (f := fun z => ((z.1.1,z.1.2.1,V z),z.2.2.2)) (by fun_prop))))
  have ex (u : Index k W) : ∃ f : Column k W, ∀ j, T u j f (f j) := by
    refine (IWO.wo (M := M) (α := k.V)).history u.2.1 (R := T u) (dt.comp (f := fun z => (u,z)) (by fun_prop)) ?_ ?_
    · intro j f g m w h
      have e : prior p u.2.2 u.2.1 f j = prior p u.2.2 u.2.1 g j := by
        funext x
        unfold prior
        exact propext (and_congr_right fun _ => and_congr_right fun _ => or_congr_right
          (exists_congr fun l => and_congr_right fun h => by rw [m l h]))
      unfold T at h ⊢
      rwa [← e]
    intro j f _
    by_cases v : p.Y u.2.1 ∧ num M u.2.2 < k
    · obtain ⟨w,h⟩ := hit _ _ (by unfold prior; fun_prop)
        (prior_request a p u.2.2 v.2 v.1 f j) u.1
      exact ⟨w,fun _ _ => h⟩
    exact ⟨u.2.1,fun x y => (v ⟨x,y⟩).elim⟩
  obtain ⟨F,dF,g⟩ := choice (M := M) (R := fun u f => ∀ j, T u j f (f j)) (by fun_prop) ex
  refine ⟨⟨F,dF⟩,?_⟩
  intro i y B h s
  have w := fun j => g (i,y,B) j h s
  refine ⟨?_,w⟩
  intro j l jl
  have b := (w j).1
  exact (w l).1.2.2 _ ⟨b.1,b.2.1.ne,.inr ⟨j,jl,rfl⟩⟩ b.2.1

end
end Puente.Points
