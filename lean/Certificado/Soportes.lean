import Certificado.Estratos

/-! A measure space with a projected ordinal and access to subsets
of the point space, obtained from a single local degree. -/
namespace Puente.Mag
open Filter
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k χ r : Ic M}

theorem point_bound (hi : Ic.omega M ≤ k) : Ic.mk M (Point k) ≤ k := by
  have sm := num_or hi (by fun_prop) (by fun_prop) ((width_size (cap k)).trans (cap_width _)).le
    ((num_single (cap k)).trans hi)
  have e : (fun x => x < cap k ∨ x = cap k) = fun _ => True :=
    funext fun x => propext (iff_true_intro (below x).lt_or_eq)
  rwa [e,num_all] at sm

theorem sub_bound (hi : Ic.omega M ≤ k) : Ic.mk M (Sub k) ≤ k.exp := by
  unfold Sub
  rw [← Ic.exp_mk]
  exact Ic.exp_mono (point_bound hi)

abbrev Places (k : Ic M) := Fn M (Sub k) Prop

structure Space (k : Ic M) where
  D : Filter (Places k)
  u : Normal k D (fun s X => s X)
  z : Places k → Point k
  dz : Df M z
  lt : ∀ s, z s < cap k
  tail : ∀ x, x < cap k → ∀ᶠ s in D, x < z s
  diag : ∀ p : Point k → Places k → Prop, Df M (fun t : Point k × Places k => p t.1 t.2) →
    (∀ x, x < cap k → ∀ᶠ s in D, p x s) → ∀ᶠ s in D, ∀ x, x < z s → p x s

theorem space (h : PartialSC k r) (le : k.exp ≤ r) : Nonempty (Space k) := by
  obtain ⟨D,u⟩ := h.2 _ ((sub_bound h.1.le).trans le)
  let f (x : k.V) : Sub k := ⟨fun y => inc x = y,by fun_prop⟩
  have df : Df M f := by unfold f; apply Df.lam; fun_prop
  have j : Function.Injective f := by
    intro x y e
    have q : f y (inc x) := e ▸ (show f x (inc x) from rfl)
    exact (inc_inj q).symm
  have v := u.restrict df j
  obtain ⟨z,dz,hz,t⟩ := v.seed h.1.le
  refine ⟨⟨D,u,fun s => inc (z s),by fun_prop,fun _ => inc_lt _,?_,?_⟩⟩
  · intro x l
    obtain ⟨a,rfl⟩ := as_inc l
    exact t a
  intro p d g
  have w := v.diag (fun b s => p (inc b) s)
    (d.comp (f := fun t : k.V × Places k => (inc t.1,t.2)) (by fun_prop)) (fun b => g _ (inc_lt b))
  filter_upwards [w,hz] with s l e x hx
  obtain ⟨b,rfl⟩ := as_inc (hx.trans (inc_lt _))
  exact l b ((e b).mpr hx)

namespace Space
variable (t : Space k)

instance : t.D.NeBot := t.u.ne

@[fun_prop] theorem df_z {a : A → Places k} (d : Df M a) :
    Df M (fun x => t.z (a x)) := t.dz.comp d

@[fun_prop] theorem df_ae {p : A → Places k → Prop}
    (d : Df M (fun z : A × Places k => p z.1 z.2)) :
    Df M (fun a => ∀ᶠ s in t.D, p a s) := t.u.eventually d

theorem agrees {p : Places k → Prop} (d : Df M p) :
    ∀ᶠ s in t.D, p s ↔ ∀ᶠ u in t.D, p u := by
  rcases t.u.split _ d with h|h
  · exact h.mono fun _ e => iff_of_true e h
  · exact h.mono fun _ e => iff_of_false e ((t.u.neg d).mp h)

theorem each [Small M A] [Nonempty A] {p : Places k → A → Prop}
    (dp : Df M (fun z : Places k × A => p z.1 z.2))
    (h : ∀ f : Places k → A, Df M f → ∀ᶠ s in t.D, p s (f s)) :
    ∀ᶠ s in t.D, ∀ x, p s x := by
  obtain ⟨f,df,hf⟩ := choose_part (p := fun s => ∃ a, ¬p s a) (R := fun s a => ¬p s a)
    (Df.ex dp.not) dp.not (fun _ e => e)
  filter_upwards [h f df] with s l x
  by_contra v
  exact hf s ⟨x,v⟩ l

theorem high (a : k.Inacc) (i : Ic M) (l : i < k) : ∀ᶠ s in t.D, i < width (t.z s) := by
  have g := a.limit _ l
  obtain ⟨a,ha,w⟩ := represented (g.trans_eq (cap_width _).symm)
  filter_upwards [t.tail a ha] with s h
  exact (Ic.lt_exp _).trans_le (w.ge.trans (Ic.card_le.mpr (Od.mono h.le)))

end Space
end
end Puente.Mag
