import Certificado.CotaInferior

/-! Regular names for one value. A condition is queried only after
checking admissibility. -/
namespace Puente.Mag.Sequence
noncomputable section
variable {M A S : Type} [SetModel M] [Cod M A] [Cod M S] [Small M S]
  {k χ : Ic M} (c : Sequence k χ) {e a b : Point k} {i : χ.V}

abbrev Code (k : Ic M) (S : Type) [Cod M S] := Fn M (Raw k × S) Prop

@[mk_iff] structure Name (e : Point k) (t : Code k S) : Prop where
  dense : ∀ p, c.Adm e p → ∃ q, c.Adm e q ∧ q ≼ p ∧ ∃ s, t (q,s)
  mono : ∀ p, c.Adm e p → ∀ q, c.Adm e q → q ≼ p → ∀ s, t (p,s) → t (q,s)
  unique : ∀ p, c.Adm e p → ∀ s z, t (p,s) → t (p,z) → s = z
  close : ∀ p, c.Adm e p → ∀ s,
    (∀ q, c.Adm e q → q ≼ p → ∃ r, c.Adm e r ∧ r ≼ q ∧ t (r,s)) → t (p,s)

@[fun_prop] theorem df_name {x : A → Point k} {f : A → Code k S} (d : Df M x) (g : Df M f) :
    Df M (fun z => c.Name (x z) (f z)) := by simp_rw [name_iff]; fun_prop

def Decides (e : Point k) (t : Code k S) (a : Point k) (w : Raw k) (s : S) :=
  ∃ B : Sub k, c.Big e B ∧ t (c.stem e a w B,s)

@[fun_prop] theorem df_decides {x y : A → Point k} {f : A → Code k S} {g : A → Raw k}
    {r : A → S} (d : Df M x) (u : Df M f) (j : Df M y) (l : Df M g) (dr : Df M r) :
    Df M (fun z => c.Decides (x z) (f z) (y z) (g z) (r z)) := by unfold Decides; fun_prop

variable {c} {t : Code k S} {s z : S} {w q : Raw k}

omit [Small M S] in
theorem Decides.mono (d : c.Decides e t a w s) (h : c.Name e t) (l : a < e)
    (u : c.Adm a w) (g : c.Adm a q) (r : q ≼ w) : c.Decides e t a q s := by
  obtain ⟨B,m,p⟩ := d
  exact ⟨B,m,h.mono _ (u.stem l m) _ (g.stem l m) (stem_mono _ _ _ r fun _ v _ => v) _ p⟩

omit [Small M S] in
theorem Decides.unique (d : c.Decides e t a w s) (f : c.Decides e t a w z)
    (h : c.Name e t) (l : a < e) (u : c.Adm a w) : s = z := by
  obtain ⟨B,m,p⟩ := d
  obtain ⟨C,n,q⟩ := f
  let G : Sub k := ⟨fun x => B x ∧ C x,by fun_prop⟩
  have g : c.Adm e (c.stem e a w G) := u.stem l (m.inter n)
  exact h.unique _ g _ _
    (h.mono _ (u.stem l m) _ g (stem_mono _ _ _ (.refl _) fun _ v _ => v.1) _ p)
    (h.mono _ (u.stem l n) _ g (stem_mono _ _ _ (.refl _) fun _ v _ => v.2) _ q)

theorem Name.uniform (h : c.Name e t) :
    ∃ B : Sub k, c.Big e B ∧ ∀ a, a < e → ∀ w, c.Adm a w → ∀ s, c.Decides e t a w s →
      t (c.stem e a w B,s) := by
  let R (z : Point k × Raw k) (B : Sub k) := c.Big e B ∧
    (z.1 < e → c.Adm z.1 z.2 → ∀ s, c.Decides e t z.1 z.2 s → t (c.stem e z.1 z.2 B,s))
  have ex (z : Point k × Raw k) : ∃ B, R z B := by
    by_cases v : ∃ s, c.Decides e t z.1 z.2 s
    · obtain ⟨s,v⟩ := v
      obtain ⟨B,m,p⟩ := v
      refine ⟨B,m,fun l u s' n => ?_⟩
      exact (n.unique ⟨B,m,p⟩ h l u).symm ▸ p
    exact ⟨all k,c.big_all _,fun _ _ s n => (v ⟨s,n⟩).elim⟩
  obtain ⟨F,dF,g⟩ := choice (M := M) (R := R) (by unfold R; fun_prop) ex
  let B : Sub k := ⟨fun x => ∀ a, a < x → ∀ w, c.Adm a w → F (a,w) x,by fun_prop⟩
  have m : c.Big e B :=
    c.diag_big (P := fun a x => ∀ w, c.Adm a w → F (a,w) x) (by fun_prop)
      fun a l => big_shrink (by fun_prop) (fun ⟨_,i⟩ => i.card l)
        (B := fun w x => F (a,w) x) (by fun_prop) (fun _ _ => (g _).1)
  exact ⟨B,m,fun a l w u s d => h.mono _ (u.stem l (g (a,w)).1) _ (u.stem l m)
    (stem_mono _ _ _ (.refl _) fun _ f r => f _ r _ u) _ ((g (a,w)).2 l u s d)⟩

end
end Puente.Mag.Sequence
