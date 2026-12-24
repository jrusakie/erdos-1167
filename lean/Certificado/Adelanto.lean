import Certificado.Decisiones

/-! A pure one-point extension. Constancy of the colour and the
initial segment of the new reservoir must hold simultaneously. -/
namespace Puente.Mag.Sequence
noncomputable section
variable {M A S : Type} [SetModel M] [Cod M A] [Cod M S] [Small M S]
  {k χ : Ic M} (c : Sequence k χ) {e a b : Point k} {i : χ.V}

def Advance (e : Point k) (t : Code k S) (a : Point k) (w : Raw k) (b : Point k) (s : S) :=
  ∃ B : Sub k, a < b ∧ c.Big b B ∧ c.Decides e t b (c.stem b a w B) s

@[fun_prop] theorem df_advance {x y z : A → Point k} {f : A → Code k S} {g : A → Raw k}
    {r : A → S} (d : Df M x) (u : Df M f) (j : Df M y) (l : Df M g)
    (v : Df M z) (dr : Df M r) :
    Df M (fun o => c.Advance (x o) (f o) (y o) (g o) (z o) (r o)) := by
  unfold Advance; fun_prop

variable {c} {t : Code k S} {w : Raw k}

theorem projected (r : c.Active e i) (sm : Ic.mk M S < width e)
    (v : Likes (c.U e i) (fun b => ∃ s, c.Advance e t a w b s)) :
    ∃ (s : S) (L H : Sub k), Likes (c.U e i) H ∧
      ∀ b, H b → b < e ∧ c.o b = i ∧ a < b ∧ c.Big b L ∧
        c.Decides e t b (c.stem b a w L) s := by
  have n := r.n
  obtain ⟨s,_,hs⟩ := n.ultra.some (q := fun _ : S => True) (by fun_prop)
    (num_all.trans_lt sm) (p := fun s b => c.Advance e t a w b s) (by fun_prop)
    (((n.valid.eventually v.df).mpr v).mono fun _ ⟨s,g⟩ => ⟨s,trivial,g⟩)
  have f := (n.valid.eventually (by fun_prop)).mp hs
  have : Nonempty (Sub k) := ⟨zero k⟩
  obtain ⟨F,dF,g⟩ := choose_part (M := M) (p := fun b => c.Advance e t a w b s)
    (R := fun b (B : Sub k) => a < b ∧ c.Big b B ∧ c.Decides e t b (c.stem b a w B) s)
    (by fun_prop) (by fun_prop) (fun _ q => q)
  let L : Sub k := ⟨fun x => Likes (c.U e i) (fun b => F b x),by fun_prop⟩
  have diag := n.diag (B := fun x b => F b x ↔ L x) (by fun_prop) (by
    intro x _
    by_cases h : L x
    · exact n.valid.mono (p := fun b => F b x) h (by fun_prop) fun _ q => iff_of_true q h
    · have d : Df M (fun b => F b x) := by fun_prop
      exact n.valid.mono ((n.valid.compl d).mpr h) (by fun_prop) fun _ q => iff_of_false q h)
  let H : Sub k := ⟨fun b => b < e ∧ c.o b = i ∧ c.Advance e t a w b s ∧
    ∀ x, x < b → (F b x ↔ L x),by fun_prop⟩
  refine ⟨s,L,H,n.valid.inter n.lt (n.valid.inter (c.rank _ _ r) (n.valid.inter f diag)),?_⟩
  rintro b ⟨u,j,m,h⟩
  obtain ⟨l,d,v⟩ := g b m
  have eq : c.stem b a w (F b) = c.stem b a w L := by
    refine Prod.ext rfl (Fn.ext (funext fun x => propext ?_))
    change (_ ∨ _ ∨ _ ∧ x < b ∧ F b x ∧ _) ↔ (_ ∨ _ ∨ _ ∧ x < b ∧ L x ∧ _)
    by_cases z : x < b
    · rw [h _ z]
    simp only [z,false_and]
  rw [eq] at v
  exact ⟨u,j,l,(d.inter (c.lt_big b)).mono L.df fun _ q => (h _ q.2).mp q.1,v⟩

end
end Puente.Mag.Sequence
