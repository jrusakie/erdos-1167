import Certificado.RadoTipos

/-! Erdős–Rado for fixed arity over an arbitrary set model. -/
namespace Puente.ER
open StdTypes Tuples
noncomputable section
variable {M T W C : Type} [SetModel M]
  [Cod M T] [Small M T] [LinearOrder T] [IWO M T]
  [Cod M W] [Small M W] [LinearOrder W] [IWO M W]
  [Cod M C] [Small M C] {n : ℕ}
variable {v : Ic M}

theorem one (hi : Ic.omega M ≤ v) (hc : Ic.mk M C ≤ v)
    (hw : v < Ic.mk M W) {f : W → C} (d : Df M f) :
    ∃ (e : v.succ.V → W) (c : C), Df M e ∧ StrictMono e ∧ ∀ x, f (e x) = c := by
  have a : ∃ c, v < num M (fun x => f x = c) := by
    by_contra! h
    refine hw.not_ge ?_
    rw [← num_all]
    exact num_cover hi (p := fun _ : C => True) (by fun_prop) (by fun_prop)
      (R := fun c x => f x = c) (by fun_prop) (num_all.trans_le hc)
      (fun c _ => h c) (fun x _ => ⟨_,trivial,rfl⟩)
  obtain ⟨c,l⟩ := a
  obtain ⟨e,de,m,g⟩ := IWO.inside (X := {x | f x = c}) (by fun_prop) (Ic.succ_le.mpr l)
  exact ⟨e,c,de,m,g⟩

theorem general (n : ℕ) (hi : Ic.omega M ≤ v) (hc : Ic.mk M C ≤ v)
    (hw : v.tower n < Ic.mk M W) {f : (Fin (n+1) → W) → C} (d : Df M f) :
    ∃ (e : v.succ.V → W) (c : C), Df M e ∧ StrictMono e ∧
      ∀ a : Fin (n+1) → v.succ.V, StrictMono a → f (e ∘ a) = c := by
  induction n generalizing W with
  | zero =>
    rw [Ic.tower_zero] at hw
    have d1 : Df M (fun x : W => fun _ : Fin 1 => x) := Df.tuple fun _ => Df.id
    obtain ⟨e,c,de,m,g⟩ := one hi hc hw (d.comp d1)
    refine ⟨e,c,de,m,fun a _ => ?_⟩
    exact (congrArg f (show e ∘ a = fun _ => e (a 0) by funext i; fin_cases i; rfl)).trans (g _)
  | succ n ih =>
    rw [Ic.tower_succ] at hw
    have h := v.tower_ge n
    let F : Dye M W C (n+2) := ⟨f,d⟩
    obtain ⟨y,p,m,g⟩ := long_path (hi.trans h) (hc.trans h) hw F
    have dp : Df M (paint F p y) := by unfold paint; fun_prop
    obtain ⟨e,c,de,j,z⟩ := ih ((Ic.lt_succ _).trans_eq (Ic.mk_V _).symm) dp
    refine ⟨p.toFun ∘ e,c,p.df.comp de,m.comp j,fun a ma => ?_⟩
    let s (i : Fin (n+1)) := a i.castSucc
    have ms : StrictMono s := fun _ _ l => ma (Fin.castSucc_lt_castSucc_iff.mpr l)
    let t := a (Fin.last (n+1))
    have v' : prior (e ∘ s) (e t) := fun i => j (ma (Fin.castSucc_lt_last i))
    have r := (g _ _ v').trans (z s ms)
    have eq : (p.toFun ∘ e) ∘ a = (Fin.snoc (Tuples.image p (e ∘ s)) (p (e t)) :
        Fin (n+2) → W) := by
      funext i
      refine Fin.lastCases ?_ (fun u => ?_) i
      · rw [Fin.snoc_last]; rfl
      · rw [Fin.snoc_castSucc]; rfl
    rw [eq]
    exact r

theorem pairs (hi : Ic.omega M ≤ v) (hc : Ic.mk M C ≤ v)
    (hw : v.exp < Ic.mk M W) {f : W → W → C} (d : Df M (fun z : W × W => f z.1 z.2)) :
    ∃ (e : v.succ.V → W) (c : C), Df M e ∧ StrictMono e ∧
      ∀ x y, x < y → f (e x) (e y) = c := by
  have g : Df M (fun z : Fin 2 → W => f (read z 0) (read z 1)) :=
    d.comp (f := fun z : Fin 2 → W => (read z 0,read z 1)) (by fun_prop)
  obtain ⟨e,c,de,j,h⟩ := general 1 hi hc (by
    rw [show 1 = 0+1 from rfl,Ic.tower_succ,Ic.tower_zero]; exact hw) g
  refine ⟨e,c,de,j,fun x y l => h ![x,y] ?_⟩
  intro i j w
  fin_cases i <;> fin_cases j <;> first | exact l | contradiction

end
end Puente.ER
