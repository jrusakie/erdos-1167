import Certificado.ReflejoNivel

/-! Taking the limit of normal measures at the projected ordinals. -/
namespace Puente.Mag.Space
open Filter
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k χ : Ic M} (t : Space k)

abbrev ArrayU (k : Ic M) := Fn M (Places k) (Weight k)

def mix (U : ArrayU k) : Weight k := ⟨fun X => ∀ᶠ s in t.D, U s X,by fun_prop⟩

@[fun_prop] theorem df_mix {U : A → ArrayU k} (d : Df M U) :
    Df M (fun a => t.mix (U a)) := by unfold mix; apply Df.lam; fun_prop

theorem mix_iff (U : ArrayU k) {p : Point k → Prop} (d : Df M p) :
    Likes (t.mix U) p ↔ ∀ᶠ s in t.D, Likes (U s) p :=
  (likes_iff _ ⟨p,d⟩).trans (eventually_congr
    (Eventually.of_forall fun s => (likes_iff (U s) ⟨p,d⟩).symm))

theorem mix_valid {U : ArrayU k} (h : ∀ᶠ s in t.D, Valid (U s)) : Valid (t.mix U) := by
  refine ⟨(t.mix_iff _ (by fun_prop)).mpr (h.mono fun _ v => v.full),?_,?_⟩
  · intro X
    exact (t.mix_iff _ (by fun_prop)).trans ((eventually_congr
      (h.mono fun _ v => v.neg X)).trans (t.u.neg (by fun_prop)))
  · intro X Y l g
    apply (t.mix_iff _ (by fun_prop)).mpr
    change ∀ᶠ s in t.D, U s X at l
    change ∀ᶠ s in t.D, U s Y at g
    filter_upwards [h,l,g] with s v m n
    exact v.and _ _ m n

theorem mix_nm (a : k.Inacc) (l : χ.exp < k) {U : ArrayU k}
    (h : ∀ᶠ s in t.D, NM χ (t.z s) (U s)) : NM χ (cap k) (t.mix U) := by
  refine ⟨t.mix_valid (h.mono fun _ n => n.valid),?_,?_,?_,?_,l.trans_eq (cap_width _).symm⟩
  · apply (t.mix_iff _ (by fun_prop)).mpr
    filter_upwards [h] with s n
    exact n.valid.mono n.lt (by fun_prop) fun _ g => g.trans (t.lt s)
  · intro b hb
    apply (t.mix_iff _ (by fun_prop)).mpr
    filter_upwards [h,t.tail _ hb] with s n e
    exact n.tail _ e
  · intro B hb
    apply (t.mix_iff _ (by fun_prop)).mpr
    filter_upwards [h,t.diag (fun b s => U s (B b)) (by fun_prop) hb] with s n e
    exact n.normal _ e
  · exact fun b hb => (a.limit _ (width_lt hb)).trans_eq (cap_width _).symm

include t in
theorem terminal (a : k.Inacc) (l : χ.exp < k) {f : Layers k χ} (r : Ready f) :
    ∃ V, AllLevels f (cap k) V := by
  have : Nonempty (Family k χ) := ⟨emptyFamily k χ⟩
  obtain ⟨F,dF,g⟩ := choose_part (M := M) (p := fun s => ∃ V, AllLevels f (t.z s) V)
    (R := fun s V => AllLevels f (t.z s) V) (by unfold AllLevels Level; fun_prop)
    (by unfold AllLevels Level; fun_prop) (fun _ h => h)
  let U (i : χ.V) : ArrayU k := ⟨fun s => F s i,by fun_prop⟩
  have dU : Df M U := by unfold U; apply Df.lam; fun_prop
  have levels := (t.many a l r).mono g
  refine ⟨⟨fun i => t.mix (U i),by fun_prop⟩,fun i =>
    ⟨t.mix_nm a l (U := U i) (levels.mono fun _ e => (e i).1),?_,?_⟩⟩
  · exact (t.mix_iff _ (by fun_prop)).mpr (levels.mono fun _ e => (e i).2.1)
  · intro j hj X
    exact (eventually_congr (levels.mono fun _ e => (e i).2.2 _ hj X)).trans
      (t.mix_iff (U i) (by fun_prop)).symm

end
end Puente.Mag.Space
