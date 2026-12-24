import Certificado.Ternas

/-!
Two internal reductions using unequal bits. One separates triangles
in a power set. The other turns a pair colouring into a triple
colouring by tagging a coordinate with the bit on its left.
-/
namespace Puente.Partition
open StdTypes Dlt Set
noncomputable section
variable {M Γ W J N : Type} [SetModel M] [Founded M] [Cod M Γ] [Small M Γ]
  [Cod M W] [Small M W] [LinearOrder W] [IWO M W]
  [Cod M J] [Small M J] [Cod M N] [Small M N] {l : Ic M}

theorem avoid (a : Γ) (big : Ic.omega M ≤ Ic.mk M Γ) (sm : Ic.mk M J ≤ Ic.mk M Γ) :
    ∃ j : J → Γ, Df M j ∧ Function.Injective j ∧ ∀ x, j x ≠ a := by
  let X := {x | x ≠ a}
  have dx : Df M (fun x => x ∈ X) := by unfold X; simp only [ne_eq]; fun_prop
  have du : Df M (fun x => x ∈ (univ : Set Γ)) := by simp; fun_prop
  have h := count_delete du dx (big.trans_eq (enum_in _ _).symm) (subset_univ X) a
    (fun x _ => Classical.em (x = a))
  have : Fact (Df M (fun x => x ∈ X)) := ⟨dx⟩
  rw [count_sub,enum_in] at h
  obtain ⟨j,dj,hj⟩ := Ic.mk_le.mp (sm.trans_eq h.symm)
  exact ⟨fun x => (j x).val,by fun_prop,Subtype.val_injective.comp hj,fun x => (j x).property⟩

omit [Founded M] in
theorem bits (hi : Ic.omega M ≤ Ic.mk M J) (sm : Ic.mk M N ≤ (Ic.mk M J).exp) :
    ∃ (h : N → Fn M J Prop) (a : N → N → J), Df M h ∧ Df M (fun z : N × N => a z.1 z.2) ∧
      ∀ m n, m ≠ n → h m (a m n) ≠ h n (a m n) := by
  rw [Ic.exp_mk] at sm
  obtain ⟨h,dh,ih⟩ := Ic.mk_le.mp sm
  obtain ⟨j,_⟩ := Ic.infinite.mp hi
  have : Nonempty J := ⟨j Om.zero⟩
  obtain ⟨a,da,ha⟩ := choose_part (M := M) (p := fun z : N × N => z.1 ≠ z.2)
    (R := fun z i => h z.1 i ≠ h z.2 i) (by simp only [ne_eq]; fun_prop)
    (by simp only [ne_eq]; fun_prop) (by
      rintro ⟨m,n⟩ ne
      by_contra! eq
      exact ne (ih (Fn.ext' eq)))
  exact ⟨h,fun m n => a (m,n),dh,da,fun m n ne => ha (m,n) ne⟩

def Triangle {W Γ : Type} [LinearOrder W] (c : W → W → Γ) :=
  ∀ x y z, x < y → y < z → c x y = c x z → c x y = c y z → False

omit [Founded M] [IWO M W] in
theorem triangle (hi : Ic.omega M ≤ Ic.mk M Γ) (sm : Ic.mk M W ≤ (Ic.mk M Γ).exp) :
    ∃ c : W → W → Γ, Df M (fun z : W × W => c z.1 z.2) ∧ Triangle c := by
  obtain ⟨h,a,_,da,ha⟩ := bits hi sm
  refine ⟨a,da,fun x y z xy yz xz eq => ?_⟩
  have p := ha x y xy.ne
  have q := ha x z (xy.trans yz).ne
  have r := ha y z yz.ne
  rw [← xz] at q
  rw [← eq] at r
  exact r (propext (by constructor
                       · intro b; by_contra d; exact p (propext (by tauto))
                       · intro b; by_contra d; exact q (propext (by tauto))))

theorem no_triangle [Nonempty W] {k : Γ → Ic M} (low : ∀ i, Ic.nat M 3 ≤ k i)
    (hi : Ic.omega M ≤ Ic.mk M Γ) (sm : Ic.mk M W ≤ (Ic.mk M Γ).exp) :
    ∃ f : Finset W → Γ, Bad k 2 f := by
  obtain ⟨c,dc,hc⟩ := triangle hi sm
  obtain ⟨f,df,hf⟩ := col2 dc
  refine ⟨f,df,?_⟩
  intro i X dx big hom
  obtain ⟨x,m,hx⟩ := few dx ((low i).trans big)
  have he (u v : Fin 3) (uv : u < v) : c (x u) (x v) = i :=
    (hf _ _ (m uv)).symm.trans (hom2_iff.mp hom _ (hx u) _ (hx v) (m uv))
  exact hc _ _ _ (m (show (0 : Fin 3) < 1 by decide)) (m (show (1 : Fin 3) < 2 by decide))
    ((he 0 1 (by decide)).trans (he 0 2 (by decide)).symm)
    ((he 0 1 (by decide)).trans (he 1 2 (by decide)).symm)

def Chains (c : W → W → N) (X : Set W) :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x < y → y < z → c x y = c y z

theorem bit_step [Nonempty W] {c : W → W → N} (dc : Df M (fun z : W × W => c z.1 z.2))
    (hi : Ic.omega M ≤ Ic.mk M Γ) (sm : Ic.mk M N ≤ (Ic.mk M Γ).exp) (a : Γ) :
    ∃ f : Finset W → Γ, Df M f ∧ ∀ i X, Df M (fun x => x ∈ X) → Ic.nat M 4 ≤ countIn M X →
      Hom 3 X (fun s => f s = i) → i = a ∧ Chains c X := by
  obtain ⟨h,b,dh,db,hb⟩ := bits hi sm
  obtain ⟨e,de,ie,ne⟩ := avoid a hi (Ic.pair_le hi le_rfl
    (Ic.mk_le.mpr (Sq.of_inf (Ic.infinite.mp hi)).prop_le) :
    Ic.mk M (Γ × Prop) ≤ Ic.mk M Γ)
  let d (m n : N) := (b m n,h m (b m n))
  have dd : Df M (fun z : N × N => d z.1 z.2) := by unfold d; fun_prop
  let : DecidableEq N := Classical.typeDecidableEq N
  let g (x y z : W) := if c x y = c y z then a else e (d (c x y) (c y z))
  obtain ⟨f,df,hf⟩ := col3 (M := M) (g := g) (by unfold g; fun_prop)
  refine ⟨f,df,?_⟩
  intro i X dx big hom
  have eq (x y z : W) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
      (xy : x < y) (yz : y < z) : g x y z = i :=
    (hf x y z xy yz).symm.trans (hom3_iff.mp hom x hx y hy z hz xy yz)
  by_cases ia : i = a
  · subst i
    refine ⟨rfl,?_⟩
    intro x hx y hy z hz xy yz
    by_contra n
    exact ne _ (by simpa [g,n] using eq x y z hx hy hz xy yz)
  obtain ⟨x,m,hx⟩ := few dx big
  have l := eq _ _ _ (hx 0) (hx 1) (hx 2) (m (by decide)) (m (by decide))
  have r := eq _ _ _ (hx 1) (hx 2) (hx 3) (m (by decide)) (m (by decide))
  unfold g at l r
  split_ifs at l r with p q
  · exact (ia l.symm).elim
  · exact (ia l.symm).elim
  · exact (ia r.symm).elim
  · have z := ie (l.trans r.symm)
    simp only [d,Prod.mk.injEq] at z
    exact (hb _ _ p (by rw [z.2,← z.1])).elim

end
end Puente.Partition
