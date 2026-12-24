import Certificado.Indices
import Certificado.Subconjuntos
import Erdos1167.StepSimple

/-! Internal colours on ordered tuples and on unordered finite sets. -/
namespace Puente.Partition
open StdTypes Dlt Set Erdos1167.SS
noncomputable section
variable {M W Γ : Type} [SetModel M] [StableOmega M] [Cod M W] [Small M W]
   [LinearOrder W] [IWO M W] [Cod M Γ]

theorem column [nw : Nonempty W] (n : ℕ) :
    ∃ a : Finset W → W, Df M a ∧ ∀ s w, s.sort[n]? = some w → a s = w := by
  have ds := Indexed.sorted (M := M) (s := fun s : Finset W => s) (by fun_prop)
  refine choice (M := M) (R := fun (s : Finset W) (w : W) => ∀ y, s.sort[n]? = some y → w = y) ?_ ?_
  · apply Df.all
    apply Df.imp
    · exact ds.get (by fun_prop) (by fun_prop) (by fun_prop)
    · fun_prop
  · intro s
    cases h : s.sort[n]? with
    | none => exact ⟨nw.some,by simp⟩
    | some w => exact ⟨w,by simp⟩

theorem col2 [Nonempty W] {g : W → W → Γ} (dg : Df M (fun z : W × W => g z.1 z.2)) :
    ∃ f : Finset W → Γ, Df M f ∧ ∀ x y, x < y → f {x,y} = g x y := by
  obtain ⟨a,da,ha⟩ := column (W := W) (M := M) 0
  obtain ⟨b,db,hb⟩ := column (W := W) (M := M) 1
  refine ⟨fun s => g (a s) (b s),by fun_prop,fun x y l => ?_⟩
  have e : ({x,y} : Finset W).sort = [x,y] := by
    simpa using Dlt.sort_toFinset (l := [x,y]) (by simp [l])
  exact congrArg₂ g (ha _ _ (by simp [e])) (hb _ _ (by simp [e]))

theorem col3 [Nonempty W] {g : W → W → W → Γ}
    (dg : Df M (fun z : W × W × W => g z.1 z.2.1 z.2.2)) :
    ∃ f : Finset W → Γ, Df M f ∧ ∀ x y z, x < y → y < z → f {x,y,z} = g x y z := by
  obtain ⟨a,da,ha⟩ := column (W := W) (M := M) 0
  obtain ⟨b,db,hb⟩ := column (W := W) (M := M) 1
  obtain ⟨c,dc,hc⟩ := column (W := W) (M := M) 2
  refine ⟨fun s => g (a s) (b s) (c s),by fun_prop,fun x y z l m => ?_⟩
  have e : ({x,y,z} : Finset W).sort = [x,y,z] := by
    simpa using Dlt.sort_toFinset (l := [x,y,z]) (by simp [l,m,l.trans m])
  dsimp only
  rw [ha _ x (by simp [e]),hb _ y (by simp [e]),hc _ z (by simp [e])]

theorem col4 [Nonempty W] {g : W → W → W → W → Γ}
    (dg : Df M (fun z : W × W × W × W => g z.1 z.2.1 z.2.2.1 z.2.2.2)) :
    ∃ f : Finset W → Γ, Df M f ∧
      ∀ x y z w, x < y → y < z → z < w → f {x,y,z,w} = g x y z w := by
  obtain ⟨a,da,ha⟩ := column (W := W) (M := M) 0
  obtain ⟨b,db,hb⟩ := column (W := W) (M := M) 1
  obtain ⟨c,dc,hc⟩ := column (W := W) (M := M) 2
  obtain ⟨d,dd,hd⟩ := column (W := W) (M := M) 3
  refine ⟨fun s => g (a s) (b s) (c s) (d s),by fun_prop,fun x y z w l m n => ?_⟩
  have e : ({x,y,z,w} : Finset W).sort = [x,y,z,w] := by
    simpa using Dlt.sort_toFinset (l := [x,y,z,w]) (by simp [l,m,n,l.trans m,m.trans n,l.trans (m.trans n)])
  dsimp only
  rw [ha _ x (by simp [e]),hb _ y (by simp [e]),hc _ z (by simp [e]),hd _ w (by simp [e])]

section
omit [Cod M Γ] [IWO M W] [Small M W] [Cod M W] [SetModel M] [StableOmega M]
variable {X : Set W} {f : Finset W → Γ} {i : Γ}

theorem hom2_iff : Hom 2 X (fun s => f s = i) ↔ ∀ x ∈ X, ∀ y ∈ X, x < y → f {x,y} = i := by
  refine ⟨fun h x hx y hy l => h _ (Finset.card_eq_two.mpr ⟨x,y,l.ne,rfl⟩) ?_,hom_of_lt⟩
  simp [insert_subset_iff,hx,hy]

theorem hom3_iff : Hom 3 X (fun s => f s = i) ↔
    ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x < y → y < z → f {x,y,z} = i := by
  refine ⟨fun h _ hx _ hy _ hz l m => hom3 h hx hy hz l m,?_⟩
  intro h s hs hsX
  obtain ⟨x,y,z,e⟩ := List.length_eq_three.mp (show s.sort.length = 3 by simp [hs])
  have pair := Dlt.pairwise_sort_lt s
  rw [e] at pair
  simp at pair
  have eq : s = {x,y,z} := by simpa using congrArg List.toFinset e
  rw [eq] at hsX ⊢
  simp only [Finset.coe_insert,Finset.coe_singleton,insert_subset_iff,singleton_subset_iff] at hsX
  exact h _ hsX.1 _ hsX.2.1 _ hsX.2.2 pair.1.1 pair.2
end

omit [StableOmega M] [IWO M W] in
theorem few {X : Set W} (dx : Df M (fun x => x ∈ X)) {n : ℕ} (h : Ic.nat M n ≤ countIn M X) :
    ∃ a : Fin n → W, StrictMono a ∧ ∀ i, a i ∈ X := by
  obtain ⟨s,e,sub⟩ := sublayer dx h
  obtain ⟨a,m,ha⟩ := exists_enum (H := (s : Set W)) (n := n) (by simp [e])
  exact ⟨a,m,fun i => sub (ha i)⟩

end
end Puente.Partition
