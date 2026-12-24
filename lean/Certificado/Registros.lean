import Certificado.Compilador

/-!
Ground parameter names for a uniform compilation. In particular a pair
of sorted codes need not be the code of the corresponding sorted pair.
Use a relation witnessing that change of representation.
-/
open OAI.PartitionConsistency.ForcingQuotient
namespace Puente.Fragment
noncomputable section

variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]
  {I J X Y : Type} [Cod M I] [Small M I] [Cod M J] [Small M J] [Cod M X] [Small M X]
  [Cod M Y] [Small M Y] {G : GenericFilter P} [hG : Fact (Gen M G)]

def roster (P : Type) [Cod M P] [Small M P] (f : I → M) : M := full P (img f)

theorem mem_roster {f : I → M} (df : Df M f) {z : Ext M G} :
    z ε vl G (roster P f) ↔ ∃ i, z = vl G (f i) := by
  rw [roster,mem_full']
  constructor
  · rintro ⟨_,h,rfl⟩
    obtain ⟨i,rfl⟩ := (mem_img df).mp h
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,(mem_img df).mpr ⟨i,rfl⟩,rfl⟩

def test (P : Type) [Cod M P] [Small M P] (t : I → Prop) (dt : Df M t) : M :=
  letI : Fact (Df M t) := ⟨dt⟩
  roster P (fun z : {i // t i} => ck M P z.val)

theorem test_iff (t : I → Prop) (dt : Df M t) (i : I) :
    vl G (ck M P i) ε vl G (test P t dt) ↔ t i := by
  have : Fact (Df M t) := ⟨dt⟩
  unfold test
  rw [mem_roster (by fun_prop)]
  exact ⟨fun ⟨j,h⟩ => (ck_inj h).symm ▸ j.property,fun h => ⟨⟨i,h⟩,rfl⟩⟩

def entries (P : Type) [Cod M P] [Small M P] (x : I → X) (s : I → Y) : M :=
  roster P (fun i : I => opN P (ck M P i) (opN P (ck M P (x i)) (ck M P (s i))))

theorem entries_iff {x : I → X} {s : I → Y} (dx : Df M x) (ds : Df M s) (i : I)
    (z : Ext M G) : pr (vl G (ck M P i)) z ε vl G (entries P x s) ↔
      z = pr (vl G (ck M P (x i))) (vl G (ck M P (s i))) := by
  unfold entries
  rw [mem_roster (by fun_prop)]
  simp only [← pr_vl,pr_inj]
  constructor
  · rintro ⟨j,h,e⟩
    rw [ck_inj h]
    exact e
  · exact fun h => ⟨i,rfl,h⟩

def slices (M P I J : Type) [SetModel M] [Cod M P] [Small M P] [Cod M I] [Small M I]
    [Cod M J] [Small M J] : M :=
  roster P (fun z : I × J => opN P (ck M P z.1) (ck M P z))

theorem slices_iff (J : Type) [Cod M J] [Small M J] (i : I) (z : Ext M G) :
    pr (vl G (ck M P i)) z ε vl G (slices M P I J) ↔ ∃ j : J, z = vl G (ck M P (i,j)) := by
  unfold slices
  rw [mem_roster (by fun_prop)]
  simp only [← pr_vl,pr_inj]
  constructor
  · rintro ⟨⟨a,j⟩,h,e⟩
    exact ⟨j,by rw [ck_inj h]; exact e⟩
  · exact fun ⟨j,h⟩ => ⟨(i,j),rfl,h⟩

namespace Code
variable {n : ℕ} {N : Type}

def dropOld : Fin (n+1) → Fin (n+2) := Fin.cons 0 (fun i => i.succ.succ)

def swap : Fin (n+2) → Fin (n+2) := Fin.cons 1 (Fin.cons 0 (fun i => i.succ.succ))

theorem dropOld_eq (a b : N) (v : Fin n → N) :
    (Fin.cons a (Fin.cons b v) : Fin (n+2) → N) ∘ dropOld = Fin.cons a v := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem swap_eq (a b : N) (v : Fin n → N) :
    (Fin.cons a (Fin.cons b v) : Fin (n+2) → N) ∘ swap = Fin.cons b (Fin.cons a v) := by
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
end Code
end
end Puente.Fragment
