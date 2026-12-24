import Certificado.LimitesTipicos

/-! Small palettes at each fixed index. The union over all indices
is not required to have size less than the cardinal. -/
namespace Puente.Points
open StdTypes Tuples Cohen
noncomputable section
variable {M W B C D Z : Type} [SetModel M] [Cod M W] [Small M W] [Cod M Z]
  [Cod M B] [Small M B] [Cod M C] [Small M C] [Cod M D] [Small M D]
  {k : Ic M}

omit [Small M W] in
@[fun_prop] theorem df_triple {x y z : Z → W} (a : Df M x) (b : Df M y) (c : Df M z) :
    Df M (fun u => ![x u,y u,z u]) := by
  apply Df.tuple
  intro i
  fin_cases i
  · exact a
  · exact b
  exact c

def times (F : Family k W B) (H : Family k W C) : Family k W (B × C) :=
  ⟨fun z => (F z,H z),by fun_prop⟩

theorem Narrow.times {F : Family k W B} {H : Family k W C} (f : Narrow F) (a : k.Inacc)
    (h : Narrow H) : Narrow (times F H) := by
  intro i
  refine (num_mono (by fun_prop) (by fun_prop) ?_).trans_lt
    (num_prod a (by fun_prop) (by fun_prop) (f i) (h i))
  rintro _ ⟨t,rfl⟩
  exact ⟨⟨t,rfl⟩,⟨t,rfl⟩⟩

def take3 (F : Family k W B) : Values k W B :=
  ⟨fun z => F (![z.2.1,z.2.2.1,z.1],z.2.2.2),by fun_prop⟩

theorem Narrow.take3 {F : Family k W B} (f : Narrow F) : Few (take3 F) := by
  intro y z i
  exact (num_mono (by fun_prop) (by fun_prop)
    (fun _ ⟨w,e⟩ => ⟨![z,w,y],e⟩)).trans_lt (f i)

def based (L : Limits k W B) : Family k W B :=
  ⟨fun z => L (read z.1 0,read z.1 1,z.2),by fun_prop⟩

def opposite (L : Limits k W B) : Family k W B :=
  ⟨fun z => L (read z.1 1,read z.1 0,z.2),by fun_prop⟩

def SmallRows (L : Limits k W B) :=
  ∀ i, num M (fun b => ∃ x y, L (x,y,i) = b) < k

theorem SmallRows.based {L : Limits k W B} (l : SmallRows L) : Narrow (based L) := by
  intro i
  refine (num_mono (by fun_prop) (by fun_prop) ?_).trans_lt (l i)
  rintro _ ⟨t,rfl⟩
  exact ⟨t 0,t 1,rfl⟩

theorem SmallRows.opposite {L : Limits k W B} (l : SmallRows L) : Narrow (opposite L) := by
  intro i
  refine (num_mono (by fun_prop) (by fun_prop) ?_).trans_lt (l i)
  rintro _ ⟨t,rfl⟩
  exact ⟨t 1,t 0,rfl⟩

def pairData (L : Limits k W B) (K : Limits k W C) :=
  times (based K) (times (opposite K) (based L))

def take2 (L : Limits k W B) (K : Limits k W C) : Values k W (C × C × B) :=
  ⟨fun z => (K (z.1,z.2.2.1,z.2.2.2),K (z.2.2.1,z.1,z.2.2.2),L (z.1,z.2.2.1,z.2.2.2)),
    by fun_prop⟩

theorem narrow_pair {L : Limits k W B} {K : Limits k W C} (a : k.Inacc)
    (l : SmallRows L) (m : SmallRows K) : Narrow (pairData L K) :=
  m.based.times a (m.opposite.times a l.based)

theorem few_pair {L : Limits k W B} {K : Limits k W C} (a : k.Inacc)
    (l : SmallRows L) (m : SmallRows K) : Few (take2 L K) := by
  intro y z i
  refine (num_mono (by fun_prop) (by fun_prop) ?_).trans_lt (narrow_pair a l m i)
  rintro _ ⟨w,rfl⟩
  exact ⟨![y,w,w],rfl⟩

abbrev Unary (k : Ic M) (W D : Type) [Cod M W] [Cod M D] := Fn M (W × k.V) D

def alone (U : Unary k W D) : Family k W D :=
  ⟨fun z => U (read z.1 0,z.2),by fun_prop⟩

def SmallColumns (U : Unary k W D) := ∀ i, num M (fun d => ∃ x, U (x,i) = d) < k

theorem SmallColumns.alone {U : Unary k W D} (h : SmallColumns U) : Narrow (alone U) := by
  intro i
  refine (num_mono (by fun_prop) (by fun_prop) ?_).trans_lt (h i)
  rintro _ ⟨t,rfl⟩
  exact ⟨t 0,rfl⟩

end
end Puente.Points
