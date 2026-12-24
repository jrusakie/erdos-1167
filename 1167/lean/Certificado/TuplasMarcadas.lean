import Certificado.UnirEjes

/-! Copies of finite tuples and the transport of the initial ordinal.
Strict increase is used for the moduli of continuity. -/
namespace Puente.Checked
open StdTypes Tuples Cohen OAI.PartitionConsistency.ForcingQuotient
noncomputable section

variable {M A P B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  [Cod M P] [Small M P] [Preorder P] [DfOrder M P] {G : GenericFilter P} [Fact (Gen M G)]
  {n : ℕ} {k : Ic M}

def ascend (t : Fin n → A) : Fin n → Ck M G A := up ∘ t
def descend (t : Fin n → Ck M G A) : Fin n → A := dn ∘ t

theorem df_ascend : Df (Ext M G) (fun x : Ck M G (Fin n → A) => ascend (M := M) (G := G) (dn x)) :=
  Df.tuple fun i => Df.lift (f := fun t => read t i) (by fun_prop)

theorem df_descend :
    Df (Ext M G) (fun x : Fin n → Ck M G A => (up (descend x) : Ck M G (Fin n → A))) :=
  Df.of_graph (Df.congrP (Df.eq Df.fst' (df_ascend.comp Df.snd')) (fun _ =>
    ⟨fun h => (congrArg (fun z => ascend (M := M) (G := G) (dn z)) h).symm,
     fun h => (congrArg (fun z => up (descend z)) h).symm⟩))

theorem df_pair_map {f : A × B → Prop} (d : Df M f) :
    Df (Ext M G) (fun z : Ck M G A × Ck M G B => f (dn z.1,dn z.2)) :=
  (Df.pred d).comp Df.pr₂

omit [Cod M A] [Small M A] in
theorem moved [LinearOrder A] (x y : Ck M G A) (t : Triple (Ck M G A)) :
    descend (move x y t) = move (dn x) (dn y) (descend t) := by
  funext i
  change dn (changeAt x y (t i)) = changeAt (dn x) (dn y) (dn (t i))
  by_cases e : t i = x
  · rw [e,here,here]
  simp only [changeAt,ite_eq_right e,ite_eq_right (show dn (t i) ≠ dn x from fun h => e (Ck.ext h))]

structure Indexing (G : GenericFilter P) [Fact (Gen M G)] (k : Ic M) where
  out : Fn (Ext M G) (Ck M G k.V) (target G k).V
  back : Fn (Ext M G) (target G k).V (Ck M G k.V)
  mono : StrictMono out
  left : ∀ i, back (out i) = i
  right : ∀ j, out (back j) = j

theorem indexing (h : NoFold G k) : Nonempty (Indexing G k) := by
  obtain ⟨f,d,m,s⟩ := ord_iso h
  obtain ⟨g,e,r⟩ := choice (M := Ext M G) (R := fun j i => f i = j) (by fun_prop) s
  exact ⟨⟨⟨f,d⟩,⟨g,e⟩,m,fun _ => m.injective (r _),r⟩⟩

theorem Indexing.lt (u : Indexing G k) {i j : (target G k).V} :
    dn (u.back i) < dn (u.back j) ↔ i < j := by
  change u.back i < u.back j ↔ _
  rw [← u.mono.lt_iff_lt,u.right,u.right]

end
end Puente.Checked
