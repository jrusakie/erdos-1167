import Fragmento.Frentes
import Fragmento.Listas

/-!
Nice names. A list for each ground ordinal records a maximal antichain
*inside* the predicate that names membership. No global collection
of dense sets in the extension is needed.
-/
namespace Puente.Bounded.Chain
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M P : Type} [SetModel M] [Countable M]
  [Cod M P] [Small M P] [Preorder P] [DfOrder M P] [Nonempty P]
  {k r : Ic M} (G : GenericFilter P) [Fact (Gen M G)]

theorem nice (h : Chain k P) (f : Fn (Ext M G) (Ck M G k.V) Prop) :
    ∃ t : Fn M k.V (ListCode k P), ∀ i, f (up i) ↔ ∃ p, Gm G p ∧ Lists (t i) p := by
  obtain ⟨S,m,e⟩ := exists_name f.df
  let R (i : k.V) (t : ListCode k P) := ∃ s : Fn M P Prop,
    Front (fun p => S (i,p)) s ∧ ∀ p, Lists t p ↔ s p
  have d : Df M (fun z : k.V × ListCode k P => R z.1 z.2) := by
    unfold R Front Anti; fun_prop
  have w (i : k.V) : ∃ t, R i t := by
    obtain ⟨s,a⟩ := front (M := M) (D := fun p => S (i,p)) (by fun_prop)
    obtain ⟨t,l⟩ := list_exists s.df (h s s.df a.1)
    exact ⟨t,s,a,l⟩
  obtain ⟨t,b,u⟩ := choice d w
  refine ⟨⟨t,b⟩,fun i => ?_⟩
  obtain ⟨s,a,l⟩ := u i
  exact ((e i).trans (hit a (fun _ _ g v => m g v))).trans
    (exists_congr fun p => and_congr_right fun _ => (l p).symm)

theorem power_le (h : Chain k P) (i : Ic.omega M ≤ r) (l : k ≤ r)
    (u : Ic.mk M P ≤ r.exp) : (target G k).exp ≤ target G r.exp := by
  let Codes := Fn M k.V (ListCode k P)
  have size : Ic.mk M Codes ≤ r.exp :=
    Ic.fn_le i ((Ic.mk_V _).trans_le l) (list_size i l u)
  refine le_trans (b := Ic.mk (Ext M G) (Ck M G Codes)) ?_
    (lift_le G (size.trans_eq (Ic.mk_V _).symm))
  unfold target
  rw [Ic.exp_mk,Ic.mk_le]
  let rel (t : Ck M G Codes) (x : Ck M G k.V) := ∃ p, Gm G p ∧ Lists (dn t (dn x)) p
  have d : Df (Ext M G) (fun z : Ck M G Codes × Ck M G k.V => rel z.1 z.2) :=
    Df.gen₂ (S := fun (t : Fn M k.V (ListCode k P)) x p => Lists (t x) p) (by fun_prop)
  refine Emb.of_surj (g := fun t => ⟨rel t,d.sec t⟩) (Df.lam d _) fun f => ?_
  obtain ⟨t,e⟩ := nice G h f
  exact ⟨up t,Fn.ext' fun x => propext (e (dn x)).symm⟩

end
end Puente.Bounded.Chain

