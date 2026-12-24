import Certificado.SinSucesiones
import Erdos1167.Names

/-! Interpretation of regular names on the actual Magidor preorder.
The tables may name newly added functions. -/
open OAI.PartitionConsistency.ForcingQuotient Erdos1167
namespace Puente.Mag.Sequence
open Tables
noncomputable section
variable {M S I : Type} [SetModel M] [Cod M S] [Small M S] [Cod M I] [Small M I]
  {k χ : Ic M} {c : Sequence k χ} {e : Point k}

instance (e : Point k) : DfOrder M (c.Cond e) where
  le' := by fun_prop

abbrev Forcing (c : Sequence k χ) := c.Cond (cap k)
instance : Nonempty c.Forcing :=
  ⟨⟨_,c.free⟩⟩

def regularCode (F : Fn M (I × S × c.Cond e) Prop) (i : I) : Code k S :=
  ⟨fun z => ∀ p : c.Cond e, p.val = z.1 → ∀ q, q ≤ p → ∀ s, F (i,s,q) → s = z.2,
    by fun_prop⟩

theorem df_regularCode (F : Fn M (I × S × c.Cond e) Prop) : Df M (regularCode F) := by
  unfold regularCode
  apply Df.lam; fun_prop

def tableCode (T : Table M (c.Cond e) I S) := regularCode T.data

theorem df_tableCode (T : Table M (c.Cond e) I S) : Df M (tableCode T) :=
  df_regularCode _

theorem read (T : Table M (c.Cond e) I S) (i : I) {p : Raw k} (h : c.Adm e p) (s : S) :
    tableCode T i (p,s) ↔ (T.row i).Val ⟨p,h⟩ s := by
  refine ⟨fun v => v ⟨p,h⟩ rfl,?_⟩
  rintro v ⟨q,g⟩ l
  change q = p at l
  subst q; exact v

theorem table_name (T : Table M (c.Cond e) I S) (i : I) : c.Name e (tableCode T i) := by
  constructor
  · intro p h
    obtain ⟨q,l,s,u⟩ := (T.row i).exists_val ⟨p,h⟩
    exact ⟨q.val,q.property,l,s,(read _ _ q.property _).mpr u⟩
  · intro p h q g r s v
    exact (read _ _ g _).mpr (((read _ _ h _).mp v).mono r)
  · intro p h s z u v
    exact ((read _ _ h _).mp u).unique ((read _ _ h _).mp v)
  intro p h s d
  apply (read _ _ h _).mpr
  intro q l z u
  obtain ⟨r,g,m,v⟩ := d _ q.property l
  exact ((read _ _ g _).mp v) _ le_rfl _ ((T.row i).mono m u)

variable {G : GenericFilter (c.Cond e)} [g : Fact (Gen M G)]

theorem joint_hit (T : Table M (c.Cond e) I S)
    (hi : Ic.mk M I ≤ χ.exp) (hs : Ic.mk M S ≤ χ.exp) :
    ∃ f : I → S, Df M f ∧ ∀ i, T.Hit G i (f i) := by
  let t : Fn M I (Code k S) := ⟨tableCode T,df_tableCode T⟩
  obtain ⟨p,hp,v⟩ := g.out.meet (fun p => ∀ i, ∃ s, t i (p.val,s)) (by fun_prop) (by
    intro q
    obtain ⟨r,h,l,f⟩ := c.no_sequences hi hs e t (table_name T) _ q.property
    exact ⟨⟨r,h⟩,l,f⟩)
  obtain ⟨f,df,w⟩ := choice (M := M) (R := fun i s => t i (p.val,s)) (by fun_prop) v
  refine ⟨f,df,?_⟩
  intro i
  obtain ⟨s,q,hq,u⟩ := T.hit_exists (G := G) i
  obtain ⟨r,hr,l,m⟩ := hp.dir hq
  have z := (T.row i).mono m u
  have eq := ((read T i p.property _).mp (w i)) r l s z
  exact eq ▸ (show T.Hit G i s from ⟨r,hr,z⟩)

theorem old [Countable M] (hi : Ic.mk M I ≤ χ.exp) (hs : Ic.mk M S ≤ χ.exp)
    (F : New M G I S) : Df M (fun i => dn (F (up i))) := by
  obtain ⟨_,_,T,_,_,_,h⟩ := onto F
  obtain ⟨f,df,g⟩ := joint_hit (G := G) T hi hs
  exact df.congr fun i => ((h _ _).mp (g i)).symm

end
end Puente.Mag.Sequence
