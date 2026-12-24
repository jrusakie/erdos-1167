import Certificado.Componente

/-! Regular names for pairs and entire small arrays. -/
namespace Puente.Mag.Sequence
noncomputable section
variable {M S T I A : Type} [SetModel M] [Cod M S] [Small M S] [Cod M T] [Small M T]
  [Cod M I] [Small M I] [Cod M A]
  {k χ : Ic M} {c : Sequence k χ} {e : Point k}

def pairCode (t : Code k S) (u : Code k T) : Code k (S × T) :=
  ⟨fun z => t (z.1,z.2.1) ∧ u (z.1,z.2.2),by fun_prop⟩

@[fun_prop] theorem df_pairCode {t : A → Code k S} {u : A → Code k T}
    (d : Df M t) (f : Df M u) : Df M (fun x => pairCode (t x) (u x)) := by
  unfold pairCode; apply Df.lam; fun_prop

theorem Name.pair {t : Code k S} {u : Code k T} (h : c.Name e t) (g : c.Name e u) :
    c.Name e (pairCode t u) := by
  constructor
  · intro p a
    obtain ⟨q,b,l,x,r⟩ := h.dense p a
    obtain ⟨v,f,m,y,s⟩ := g.dense q b
    exact ⟨v,f,m.trans l,(x,y),h.mono _ b _ f m _ r,s⟩
  · exact fun p a q b l x w => ⟨h.mono _ a _ b l _ w.1,g.mono _ a _ b l _ w.2⟩
  · exact fun p a x y w z => Prod.ext (h.unique _ a _ _ w.1 z.1) (g.unique _ a _ _ w.2 z.2)
  intro p a x w
  constructor
  · exact h.close _ a _ (fun q b l => (w _ b l).imp fun _ f => ⟨f.1,f.2.1,f.2.2.1⟩)
  exact g.close _ a _ (fun q b l => (w _ b l).imp fun _ f => ⟨f.1,f.2.1,f.2.2.2⟩)

def arrayCode (t : Fn M I (Code k S)) : Code k (Fn M I S) :=
  ⟨fun z => ∀ i, t i (z.1,z.2 i),by fun_prop⟩

@[fun_prop] theorem df_arrayCode {t : A → Fn M I (Code k S)} (d : Df M t) :
    Df M (fun x => arrayCode (t x)) := by unfold arrayCode; apply Df.lam; fun_prop

theorem array_name (t : Fn M I (Code k S)) (h : ∀ i, c.Name e (t i))
    (l : Ic.mk M I ≤ χ.exp) (m : Ic.mk M S ≤ χ.exp) :
    c.Name e (arrayCode t) := by
  constructor
  · intro p a
    obtain ⟨q,b,f,u⟩ := c.no_sequences l m e t h p a
    obtain ⟨g,d,w⟩ := choice (M := M) (R := fun i x => t i (q,x)) (by fun_prop) u
    exact ⟨q,b,f,⟨g,d⟩,w⟩
  · exact fun p a q b f x w i => (h i).mono _ a _ b f _ (w i)
  · exact fun p a x y w z => Fn.ext' fun i => (h i).unique _ a _ _ (w i) (z i)
  intro p a x w i
  exact (h i).close _ a _ fun q b f => (w q b f).imp fun _ v => ⟨v.1,v.2.1,v.2.2 i⟩

end
end Puente.Mag.Sequence
