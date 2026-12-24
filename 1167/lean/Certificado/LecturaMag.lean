import Certificado.SistemasMag

/-! Evaluation in one fixed generic filter. Equalities are proved by
common refinements; no simultaneous genericity in another tower is used. -/
namespace Puente.Mag.Sequence
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M S I T : Type} [SetModel M] [Cod M S] [Cod M I] [Cod M T]
  {k χ : Ic M} {c : Sequence k χ} (G : GenericFilter c.Forcing)
  {a : k.V} {b : χ.V}

def Has (t : Code k S) (x : S) := ∃ p, Gm G p ∧ t (p.val,x)

def AtLevel (a : k.V) (t : Code k S) (x : S) :=
  ∃ p, Gm G p ∧ p.val.1 (inc a) ∧ t (cut (inc a) p.val,x)

def Protected (a : k.V) (B : Sub k) := ∃ p, Gm G p ∧ Safe p.val a B

variable {G} {t : Code k S} {x y : S}

theorem Has.unique (h : c.Name (cap k) t) (v : Has G t x) (w : Has G t y) : x = y := by
  obtain ⟨p,hp,e⟩ := v
  obtain ⟨q,hq,f⟩ := w
  obtain ⟨r,_,l,m⟩ := hp.dir hq
  exact h.unique _ r.property _ _ (h.mono _ p.property _ r.property l _ e)
    (h.mono _ q.property _ r.property m _ f)

theorem AtLevel.unique (h : c.Name (inc a) t) (v : AtLevel G a t x) (w : AtLevel G a t y) :
    x = y := by
  obtain ⟨p,hp,u,e⟩ := v
  obtain ⟨q,hq,z,f⟩ := w
  obtain ⟨r,_,l,m⟩ := hp.dir hq
  have g := r.property.cut (show r.val.1 (inc a) from (show r.val ≼ p.val from l).1 _ u)
  exact h.unique _ g _ _ (h.mono _ (p.property.cut u) _ g (cut_mono _ l) _ e)
    (h.mono _ (q.property.cut z) _ g (cut_mono _ m) _ f)

variable [Small M S]

theorem Has.at_mark {U : Lower k S} (h : c.ValidLower U)
    (v : Has G (c.component U b) x) (m : Here G b a) : AtLevel G a (U a) x := by
  obtain ⟨p,hp,r⟩ := v
  obtain ⟨q,hq,f⟩ := m
  obtain ⟨w,hw,l,j⟩ := hp.dir hq
  exact ⟨w,hw,(f.mono j).1,(h.at_mark w.property (f.mono j)).mp
    ((h.name b).mono _ p.property _ w.property l _ r)⟩

theorem Has.low {B : Sub k} (h : c.Name (cap k) t) (u : c.Pure (cap k) t B)
    (v : Has G t x) (m : Here G b a) (s : Protected G a B) :
    AtLevel G a (c.lowerCode t B a) x := by
  obtain ⟨p,hp,r⟩ := v
  obtain ⟨q,hq,f⟩ := m
  obtain ⟨w,hw,l,j⟩ := hp.dir hq
  obtain ⟨d,hd,z⟩ := s
  obtain ⟨e,he,g,i⟩ := hw.dir hd
  have m' := (f.mono j).mono g
  exact ⟨e,he,m'.1,(u.iff_lower h e.property m'.1 (z.mono i)).mp
    (h.mono _ p.property _ e.property (le_trans g l) _ r)⟩

theorem Has.fst [Small M T] {u : Code k T} {z : S × T} (h : Has G (pairCode t u) z) :
    Has G t z.1 := h.imp fun _ v => ⟨v.1,v.2.1⟩

theorem Has.snd [Small M T] {u : Code k T} {z : S × T} (h : Has G (pairCode t u) z) :
    Has G u z.2 := h.imp fun _ v => ⟨v.1,v.2.2⟩

theorem Has.entry [Small M I] {u : Fn M I (Code k S)} {z : Fn M I S} (h : Has G (arrayCode u) z)
    (i : I) : Has G (u i) (z i) := h.imp fun _ v => ⟨v.1,v.2 i⟩

variable (G) [g : Fact (Gen M G)]

theorem Name.total (h : c.Name (cap k) t) : ∃ x, Has G t x := by
  obtain ⟨p,hp,x,e⟩ := g.out.meet (fun p => ∃ x, t (p.val,x)) (by fun_prop) fun q => by
    obtain ⟨r,v,l,f⟩ := h.dense _ q.property
    exact ⟨⟨r,v⟩,l,f⟩
  exact ⟨x,p,hp,e⟩

namespace Names
variable (N : Names c I S)

def val (i : I) := ((N.name i).total G).choose
theorem has (i : I) : Has G (N.code i) (N.val G i) := ((N.name i).total G).choose_spec
theorem atLevel {i : I} (h : Here G b a) (s : Protected G a (N.guard i)) :
    AtLevel G a (N.low i a) (N.val G i) := (N.has G i).low (N.name i) (N.pure i) h s

theorem same {i j : I} (h : Here G b a) (s : Protected G a (N.guard i))
    (r : Protected G a (N.guard j)) (e : N.low i a = N.low j a) :
    N.val G i = N.val G j := by
  have v := N.atLevel G h s
  rw [e] at v
  exact v.unique (N.valid j a) (N.atLevel G h r)

end Names
end
end Puente.Mag.Sequence
