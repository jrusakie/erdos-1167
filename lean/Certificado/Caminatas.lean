import Certificado.Alineacion

/-!
Contradiction for the distinguished colour. A final point is chosen
*after* the bound supplied by the hitting relation is known. Thus τ
preliminary choices, rather than a sequence of length cf κ, suffice.
-/
namespace Puente.Walk
open StdTypes Set Puente.Transversal Puente.Partition
noncomputable section
variable {M : Type} [SetModel M] [Founded M] {k t : Ic M}
  {q : Values k} {E : t.cf.V → k.cf.V → k.cf.V → Prop} {X : Set k.succ.V}

theorem no_quiet (sk : k.Singular) (ti : Ic.omega M ≤ t) (lt : t < k.cf)
    (g : Guide k q) (net : Net t k.cf E)
    (dx : Df M (fun x => x ∈ X)) (big : k ≤ countIn M X) (h : Quiet q E X) : False := by
  obtain ⟨e,de,me,mem⟩ := IWO.inside dx big
  obtain ⟨r,dr,bound⟩ := h.bounds net g sk.inf lt dx de mem
  obtain ⟨s,ds,ms,co⟩ := Ic.scale sk.inf
  let J (u : k.cf.V) := e (s u)
  have dJ : Df M J := by unfold J; fun_prop
  obtain ⟨f,df,mf,sep⟩ := g.separate sk.inf lt de me dJ dr
  let x (i : t.V) := e (f i)
  have dx' : Df M x := by unfold x; fun_prop
  have mx : StrictMono x := me.comp mf
  have inc (i j : t.V) (ij : i < j) (u : k.cf.V) (ju : x j < J u) :
      q (x i) (J u) < q (x j) (J u) :=
    (bound _ _ (mem (s u)) ((mx ij).trans ju)).trans (sep _ _ ij u ju)
  obtain ⟨d,a,p,below,least,pc,eq⟩ := align g sk.inf ti lt dx' mx dJ inc
  obtain ⟨b,hb⟩ := Ic.cf_bdd_map ((Ic.mk_V _).trans_lt lt) df
  have late (y : k.V) : ∃ u, p u ∧ e y < J u := by
    obtain ⟨w,yw⟩ := Ic.V_gt sk.inf y
    obtain ⟨v,wv⟩ := co w
    obtain ⟨u,pu,vu⟩ := pc v
    exact ⟨u,pu,me (yw.trans_le (wv.trans (ms.monotone vu)))⟩
  have db : d ≤ e b := least _ (fun i => me (hb i))
  have dq := g.df
  let A := {z | ∃ i, a < i ∧ q (x i) d = z}
  have dA : Df M (fun z => z ∈ A) := by unfold A; fun_prop
  have sz : t ≤ countIn M A := by
    obtain ⟨u,pu,bu⟩ := late b
    have du := db.trans_lt bu
    have mono (i j : t.V) (ai : a < i) (ij : i < j) : q (x i) d < q (x j) d := by
      rw [← eq u pu du i ai,← eq u pu du j (ai.trans ij)]
      exact inc i j ij u ((below j).trans du)
    refine (Ic.V_tail ti a).ge.trans (num_inj (by fun_prop) dA (f := fun i => q (x i) d)
      (by fun_prop) (fun i l => ⟨i,l,rfl⟩) ?_)
    intro i ai j aj e
    exact le_antisymm (le_of_not_gt (fun l => (mono _ _ aj l).ne e.symm))
      (le_of_not_gt (fun l => (mono _ _ ai l).ne e))
  obtain ⟨v,hv⟩ := net.hit A dA sz
  obtain ⟨y,by',high⟩ := g.high sk.inf de me dJ b v
  obtain ⟨u,pu,yu⟩ := late y
  obtain ⟨_,⟨i,ai,rfl⟩,_,j,edge⟩ := hv _ (high u yu)
  have du := (db.trans_lt (me by')).trans yu
  rw [← eq u pu du i ai] at edge
  exact (h _ (mem (f i)) _ (mem y) _ (mem (s u)) (me ((hb i).trans by')) yu j).2 edge

theorem exceptional (ch : CHolds M) (sq : ∀ k : Ic M, k.Singular → Square k) :
    Exceptional M := by
  intro k t sk st ct Γ _ _ big a u ha low
  obtain ⟨q,g⟩ := guide sk (sq _ sk)
  obtain ⟨E,net⟩ := net ch st ct
  obtain ⟨f,df,hf⟩ := tests sk.inf st.inf g net a big
  refine ⟨f,df,?_⟩
  intro i X dx size hom
  obtain ⟨rfl,h⟩ := hf i X dx ((low i).trans size) hom
  exact no_quiet sk st.inf (t.lt_succ.trans_eq ct.symm) g net dx (ha.trans size) h

theorem nsu (ch : CHolds M) (sq : ∀ k : Ic M, k.Singular → Square k) : Reading.NSU M :=
  from_exceptional ch (exceptional ch sq)

end
end Puente.Walk
