import Certificado.Escenas

/-! Initial and successor steps for all small parameter sets of the
Cohen extension, with no restriction on the parameters in their definitions. -/
namespace Puente.Cohen.Scene
open StdTypes Tuples Checked Points OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M X W : Type} [SetModel M] [Countable M] [Cod M X] [Small M X] [Cod M W] [Small M W]
  [LinearOrder W] [IWO M W] {k : Ic M} {G : GenericFilter (Cohen k X)} [Fact (Gen M G)]
  {p q : Scene k X W} (u : Indexing G k)

theorem starts (a : k.Inacc) (p : Scene k X W) : (p.view u).Starts := by
  intro y Z h b
  obtain ⟨d,l⟩ := pull a Z.df h.2.2.2
  obtain ⟨w,r,s⟩ := initial G a p.eqs p.R.df d l (fun x => h.2.1 (up x))
    (y := dn y) (p.sub _ h.1) h.2.2.1 (p.rich _ h.1) (dn (u.back b))
  exact ⟨up w,(p.gap_iff u).mpr r,(p.close_iff u).mpr s⟩

theorem After.next (a : k.Inacc) (e : p.After q) : (p.view u).Next (q.view u) := by
  refine ⟨fun _ h => e.sub _ h,?_⟩
  intro y Z h b
  obtain ⟨d,l⟩ := pull a Z.df h.2.2.2
  obtain ⟨z,hz,g,c,H⟩ := e.layer.transfer G a q.R.df d l
    (fun x => h.2.1 (up x)) (y := dn y) (q.sub _ h.1) h.2.2.1
    (q.rich _ h.1) (dn (u.back b))
  refine ⟨up z,hz,g,u.out (up c),?_⟩
  intro v m i
  have v1 := (p.gap_iff u).mp m.1
  have v2 := (p.close_iff u).mp m.2
  rw [pull_add] at v1
  rw [pull_add,u.left] at v2
  obtain ⟨w,hw,r,s⟩ := H (dn v) v1 v2 (dn (u.back i))
  refine ⟨up w,⟨(q.gap_iff u).mpr hw,(q.close_iff u).mpr r⟩,(p.close_iff u).mpr ?_⟩
  rw [pull_add]
  exact s

end
end Puente.Cohen.Scene
