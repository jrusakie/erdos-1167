import Certificado.BitsCohen

/-! Simultaneous generic realizations. A column can be constant, in
which case its prescribed bit is already the actual bit. Every other
column is injective on the candidates, so a condition can exclude
fewer than κ candidates. -/
namespace Puente.Cohen
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M X W J : Type} [SetModel M] [Cod M X] [Small M X] [Cod M W] [Small M W]
  [Cod M J] [Small M J] {k : Ic M} (G : GenericFilter (Cohen k X)) [g : Fact (Gen M G)]
  {R : J → Prop} {Y : W → Prop} {F : W → J → X}

theorem cylinder (a : k.Inacc) (dR : Df M R) (s : num M R < k)
    (dY : Df M Y) (l : k ≤ num M Y) (dF : Df M (fun t : W × J => F t.1 t.2))
    {b : J → Prop} (d : Df M b)
    (coh : ∀ w, Y w → ∀ i, R i → ∀ j, R j → F w i = F w j → b i = b j)
    (col : ∀ j, R j → ∀ w, Y w → ∀ v, Y v → F w j = F v j → w ≠ v → bit G (F w j) = b j) :
    ∃ w, Y w ∧ ∀ j, R j → bit G (F w j) = b j := by
  by_contra v
  let D (p : Cohen k X) := ∃ w, Y w ∧ ∀ j, R j → assigns p (F w j) (b j)
  obtain ⟨p,hp,n⟩ := g.out.avoid (D := D) (by unfold D; fun_prop)
    (fun p u ⟨w,h,r⟩ => v ⟨w,h,fun j l => value u (r j l)⟩)
  let Bad (j : J) (w : W) := Y w ∧ ∃ q, assigns p (F w j) q ∧ q ≠ b j
  have db : Df M (fun t : J × W => Bad t.1 t.2) := by unfold Bad; fun_prop
  have sm (j) (r : R j) : num M (Bad j) < k := by
    refine (num_inj (db.sec j) (by fun_prop : Df M (active p))
      (f := fun w => F w j) (by fun_prop) ?_ ?_).trans_lt (small p)
    · rintro w ⟨_,q,e,_⟩; exact ⟨q,e⟩
    rintro w ⟨y,q,e,h⟩ u m eq
    exact Classical.byContradiction fun z => h ((value hp e).symm.trans (col _ r _ y _ m.1 eq z))
  refine l.not_gt (num_cover_lt a.uncountable dR dY db (s.trans_eq a.eq.symm) sm ?_)
  intro w y
  by_contra q
  obtain ⟨u,h⟩ := fragment dR s (f := F w) (dF.sec w) d (coh w y)
  have f : Compatible p u := by
    intro x b t e m
    obtain ⟨j,r,rfl,rfl⟩ := (h _ _).mp m
    exact Classical.byContradiction fun v => q ⟨j,r,y,b,e,v⟩
  obtain ⟨r,z,t⟩ := f.extend a.uncountable
  exact n r z ⟨w,y,fun j e => le_iff.mp t _ _ ((h _ _).mpr ⟨j,e,rfl,rfl⟩)⟩

theorem copy_bits (a : k.Inacc) (dR : Df M R) (s : num M R < k)
    (dY : Df M Y) (l : k ≤ num M Y) (dF : Df M (fun t : W × J => F t.1 t.2))
    {A : J → X} (d : Df M A)
    (coh : ∀ w, Y w → ∀ i, R i → ∀ j, R j → F w i = F w j → bit G (A i) = bit G (A j))
    (col : ∀ j, R j → ∀ w, Y w → ∀ v, Y v → F w j = F v j → w ≠ v →
      bit G (F w j) = bit G (A j)) :
    ∃ w, Y w ∧ ∀ j, R j → bit G (F w j) = bit G (A j) := by
  obtain ⟨p,hp,z⟩ := all_bits (G := G) a dR s d
  let b j := assigns p (A j) True
  have e (j) (r : R j) : b j = bit G (A j) :=
    propext ⟨fun h => Eq.mpr (value hp h) trivial,fun h => show assigns p (A j) True by rw [← eq_true h]; exact z j r⟩
  obtain ⟨w,y,g⟩ := cylinder G a dR s dY l dF (b := b) (by unfold b; fun_prop)
    (fun w h i r j t m => (e i r).trans ((coh w h i r j t m).trans (e j t).symm))
    (fun j r w h v t g n => (col j r w h v t g n).trans (e j r).symm)
  exact ⟨w,y,fun j r => (g _ r).trans (e j r)⟩

end
end Puente.Cohen
