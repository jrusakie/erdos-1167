import Fragmento.Marco

/-!
Three further powers suffice for unbounded reflection of any fixed
finite degree. This argument also works at n = 0.
-/
namespace Puente.Bounded.Slice
open Erdos1167.Certificate OAI.PartitionConsistency Filter Trace
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k : Ic M} {n : ℕ}

theorem smaller (u : PartialSC k (k.tower (n+3))) (j : Ic M) (hj : j < k) :
    ∃ i : Ic M, j < i ∧ i < k ∧ PartialSC i (i.tower n) := by
  obtain ⟨t,g⟩ := Sky.Room.make u
  let X := Prepare.coords n k.set
  have x : X ε t.Y := g.coords n (by omega)
  have p : pow X ε t.Y := by
    have l := g.coords (n+1) (by omega)
    rw [Prepare.coords,Function.iterate_succ_apply'] at l
    exact l
  have q : pow (pow X) ε t.Y := by
    have l := g.coords (n+2) (by omega)
    simp only [Prepare.coords,Function.iterate_succ_apply'] at l
    exact l
  have r : PartialSC k (k.tower n) :=
    ⟨u.1,fun A _ _ h => u.2 A (h.trans (k.tower_mono (by omega)))⟩
  have v := (room_frame g).to_one g.top x p q ((degree_iff k u.1 n).mp r)
  have e := reflects t One ![k.set,X] (by
    intro i
    fin_cases i
    · exact g.top
    · exact x)
  have m : ∀ᶠ s in t.D, eval (fun a => a ε pi s.val t.Y)
      ![pi s.val k.set,pi s.val X] One := by
    refine e.mono fun s a => ?_
    have w : pi s.val ∘ (![k.set,X] : Fin 2 → M) =
        ![pi s.val k.set,pi s.val X] := by funext i; fin_cases i <;> rfl
    rw [← w]
    exact a.mpr v
  have := t.u.ne
  obtain ⟨s,a,b,c,h,f,z,y,d⟩ := (m.and ((frame_projected g).and
    ((g.coords_eq n (by omega)).and ((g.tail g.top hj).and ((g.segment g.top u.1.le).and
      ((t.fine g.top).and ((t.fine x).and (g.inacc g.top g.high)))))))).exists
  have w := b.from_one (into z g.top) (into y x) a
  change pi s.val X = _ at c
  rw [c,← f.2.1] at w
  exact ⟨_,h,f.1,(degree_iff _ d.uncountable n).mpr w⟩

end
end Puente.Bounded.Slice
