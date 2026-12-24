import Certificado.Regulares

/-!
Cases a and b of EHMR 24.1, and the extra colour used for pairs.
The long pattern enforces monotonicity on a finite layer. The short
pattern either consumes a free colour or needs the second target infinite.
-/
namespace Puente.Partition
open StdTypes Dlt Set
noncomputable section
variable {M Γ : Type} [SetModel M] [Founded M] [Cod M Γ] {l : Ic M} {k : Γ → Ic M} {r : ℕ}

theorem pivot (hr : 2 ≤ r) (hi : Ic.omega M ≤ l)
    (low : ∀ i, Ic.nat M (r+1) ≤ k i) (a b : Γ) (hab : a ≠ b) (ha : (k a).Regular)
    {f : Finset l.V → Γ} (hf : Bad k r f) (p : List Bool)
    (hp : (p = [false,true] ∧ (Ic.omega M ≤ k b ∨ ∀ s, f s ≠ b)) ∨
      (p = [false,true,false] ∧ 3 ≤ r)) :
    Fails l.exp (r+1) (Next k) := by
  classical
  have := l.V_pos hi
  have hn : ¬ Dlt.Const p := by
    rcases hp with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact not_const_01
    · exact not_const (by simp) (by simp)
  have df := hf.1
  refine via_points (fun s => if K p s then b else
    if Mono (s : Set (Pt M l.V)) ∧ Up (s : Set (Pt M l.V)) then f (delta s) else a)
    (by fun_prop) fun c X dx hX h => ?_
  by_cases ca : c = a
  · subst c
    have no : Hom (r+1) X fun s => ¬ K p s := fun s hs hX hK => by
      exact hab (by simpa only [hK,ite_true] using (h s hs hX).symm)
    have sz := (Ic.le_plus _).trans hX
    obtain ⟨Z,hz,dz,ez,mz,uz⟩ := regular_up (r := r+1) dx ha sz (by
      rcases hp with ⟨rfl,_⟩|⟨rfl,g⟩
      · exact .inl ⟨by omega,no⟩
      · exact .inr ⟨by omega,no⟩)
    refine star_up hr hf (low a) dz ((Ic.plus_infinite ha.inf).trans ez.symm).le
      fun s hs hsZ => ⟨uz.subset hsZ,?_⟩
    have hm := mz.subset hsZ
    have hu := uz.subset hsZ
    have hK : ¬ K p s := fun e => hn (e.const hm)
    simpa only [hK,hm,hu,ite_false,and_self,ite_true] using h s hs (hsZ.trans hz)
  have spec : Hom (r+1) X (fun s => (K p s ∧ b = c) ∨
      (Mono (s : Set (Pt M l.V)) ∧ Up (s : Set (Pt M l.V))) ∧ f (delta s) = c) := by
    intro s hs hsX
    have e := h s hs hsX
    dsimp only at e
    split_ifs at e with hK g
    · exact .inl ⟨hK,e⟩
    · exact .inr ⟨g,e⟩
    · exact (ca e.symm).elim
  by_cases cb : c = b
  · subst c
    have mono : ∃ Y ⊆ X, Df M (fun x => x ∈ Y) ∧ countIn M Y = countIn M X ∧ Mono Y := by
      rcases hp with ⟨rfl,reg|miss⟩|⟨rfl,r3⟩
      · refine lemma_23_5 (r := r+1) dx (reg.trans ((Ic.le_plus _).trans hX))
          (.inr (.inl ⟨by omega,?_⟩))
        refine spec.imp fun s _ _ e g => ?_
        exact e.elim (fun a => absurd (a.1.eq g rfl) (by simp)) fun a => not_const_10 (g.const a.1.1)
      · exact (not_const_01 (lemma_23_2 (ext_size dx (low b) hX)
          (spec.imp fun _ _ _ e => e.elim And.left fun t => (miss _ t.2).elim))).elim
      · exact ⟨X,Subset.rfl,dx,rfl,lemma_23_3b (r := r+1) (by omega) (ext_size dx (low b) hX)
          (spec.imp fun _ _ _ e => e.elim (fun t => .inr t.1) fun t => .inl t.1.1)⟩
    obtain ⟨Y,hy,dy,ey,my⟩ := mono
    refine star_up hr hf (low b) dy (hX.trans_eq ey.symm) fun s hs hsY => ?_
    exact (spec s hs (hsY.trans hy)).elim
      (fun e => (hn (e.1.const (my.subset hsY))).elim) fun e => ⟨e.1.2,e.2⟩
  · exact star_up hr hf (low c) dx hX (spec.imp fun _ _ _ e =>
      e.elim (fun t => (cb t.2.symm).elim) fun t => ⟨t.1.2,t.2⟩)

theorem cond_b [Nontrivial Γ] (hr : 3 ≤ r) (hi : Ic.omega M ≤ l)
    (low : ∀ i, Ic.nat M (r+1) ≤ k i) (a : Γ) (ha : (k a).Regular) (h : Fails l r k) :
    Fails l.exp (r+1) (Next k) := by
  obtain ⟨b,hb⟩ := exists_ne a
  obtain ⟨_,hf⟩ := h
  exact pivot (by omega) hi low a b hb.symm ha hf _ (.inr ⟨rfl,hr⟩)

theorem cond_a (hi : Ic.omega M ≤ l) (low : ∀ i, Ic.nat M 3 ≤ k i)
    (a b : Γ) (hab : a ≠ b) (ha : (k a).Regular) (hb : Ic.omega M ≤ k b) (h : Fails l 2 k) :
    Fails l.exp 3 (Next k) := by
  obtain ⟨_,hf⟩ := h
  exact pivot le_rfl hi low a b hab ha hf _ (.inl ⟨rfl,.inl hb⟩)

theorem regular_many [Small M Γ] [Infinite Γ] (hi : Ic.omega M ≤ l) (low : ∀ i, Ic.nat M 3 ≤ k i)
    (dk : Df M k) (a : Γ) (ha : (k a).Regular) (h : Fails l 2 k) :
    Fails l.exp 3 (Next k) := by
  obtain ⟨j,b,dj,ij,hj,_,ib,_,dis,_⟩ := reserve k dk (fun _ => True) (by fun_prop) infinite_univ
  obtain ⟨f,hf⟩ := h
  obtain ⟨n,ne⟩ : ∃ n, a ≠ b n := by
    by_contra! h'
    exact Nat.zero_ne_one (ib ((h' 0).symm.trans (h' 1)))
  exact pivot le_rfl hi low a (b n) ne ha
    (hf.rename (t := k) dj ij hj fun c => (Ic.nat_mono.mpr (by decide : 2 ≤ 3)).trans (low c))
    _ (.inl ⟨rfl,.inr fun _ => (dis n _).symm⟩)

end
end Puente.Partition
