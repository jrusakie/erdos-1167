import Certificado.TransferirCohen

/-! The exact interface used in the intermediate model. Every array,
set of parameters and colour fibre is coded in that model. -/
namespace Puente.Points
open StdTypes Tuples Cohen
noncomputable section
variable {M W B : Type} [SetModel M] [Cod M W] [Small M W] [Cod M B] [Small M B]
  {k : Ic M}

abbrev Family (k : Ic M) (W B : Type) [Cod M W] [Small M W] [Cod M B] :=
  Fn M (Task k W) B

def Narrow (F : Family k W B) := ∀ i : k.V, num M (fun b => ∃ t, F (t,i) = b) < k

structure Window (k : Ic M) (W : Type) [Cod M W] [Small M W] where
  R : Fn M W Prop
  Y : Fn M W Prop
  T : Family k W Prop
  sub : ∀ x, Y x → R x
  ne : ∃ x, Y x

variable [LinearOrder W]

namespace Window
variable {p q : Window k W}

def Close (p : Window k W) (y v : W) (Z : W → Prop) (b : k.V) :=
  ∀ t i, Within (add Z y) t → i < b → p.T (move y v t,i) = p.T (t,i)

def Request (p : Window k W) (y : W) (Z : W → Prop) :=
  p.Y y ∧ (∀ x, Z x → p.R x) ∧ ¬Z y ∧ num M Z < k

def Accepts (p : Window k W) (y : W) (Z : W → Prop) (b : k.V) (v : W) :=
  Gap p.R y Z v ∧ p.Close y v Z b

def Starts (p : Window k W) := ∀ y, ∀ Z : Fn M W Prop, p.Request y Z →
  ∀ b, ∃ v, p.Accepts y Z b v

structure Next (p q : Window k W) : Prop where
  sub : ∀ y, q.R y → p.Y y
  transfer : ∀ y, ∀ Z : Fn M W Prop, q.Request y Z → ∀ b,
    ∃ z, p.R z ∧ y < z ∧ ∃ c, ∀ v, p.Accepts y (add Z z) c v →
      ∀ u, ∃ w, q.Accepts y Z b w ∧ p.Close v w (add Z y) u

def Captures (p : Window k W) (F : Family k W B) :=
  ∀ y, p.R y → ∀ Z : Fn M W Prop, (∀ x, Z x → p.R x) → ∀ t, Within (add Z y) t →
    ∀ i, ∃ b, ∀ w, p.R w → Slot Z y w → p.Close y w Z b → F (move y w t,i) = F (t,i)

theorem Close.mono {y v : W} {Z U : W → Prop} {b c : k.V}
    (h : p.Close y v Z b) (s : ∀ x, U x → Z x) (l : c ≤ b) :
    p.Close y v U c := fun t i w e => h t i
      (w.mono (fun _ f => f.imp_right (s _))) (e.trans_le l)

omit [Small M B] in
theorem Captures.uniform [IWO M W] (a : k.Inacc) {F : Family k W B} (d : p.Captures F)
    {y : W} (m : p.R y) (Z : Fn M W Prop) (z : ∀ x, Z x → p.R x) (l : num M Z < k)
    (I : Fn M k.V Prop) (r : num M I < k) :
    ∃ b, ∀ w, p.R w → Slot Z y w → p.Close y w Z b →
      ∀ t i, Within (add Z y) t → I i → F (move y w t,i) = F (t,i) := by
  let Q (x : Task k W) := Within (add Z y) x.1 ∧ I x.2
  let V (x : Task k W) (b : k.V) := ∀ w, p.R w → Slot Z y w → p.Close y w Z b →
    F (move y w x.1,x.2) = F x
  have dq : Df M Q := by unfold Q; fun_prop
  have sm : num M Q < k := num_prod a (by fun_prop) I.df
    (num_within a (by fun_prop) (num_add a Z.df l y)) r
  have := k.V_pos a.inf
  obtain ⟨f,df,h⟩ := choose_part dq (R := V)
    (by unfold V Slot Close; fun_prop) (fun x u => d _ m Z z _ u.1 _)
  obtain ⟨b,v⟩ := Ic.cf_bdd_on dq (sm.trans_eq a.eq.symm) df
  exact ⟨b,fun w j e g t i u q => h (t,i) ⟨u,q⟩ _ j e
    (g.mono (fun _ h => h) (v _ ⟨u,q⟩).le)⟩
end Window

def Three (k : Ic M) (W : Type) [Cod M W] [Small M W] [LinearOrder W] :=
  ∃ P : ℕ → Window k W → Prop,
    (∀ (B : Type) [Cod M B] [Small M B], ∀ F : Family k W B, Narrow F →
      ∃ p, P 2 p ∧ p.Starts ∧ p.Captures F) ∧
    ∀ n p, P (n+1) p → ∀ (B : Type) [Cod M B] [Small M B], ∀ F : Family k W B, Narrow F →
      ∃ q, P n q ∧ p.Next q ∧ q.Captures F

end
end Puente.Points
