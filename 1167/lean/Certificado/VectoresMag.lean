import Certificado.DiagonalMag

/-! Regular names for the two successive arrays read along the marks. -/
namespace Puente.Mag.Sequence
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M S A : Type} [SetModel M] [Cod M S] [Small M S] [Cod M A]
  {k χ : Ic M} (c : Sequence k χ)

def vector (t : Lower k S) := arrayCode (I := χ.V) ⟨c.component t,by fun_prop⟩
def matrix (t u : Lower k S) := arrayCode (I := χ.V)
  ⟨fun i => pairCode (c.component t i) (c.component u i),by fun_prop⟩

@[fun_prop] theorem df_vector {t : A → Lower k S} (d : Df M t) :
    Df M (fun x => c.vector (t x)) := by unfold vector; fun_prop

@[fun_prop] theorem df_matrix {t u : A → Lower k S} (d : Df M t) (e : Df M u) :
    Df M (fun x => c.matrix (t x) (u x)) := by unfold matrix; fun_prop

variable {c} {t u : Lower k S}

theorem ValidLower.vector (h : c.ValidLower t) (s : Ic.mk M S ≤ χ.exp) :
    c.Name (cap k) (c.vector t) :=
  array_name _ h.name ((Ic.mk_V _).trans_le (Ic.lt_exp _).le) s

theorem ValidLower.matrix (h : c.ValidLower t) (g : c.ValidLower u) (s : Ic.mk M S ≤ χ.exp) :
    c.Name (cap k) (c.matrix t u) :=
  array_name _ (fun i => (h.name i).pair (g.name i)) ((Ic.mk_V _).trans_le (Ic.lt_exp _).le)
    (Ic.pair_le (c.high.le.trans (Ic.lt_exp _).le) s s)

variable {G : GenericFilter c.Forcing} {b : χ.V} {a : k.V}

theorem Has.vector {x : Fn M χ.V S} (h : c.ValidLower t)
    (v : Has G (c.vector t) x) (m : Here G b a) : AtLevel G a (t a) (x b) :=
  (Has.entry (u := ⟨c.component t,by fun_prop⟩) v b).at_mark h m

theorem Has.matrix {x : Fn M χ.V (S × S)} (h : c.ValidLower t) (g : c.ValidLower u)
    (v : Has G (c.matrix t u) x) (m : Here G b a) :
    AtLevel G a (t a) (x b).1 ∧ AtLevel G a (u a) (x b).2 := by
  have d : Has G (pairCode (c.component t b) (c.component u b)) (x b) :=
    Has.entry (u := ⟨fun i => pairCode (c.component t i) (c.component u i),by fun_prop⟩) v b
  exact ⟨d.fst.at_mark h m,d.snd.at_mark g m⟩

abbrev Row (χ : Ic M) := Fn M χ.V (Om M)
abbrev Matrix (χ : Ic M) := Fn M χ.V (Row χ × Row χ)

theorem om_le (h : Ic.omega M < χ) : Ic.mk M (Om M) ≤ χ.exp :=
  (Ic.mk_el _).trans_le (h.le.trans (Ic.lt_exp _).le)

theorem row_le (h : Ic.omega M < χ) : Ic.mk M (Row χ) ≤ χ.exp :=
  Ic.fn_le h.le (Ic.mk_V _).le (om_le h)

theorem matrix_le (h : Ic.omega M < χ) : Ic.mk M (Matrix χ) ≤ χ.exp :=
  Ic.fn_le h.le (Ic.mk_V _).le
    (Ic.pair_le (h.le.trans (Ic.lt_exp _).le) (row_le h) (row_le h))

end
end Puente.Mag.Sequence
