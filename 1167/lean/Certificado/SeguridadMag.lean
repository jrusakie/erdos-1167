import Certificado.NivelesMag

/-! Any sequence of internally small vertex sets admits a common
threshold for all three kinds of lower names. -/
namespace Puente.Mag.Levels
open StdTypes Tuples Cohen Points Sequence OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M W : Type} [SetModel M] [Cod M W] [Small M W] [LinearOrder W]
  {k χ : Ic M} {c : Sequence k χ} (d : Data c W) (G : GenericFilter c.Forcing)
  [g : Fact (Gen M G)]

def Data.col (x y z : W) := d.H.val G ![x,y,z]
def Data.rowVal (y z : W) := d.E.val G (y,z)
def Data.mat (y : W) := d.A.val G y

structure Live (Q : W → Prop) (i : χ.V) (a : k.V) : Prop where
  mark : Here G i a
  triple : ∀ t, Within Q t → Protected G a (d.H.guard t)
  pair : ∀ y, Q y → ∀ z, Q z → Protected G a (d.E.guard (y,z))
  one : ∀ y, Q y → Protected G a (d.A.guard y)

theorem eventually_live {Q : k.V → W → Prop}
    (f : Df M (fun z : k.V × W => Q z.1 z.2)) (s : ∀ a, num M (Q a) < k) :
    ∃ b, ∀ i, b < i → ∀ a, Here G i a → Live d G (Q a) i a := by
  obtain ⟨b,t⟩ := d.H.protect G (R := fun a => Within (Q a))
    (by fun_prop) (fun a => num_within c.a (f.sec a) (s a))
  obtain ⟨e,z⟩ := d.E.protect G (R := fun a p => Q a p.1 ∧ Q a p.2)
    (by fun_prop) (fun a => num_prod c.a (f.sec a) (f.sec a) (s a) (s a))
  obtain ⟨l,u⟩ := d.A.protect G (R := Q) f s
  refine ⟨max b (max e l),?_⟩
  intro i h a m
  obtain ⟨x,h⟩ := max_lt_iff.mp h
  obtain ⟨y,w⟩ := max_lt_iff.mp h
  exact ⟨m,t i x a m,fun r h v g => z i y a m (r,v) ⟨h,g⟩,u i w a m⟩

variable {d G} {Q Z : W → Prop} {i : χ.V} {a : k.V} {x y w z : W}

theorem Data.row_at (d : Data c W) (G : GenericFilter c.Forcing) [Fact (Gen M G)]
    (m : Here G i a) (y z : W) :
    AtLevel G a (d.lo.L (y,z,a)) (d.rowVal G y z i) := by
  have n := d.E.has G (y,z)
  rw [d.row] at n
  exact n.vector (eps_valid d.lo y z) m

theorem Data.mat_at (d : Data c W) (G : GenericFilter c.Forcing) [Fact (Gen M G)]
    (m : Here G i a) (y : W) :
    AtLevel G a (d.mid.T (y,y,a)).1 (d.mat G y i).1 ∧
    AtLevel G a (d.mid.T (y,y,a)).2.1 (d.mat G y i).2 := by
  have n := d.A.has G y
  rw [d.array] at n
  exact n.matrix (left_valid d.mid y) (right_valid d.mid y) m

theorem Live.near (h : Live d G Q i a) (r : Basic d.lo Z y w a)
    (qy : Q y) (qw : Q w) (qz : Q z) (v : Z z) :
    d.col G z w y = d.rowVal G y z i := by
  have u := d.row_at G h.mark y z
  have e : d.H.low ![z,w,y] a = d.lo.L (y,z,a) := r.near z v
  rw [← e] at u
  exact (d.H.atLevel G h.mark (h.triple _ (triple_in qz qw qy))).unique
    (d.H.valid _ _) u

theorem Live.same (h : Live d G Q i a) (r : Basic d.lo Z y w a)
    (qy : Q y) (qw : Q w) (qx : Q x) (qz : Q z) (v : Z x) (t : Z z) :
    d.col G x z w = d.col G x z y :=
  d.H.same G h.mark (h.triple _ (triple_in qx qz qw)) (h.triple _ (triple_in qx qz qy))
    (r.same _ v _ t)

theorem Live.left (h : Live d G Q i a) (r : Middle d.mid Z y w a)
    (qy : Q y) (qw : Q w) (qz : Q z) (v : Z z) :
    d.rowVal G z w = d.rowVal G z y :=
  d.E.same G h.mark (h.pair _ qz _ qw) (h.pair _ qz _ qy) (r.left _ v)

theorem Live.right (h : Live d G Q i a) (r : Middle d.mid Z y w a)
    (qy : Q y) (qw : Q w) (qz : Q z) (v : Z z) :
    d.rowVal G w z = d.rowVal G y z :=
  d.E.same G h.mark (h.pair _ qw _ qz) (h.pair _ qy _ qz) (r.right _ v)

theorem Live.centre (h : Live d G Q i a) (r : Middle d.mid Z y w a)
    (qy : Q y) (qw : Q w) :
    d.rowVal G y w = (d.mat G y i).1 ∧ d.rowVal G w y = (d.mat G y i).2 := by
  obtain ⟨u,v⟩ := d.mat_at G h.mark y
  rw [← r.pair] at u v
  exact ⟨(d.E.atLevel G h.mark (h.pair _ qy _ qw)).unique (d.E.valid _ _) u,
    (d.E.atLevel G h.mark (h.pair _ qw _ qy)).unique (d.E.valid _ _) v⟩

theorem Live.last (h : Live d G Q i a) (qy : Q y) (qw : Q w)
    (e : singles d.A (w,a) = singles d.A (y,a)) :
    d.mat G w = d.mat G y := d.A.same G h.mark (h.one _ qw) (h.one _ qy) e

theorem Live.constant (h : Live d G Q i a) {V : W → Prop}
    (r : Middle d.mid Z y w a) (t : Middle d.mid V y z a) :
    d.rowVal G y w i = d.rowVal G y z i := by
  have v := d.row_at G h.mark y z
  have eq := congrArg (fun p => p.2.2) (t.pair.trans r.pair.symm)
  change d.lo.L (y,z,a) = d.lo.L (y,w,a) at eq
  rw [eq] at v
  exact (d.row_at G h.mark y w).unique (eps_valid d.lo y w a) v

end
end Puente.Mag.Levels
