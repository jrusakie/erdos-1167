import Certificado.VectoresMag
import Certificado.RealizarPuntos

/-! The lower-name palettes attached to triples, pairs, and vertices. -/
namespace Puente.Mag.Levels
open StdTypes Tuples Cohen Points Sequence
noncomputable section
variable {M W A : Type} [SetModel M] [Cod M W] [Small M W] [Cod M A]
  {k χ : Ic M} {c : Sequence k χ}

abbrev Colouring (c : Sequence k χ) (W : Type) [Cod M W] [Small M W] :=
  Names c (Triple W) (Om M)

def triples (N : Colouring c W) : Points.Family k W (Code k (Om M)) :=
  ⟨fun z => N.low z.1 z.2,by fun_prop⟩

def pairs (E : Names c (W × W) (Row χ)) : Limits k W (Code k (Row χ)) :=
  ⟨fun z => E.low (z.1,z.2.1) z.2.2,by fun_prop⟩

def singles (A : Names c W (Matrix χ)) : Unary k W (Code k (Matrix χ)) :=
  ⟨fun z => A.low z.1 z.2,by fun_prop⟩

theorem triple_size (N : Colouring c W) : Narrow (triples N) := N.small

theorem pair_size (E : Names c (W × W) (Row χ)) : SmallRows (pairs E) := by
  intro i
  exact (num_mono (by fun_prop) (by fun_prop) fun _ ⟨x,y,h⟩ => ⟨(x,y),h⟩).trans_lt (E.small i)

theorem single_size (A : Names c W (Matrix χ)) : SmallColumns (singles A) := A.small

variable [LinearOrder W] {m : Scheme k W} {N : Colouring c W}
  {E : Names c (W × W) (Row χ)}
  {b : First m (triples N)}

def epsilon (b : First m (triples N)) (y z : W) : Lower k (Om M) :=
  ⟨fun a => b.L (y,z,a),by fun_prop⟩

theorem eps_valid (b : First m (triples N)) (y z : W) :
    c.ValidLower (epsilon b y z) := by
  intro i
  obtain ⟨w,h⟩ := b.rep y z i
  change c.Name (inc i) (b.L (y,z,i))
  rw [← h]
  exact N.valid _ _

def left (s : Second b (pairs E)) (y : W) : Lower k (Row χ) :=
  ⟨fun i => (s.T (y,y,i)).1,by fun_prop⟩
def right (s : Second b (pairs E)) (y : W) : Lower k (Row χ) :=
  ⟨fun i => (s.T (y,y,i)).2.1,by fun_prop⟩

theorem left_valid (s : Second b (pairs E)) (y : W) : c.ValidLower (left s y) := by
  intro i
  obtain ⟨w,h⟩ := s.rep y y i
  change c.Name (inc i) (s.T (y,y,i)).1
  rw [← h]
  exact E.valid _ _

theorem right_valid (s : Second b (pairs E)) (y : W) : c.ValidLower (right s y) := by
  intro i
  obtain ⟨w,h⟩ := s.rep y y i
  change c.Name (inc i) (s.T (y,y,i)).2.1
  rw [← h]
  exact E.valid _ _

structure Data (c : Sequence k χ) (W : Type) [Cod M W] [Small M W] [LinearOrder W] where
  plan : Scheme k W
  H : Colouring c W
  lo : First plan (triples H)
  E : Names c (W × W) (Row χ)
  row : ∀ y z, E.code (y,z) = c.vector (epsilon lo y z)
  mid : Second lo (pairs E)
  A : Names c W (Matrix χ)
  array : ∀ y, A.code y = c.matrix (left mid y) (right mid y)
  hi : Third mid (singles A)

theorem build [IWO M W] (plan : Scheme k W) (H : Colouring c W) :
    ∃ d : Data c W, d.H = H := by
  obtain ⟨lo⟩ := start plan (triple_size H)
  obtain ⟨E,e⟩ := collect ((row_le c.high).trans_lt c.small)
    (f := fun z : W × W => c.vector (epsilon lo z.1 z.2)) (by unfold epsilon; fun_prop)
    (fun z => (eps_valid lo z.1 z.2).vector (om_le c.high))
  obtain ⟨mid⟩ := advance lo (pair_size E)
  obtain ⟨A,a⟩ := collect ((matrix_le c.high).trans_lt c.small)
    (f := fun y => c.matrix (left mid y) (right mid y)) (by unfold left right; fun_prop)
    (fun y => (left_valid mid y).matrix (right_valid mid y) (row_le c.high))
  obtain ⟨hi⟩ := finish mid (single_size A)
  exact ⟨⟨plan,H,lo,E,fun y z => e (y,z),mid,A,a,hi⟩,rfl⟩

end
end Puente.Mag.Levels
