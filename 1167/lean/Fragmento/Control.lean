import Fragmento.Reunion
import Fragmento.Escalon
import Fragmento.Equivalencia

/-!
Independent consumers of the additional results. In the first reading
the degree is expanded to the cardinal power operation in the ambient
universe. The second reading is internal to arbitrary models. All
consistency statements below quantify over every finite context size.
-/
namespace Control1167
open OAI.PartitionConsistency Erdos1167.Certificate Puente Cardinal
universe u

theorem degreeReading (n : ℕ) :
    Formula.Realize ZFUniverse.E.{u} Fin.elim0 (Erdos1167.Certificate.Finite.Degree n) ↔
      ∃ κ : Cardinal.{u}, ℵ₀ < κ ∧
        Cardinal.IsLambdaSupercompact κ ((fun x : Cardinal.{u} => 2 ^ x)^[n] κ) :=
  Erdos1167.Certificate.Finite.faithful n

theorem degreeModel {M : Type} [SetModel M] (n : ℕ) :
    Formula.Realize (SetModel.E (M := M)) Fin.elim0 (Erdos1167.Certificate.Finite.Degree n) ↔
      ∃ k : Ic M, Ic.omega M < k ∧
        ∀ (X : Type) [Cod M X] [Small M X], Ic.mk M X ≤ k.tower n →
          ∃ D : Filter (Fn M X Prop), Normal k D (fun s x => s x) :=
  Erdos1167.Certificate.Finite.read n

theorem limitReading :
    Formula.Realize ZFUniverse.E.{u} Fin.elim0 Local.Hyp ↔
      ∃ κ δ : Cardinal.{u}, ℵ₀ < κ ∧ κ < δ ∧ δ.IsStrongLimit ∧
        Cardinal.IsLambdaSupercompact κ δ :=
  Local.faithful

theorem finiteNegative :
    (∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {Erdos1167.Certificate.Finite.Degree 18} :
      Theory).at n) Formula.bot) →
    ∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} ∪
      {Formula.imp Erdos1167.FO.Q Formula.bot} : Theory).at n) Formula.bot :=
  Erdos1167.Certificate.Finite.negative

theorem finiteJoint :
    (∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {Erdos1167.Certificate.Finite.Degree 18} :
      Theory).at n) Formula.bot) →
    (∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {Erdos1167.FO.Q} : Theory).at n)
      Formula.bot) ∧
    (∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} ∪
      {Formula.imp Erdos1167.FO.Q Formula.bot} : Theory).at n) Formula.bot) :=
  Erdos1167.Certificate.Finite.joint

theorem finiteIndependent :
    (∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {Erdos1167.Certificate.Finite.Degree 18} :
      Theory).at n) Formula.bot) →
    (¬ Derives (SetLanguage.ZF ∪ {SetLanguage.AC}) Erdos1167.FO.Q) ∧
    (¬ Derives (SetLanguage.ZF ∪ {SetLanguage.AC}) (Formula.imp Erdos1167.FO.Q Formula.bot)) :=
  Erdos1167.Certificate.Finite.independence

theorem finiteGap :
    (∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {Erdos1167.Certificate.Finite.Degree 18} :
      Theory).at n) Formula.bot) →
    ∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} ∪
      {Formula.imp Erdos1167.FO.Q Formula.bot} ∪
      {Formula.imp Enlace.CHall Formula.bot} : Theory).at n) Formula.bot :=
  Erdos1167.Certificate.Finite.no_gch

theorem keepSuper :
    (∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {SC} : Theory).at n) Formula.bot) →
    ∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {SC} ∪
      {Formula.imp Erdos1167.FO.Q Formula.bot} ∪
      {Formula.imp Enlace.CHall Formula.bot} : Theory).at n) Formula.bot :=
  Erdos1167.Certificate.Finite.retained

theorem finiteWeaker (d : ℕ) :
    (∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {Erdos1167.Certificate.Finite.Degree d} :
      Theory).at n) Formula.bot) →
    ∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {Erdos1167.Certificate.Finite.Degree d} ∪
      {Formula.imp Local.Hyp Formula.bot} ∪ {Formula.imp SC Formula.bot} :
        Theory).at n) Formula.bot :=
  Erdos1167.Certificate.Finite.separation d

theorem noHigher (d e : ℕ) (l : d+3 ≤ e) :
    (∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {Erdos1167.Certificate.Finite.Degree d} :
      Theory).at n) Formula.bot) →
    ¬ Derives (SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {Erdos1167.Certificate.Finite.Degree d}) (Erdos1167.Certificate.Finite.Degree e) :=
  Erdos1167.Certificate.Finite.not_higher d e l

end Control1167
