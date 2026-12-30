import QG.Approximation.Regulators.BandFamily
import QG.Approximation.Regulators.SolvedStages
import QG.Oscillator.CoreFloors

/-! Use the fitted sections with the permanent gap. The strict trial bound uses the actual
eigenvalue, independently of the fitted family's auxiliary gap constant. -/

noncomputable section
open Finset
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Spectral QG.Oscillator

variable {c : Constants} {A : Counts} {a b J h : ℕ} {L : Bands}
    {D : GraphConstants (L.input A).r} {α R δ : ℝ} {d : Occupation (A.g+A.s) → ℝ}
    {P M : AtCounts a b A} {F E : Box a b → Spectrum (oscillatorSpace (A.g+A.s))}

namespace Bands

def Fit (L : Bands) (c : Constants) (A : Counts) (J h : ℕ) (α R δ : ℝ)
    (D : GraphConstants (L.input A).r) (d : Occupation (A.g+A.s) → ℝ)
    (P M : AtCounts a b A) (F E : Box a b → Spectrum (oscillatorSpace (A.g+A.s))) :=
  ∀ θ, MatrixFit c.quantum (coordinates (A.g+A.s)) (scalarSigns A.g A.s)
    J (L.input A).r h α R δ D d (L.slope A) (L.κ A) (L.K A θ) (L.f A θ)
      (P θ) (M θ) (F θ) (E θ)

namespace Fit

variable (hM : L.Fit c A J h α R δ D d P M F E)
include hM

theorem ground (θ : Box a b) :
    TrueGround (E θ) (bandVector (occupationBasis c.quantum (coordinates (A.g+A.s)))
      (L.input A).r (L.f A θ)) (L.κ A) (L.Δ A) :=
  (hM θ).sections.trueGround (hM θ).law (hM θ).band ((L.family A a b).eigen θ)
    (L.family A a b).gap le_rfl (L.top A).le

theorem trial : (L.permanent c).Valid A M := by
  intro θ
  have hh := hM θ
  refine ⟨fun p => ?_,?_⟩
  · refine max_le ((le_max_left _ _).trans (hh.core_floors p)) ?_
    change L.κ A * _ + L.Δ A * (_ - ‖⟪core c.quantum (coordinates (A.g+A.s))
      (bandPoly c.quantum (coordinates (A.g+A.s)) (L.input A).r (L.f A θ)),_⟫_ℂ‖ ^ 2) ≤ _
    rw [core_bandPoly]
    exact (hM.ground θ).operator_gap _ _ (columns_coreEntry c.quantum (coordinates _)
      hh.law.form.columns p)
  exact hh.core_energy.trans_lt (lt_add_of_pos_right _ (div_pos (L.family A a b).gap (by norm_num)))

theorem ideal (θ : Box a b) : PairIdeal c.hbar J (M θ - P θ) := (hM θ).symbol.jet

end Fit

theorem refit (L : Bands) (c : Constants) : CanRefit (L.permanent c) := by
  intro A a b V hv J _
  obtain ⟨D,F,h⟩ := graph_fit c.quantum (coordinates (A.g+A.s)) A.both (scalarSigns_sq _ _)
    J (h := 1) le_rfl (L.family A a b) hv.family hv.parities
    (a := 1) (R := 0) zero_lt_one le_rfl
  obtain ⟨d,M,E,hm,hs⟩ := h 1 zero_lt_one
  have hf : L.Fit c A J 1 1 0 1 D d V M F E := hs
  exact ⟨M,hm,fun θ => (hs θ).symbol.even,hf.ideal,hf.trial⟩

end Bands
end QG.Approximation
