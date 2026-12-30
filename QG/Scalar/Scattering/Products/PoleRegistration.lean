import QG.Scalar.Scattering.Products.PoleConstruction
import QG.Scalar.Scattering.Products.PoleStonePrice
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationRegistration
import QG.Scalar.Fields.Operators.Registered

/-! The registered field, three residues and calibrated waves on the
same final cut. Only the two initial single columns enter the estimate
for the inner part of the regular map. -/

noncomputable section
open Filter
namespace QG.Scalar.Scattering
open ScalarModel Boson Witness Canonical QG.Approximation

variable {c : Constants}

theorem SingleTransport.of_stone {x : Realized c} (p : Packets x)
    {G : Fin 2 → Spectrum x.H} {U : Fin 2 → ℝ → Unitary x.H x.H}
    (h : ∀ i, Stone (G i) (U i))
    (hs : ∀ g, Amplitude g → ∀ i, ∃ w, Graph (G i).operator (p.single g) w ∧
      ‖w‖ ≤ c.hbar / 8 * normAmp g)
    (hb : ∀ a b : ℝ, 0 < a → a < b → ∀ ε > (0 : ℝ), ∀ᶠ L in atTop,
      ∀ g, Amplitude g → inBand (a/L) (b/L) g →
        ∀ i, ∃ w, Graph (G i).operator (p.single g) w ∧ ‖w‖ ≤ L^(-1+ε) * normAmp g) :
    SingleTransport p ((U 0 (-1/c.hbar)).trans (U 1 (-1/c.hbar))) := by
  refine ⟨fun g hg => (poleStonePrice h _ _ (hs g hg)).trans_eq ?_,
    fun a b ha hab => poleStonePrice_annular h _ a b (hb a b ha hab)⟩
  have hh := c.quantum
  rw [abs_div, abs_neg, abs_one, abs_of_pos hh]
  field_simp
  ring

namespace RadialRegistration

variable {P : WeightedAxes} {m : ℕ → ℕ} {A : CollisionData} {W : RadialDelay.Windows} {start : ℝ}
    (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "X" => QG.Scalar.Integration.finalCut F plan o
local notation "f" => QG.Scalar.Integration.registeredFactors F plan o
local notation "w" => Fields.field F.finalLaws plan o

/-- Use the field at the actual registration. The same three low protections are used on
both signs of the clock rotation. -/
theorem Calibrated.residues {q : Packets X} (h : Calibrated q A f W start)
    (hLow : QG.Scalar.Integration.LowSectorIdentities F)
    (hpl : ∀ v, finiteCount X 2 v → F.placement.map v = v)
    {V Q : Unitary completedHilbert completedHilbert}
    (hV : F.regular.map = V.trans Q) (hQ : ∀ v, finiteCount X 1 v → Q v = v)
    (hZ : SingleTransport q V) :
    PoleCorrelation w ∧ ∃ r : Residues q f w, r.D = markOperator w ∧
      r.vacuum = fun j g => (X).J (cutMark (lateShear c) completedSectors whiteBasis j g) := by
  have ha : Assigned X f := (F.finalLaws.registeredAssignment plan o f rfl rfl).1.2.2
  exact physical_residues q completedSectors whiteBasis rfl ha w h.spectral
    (hZ.installed ha (QG.Scalar.Integration.registeredSupports F plan o hLow) hpl h.generator h.ends hV hQ)

end RadialRegistration

end QG.Scalar.Scattering
