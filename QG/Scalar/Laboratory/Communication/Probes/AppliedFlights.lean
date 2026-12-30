import QG.Scalar.Laboratory.Communication.Probes.DoubleFlight
import QG.Scalar.Laboratory.Communication.Probes.PlaneProducts
import QG.Scalar.Laboratory.Communication.Probes.SingleSlots
import QG.Scalar.Fields.SplitStress.LabSplitWickRatio

/-! The degree-one contraction has its full energy and cutoff estimates.
The remaining price tests are on the signed physical momentum kernels,
with no Riesz vectors, frame calibration or Wick algebra left. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {H : Hilbert}

/-- Three signed products on the same deterministic time probe. -/
def FlightPrices (c : Constants) (S : Sectors H) (K : Shell 3 → Spins 3 → ℂ)
    (R : Smoothing) : Prop :=
  (∀ s t e d, SymbolPrice c S R (doubleFlight c K R s t e d)) ∧
  (∀ j a s e b, SymbolPrice c S R (linearFlight c R j a * pairFlight c K R s e b)) ∧
  (∀ s e b t d a, SymbolPrice c S R (pairFlight c K R s e b * pairFlight c K R t d a))

def SupportedPrices (A : Shear c) (S : Sectors H) : Prop :=
  ∀ {C : ℝ} {K : Shell 3 → Spins 3 → ℂ}, 0 < C →
    (∀ s, Measurable fun k => K k s) →
    (∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖)) →
    (∀ k s, A.cut.weight k = 0 → K k s = 0) →
    ∀ R, FlightPrices c S K R

theorem normalPrices_of_flights {A : Shear c} {S : Sectors H} (h : SupportedPrices A S) :
    ∀ R, NormalPrices A S R := by
  obtain ⟨C,K,hC,hK,_,hLog,hShell,hZero,hEval⟩ := labSplitWick_supportedShear A
  intro R
  have hPlane := represents_shearPlane A hK hShell hEval R
  have hL (n r s) := (hPlane n r).1 s
  obtain ⟨hTwo,hThree,hFour⟩ := h hC hK hLog hZero R
  refine PlanePrices.normal ?_ hPlane
  refine ⟨planeSingle_price S hC hK hLog hZero hL, ?_, plane_products hL hThree hFour⟩
  exact (double_expansion hL).price (fun q => hTwo q.1 q.2.1 q.2.2.1 q.2.2.2)

end QG.Scalar.Measurements.Laboratory
