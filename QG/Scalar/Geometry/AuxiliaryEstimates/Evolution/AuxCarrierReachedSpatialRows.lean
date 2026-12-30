import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialCharacteristicRows

/-! Exact longitudinal row readouts on the real reached cylinder. -/

noncomputable section
open QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private modeConjugateSymmetric_rate from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace

set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

/-- The actual lifted source rows have these exact real readouts. The
longitudinal and transverse gradient rows commute because they come
from the same projected configuration column. -/
theorem carrierReached_spatialLongitudinalRows (s n : ℕ) (hs : 0 < s) (Q : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
    (z₀ : CylinderL2) (ha : ∀ k, ModeConjugateSymmetric (sourceDensity s (a k)))
    (hu : u.FourierReal) (hFlow : ∀ b : Axis, u (.inr (b.succ,j)) =
      cylinderCutDerivative Q n b (cylinderCut n z₀ + u (.inl j))) :
    let Z := configurationSources s n a u
    let z (p : Space3 × ℝ) k := realEnvelopeMode (sourceDensity s (Z k)) p
    let w (p : Space3 × ℝ) k := realEnvelopeMode (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) p
    let m (p : Space3 × ℝ) b k :=
      (cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative Q n b (u (.inr (k,j))))).re
    (∀ p k, evalMode 0 (sourceDensity s (Z k)) p.2 p.1 = (z p k : ℂ)) ∧
    (∀ p k, evalMode 0 (intersectionDensity s (sourceRate s n u k)) p.2 p.1 = (w p k : ℂ)) ∧
    (∀ p b k, evalMode 0 (intersectionDensity s (sourceRateDerivative s n Q u b (k,j))) p.2 p.1 =
      (m p b k : ℂ)) ∧
    (∀ p b, m p 2 b.succ = m p b ((2 : Axis).succ)) := by
  intro Z z w m
  obtain ⟨hZ,hW,_,_,_⟩ := carrierReachedMean_envelopeRows s n hs Q a u j ha hu
  refine ⟨fun p k => hZ p.1 p.2 k, fun p k => hW p.1 p.2 k, ?_, ?_⟩
  · intro p b k
    let D := cylinderCutDerivative Q n b
    let v := u (.inr (k,j))
    have hReal : cylinderRealityReflection (D v) = D v :=
      (cylinderRealityReflection_cutDerivative Q n b v).trans (congrArg D (hu _))
    change evalMode 0 (intersectionDensity s (cylinderCutToRate s n (D v))) p.2 p.1 =
      ((cylinderCutReadout n 0 p.2 p.1 (D v)).re : ℂ)
    rw [cylinderCutReadout_apply]
    rw [← evalMode_congr_ae 0 p.2 p.1 (cylinderCutToRate_density s n (D v))]
    exact evalMode_eq_ofReal_re (modeConjugateSymmetric_rate s n (D v) hReal) p.2 p.1
  · intro p b
    simp only [m,hFlow]
    rw [cylinderCutDerivative_commute Q n 2 b]

end QG.Scalar.Geometry.AuxiliaryPrice
