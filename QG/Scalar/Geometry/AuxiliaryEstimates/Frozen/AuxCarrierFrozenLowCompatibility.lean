import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierNormalizedCharacteristicRows

/-! Exact longitudinal row readouts on the real reached cylinder. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private modeConjugateSymmetric_rate from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace

set_option maxRecDepth 3500
set_option maxHeartbeats 4000000

open private cylinderCutDerivative_cut_input from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix
open private cylinder_ae_of_sections from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource

theorem cylinderCutDerivative_commute_at_frozen_gradient (Q : ℝ) (n : ℕ)
    (g : Axis → CylinderL2) (f : ModeDensity) (hf : ∀ l, Measurable (f l))
    (hg : ∀ i l, (fun ξ => g i (l,ξ)) =ᵐ[volume] phaseModeDerivative Q i f l)
    (i j : Axis) :
    cylinderCutDerivative Q n i (g j) = cylinderCutDerivative Q n j (g i) := by
  have hG (b : Axis) : ⇑(g b) =ᵐ[phaseFrequencyMeasure] fun p => phaseModeDerivative Q b f p.1 p.2 :=
    cylinder_ae_of_sections (Lp.stronglyMeasurable (g b)).measurable
      (measurable_from_prod_countable_right (phaseModeDerivative_measurable Q b hf)) (hg b)
  apply Lp.ext
  filter_upwards [hG i,hG j,cylinderCutDerivative_ae Q n i (g j),
    cylinderCutDerivative_ae Q n j (g i)] with p hi hj hD₁ hD₂
  by_cases hp : p ∈ cylinderCutSet n
  · rw [indicator_of_mem hp] at hD₁ hD₂
    rw [hD₁,hD₂,hi,hj]
    simp only [phaseModeDerivative]
    rw [mul_left_comm]
  · rw [indicator_of_notMem hp] at hD₁ hD₂
    exact hD₁.trans hD₂.symm

/-- The actual lifted source rows have these exact real readouts. The
longitudinal and transverse gradient rows commute because they come
from the same projected configuration column. -/
theorem carrierReached_spatialLongitudinalRows_frozen (s n : ℕ) (hs : 0 < s) (Q : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
    (g : Axis → CylinderL2) (ha : ∀ k, ModeConjugateSymmetric (sourceDensity s (a k)))
    (hg : ∀ i l, (fun ξ => g i (l,ξ)) =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s (a j)) l)
    (hu : u.FourierReal) (hFlow : ∀ b : Axis, u (.inr (b.succ,j)) =
      cylinderCut n (g b) + cylinderCutDerivative Q n b (u (.inl j))) :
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
    simp only [m,hFlow,map_add,cylinderCutDerivative_cut_input]
    rw [cylinderCutDerivative_commute_at_frozen_gradient Q n g _
      (sourceDensity_measurable s (a j)) hg 2 b,
      cylinderCutDerivative_commute Q n 2 b]

theorem cylinderCompressed_velocity_longitudinal_readout_frozen {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s n : ℕ) (hs : 1 ≤ s) (Q : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState) (t : ℝ)
    (j : ReducedComponent) (g : Axis → CylinderL2)
    (ha : ∀ k, ModeConjugateSymmetric (sourceDensity s (a k)))
    (hg : ∀ i l, (fun ξ => g i (l,ξ)) =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s (a j)) l)
    (hu : (u t).FourierReal) (hFit : P.Fits s (configurationSources s n a (u t)))
    (hMass : ‖cylinderMassSource M s (configurationSources s n a (u t))‖ < 1)
    (hComp : ∀ b : Axis, u t (.inr (b.succ,j)) =
      cylinderCut n (g b) + cylinderCutDerivative Q n b (u t (.inl j)))
    (hVel : HasDerivAt (fun r => u r (.inr (0,j)))
      (cylinderCompressedField P M s n Q a (u t) (.inr (0,j))) t) :
    let z (p : Space3 × ℝ) k :=
      realEnvelopeMode (sourceDensity s (configurationSources s n a (u t) k)) p
    let w (p : Space3 × ℝ) k := (cylinderCutReadout n 0 p.2 p.1 (u t (.inr k))).re
    let m (p : Space3 × ℝ) b k :=
      (cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative Q n b (u t (.inr (k,j))))).re
    let vdot := cylinderCompressedField P M s n Q a (u t) (.inr (0,j))
    let E := realEnvelopeMode (fun l ξ => (vdot -
      accelerationToCylinder s (cylinderReducedAcceleration P s n Q a (u t) j)) (l,ξ))
    ∀ p : Space3 × ℝ, (cylinderCutReadout n 0 p.2 p.1 vdot).re =
      reducedLongitudinalVelocityCoeff (z p) * m p 2 0 +
      reducedLongitudinalGradientCoeff (z p) * m p 2 ((2 : Axis).succ) +
      reducedLongitudinalSource c (z p) j (w p) (m p) + E p := by
  intro z w m vdot E p
  have hRows := carrierReached_spatialLongitudinalRows_frozen s n hs Q a (u t) j g ha hg hu hComp
  have h := hasDerivAt_cylinderCompressed_velocity_longitudinal P M s n Q 0 p.2 p.1 a u t j
    (z p) (w p) (m p) hVel hFit hMass
    (fun k => reducedTaylor_readout_mem_eball_of_fits P s _ hFit 0 p.2 p.1 k)
    (hRows.1 p) (by simpa only [w,realEnvelopeMode,cylinderCutReadout_apply] using hRows.2.1 p)
    (hRows.2.2.1 p) (hRows.2.2.2 p)
  exact (hasDerivAt_cylinderCutReadout n 0 p.2 p.1 hVel).unique h

end QG.Scalar.Geometry.AuxiliaryPrice
