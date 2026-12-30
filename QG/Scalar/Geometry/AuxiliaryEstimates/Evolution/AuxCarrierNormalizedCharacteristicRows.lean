import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierNormalizedLiftedReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSpatialRows
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealSymmetricFlow

/-! Exact uncommuted and normalized lifted equations for the actual
longitudinal velocity slots of the reached orbit. -/

noncomputable section
open ContinuousLinearMap MeasureTheory QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 3500
set_option maxHeartbeats 5000000

theorem cylinderCompressed_velocity_longitudinal_readout {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s n : ℕ) (hs : 1 ≤ s) (Q : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState) (t : ℝ)
    (j : ReducedComponent) (z₀ : CylinderL2)
    (ha : ∀ k, ModeConjugateSymmetric (sourceDensity s (a k)))
    (hu : (u t).FourierReal) (hFit : P.Fits s (configurationSources s n a (u t)))
    (hMass : ‖cylinderMassSource M s (configurationSources s n a (u t))‖ < 1)
    (hComp : ∀ b : Axis, u t (.inr (b.succ,j)) =
      cylinderCutDerivative Q n b (cylinderCut n z₀ + u t (.inl j)))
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
  have hRows := carrierReached_spatialLongitudinalRows s n hs Q a (u t) j z₀ ha hu hComp
  have h := hasDerivAt_cylinderCompressed_velocity_longitudinal P M s n Q 0 p.2 p.1 a u t j
    (z p) (w p) (m p) hVel hFit hMass
    (fun k => reducedTaylor_readout_mem_eball_of_fits P s _ hFit 0 p.2 p.1 k)
    (hRows.1 p) (by simpa only [w,realEnvelopeMode,cylinderCutReadout_apply] using hRows.2.1 p)
    (hRows.2.2.1 p) (hRows.2.2.2 p)
  exact (hasDerivAt_cylinderCutReadout n 0 p.2 p.1 hVel).unique h

/-- Applying the normalized lifted derivative to the velocity identity
keeps the same principal part on the two transformed columns. -/
theorem cylinderCutReadout_normalizedLongitudinal_row
    (n : ℕ) (Q : ℝ) (v g vdot : CylinderL2) (A B R E : Space3 × ℝ → ℝ)
    (p : Space3 × ℝ)
    (hA : DifferentiableAt ℝ A p) (hB : DifferentiableAt ℝ B p)
    (hR : DifferentiableAt ℝ R p) (hE : DifferentiableAt ℝ E p) :
    let L := cylinderCutDerivative Q n 2
    let D := (Q⁻¹ : ℝ) • L
    let V q := (cylinderCutReadout n 0 q.2 q.1 (L v)).re
    let G q := (cylinderCutReadout n 0 q.2 q.1 (L g)).re
    (∀ q : Space3 × ℝ, (cylinderCutReadout n 0 q.2 q.1 vdot).re = A q * V q + B q * G q + R q + E q) →
    (cylinderCutReadout n 0 p.2 p.1 (D vdot)).re =
      A p * (cylinderCutReadout n 0 p.2 p.1 (L (D v))).re +
      B p * (cylinderCutReadout n 0 p.2 p.1 (L (D g))).re +
      ((Q⁻¹ * envelopeLiftedD Q A p) * V p + (Q⁻¹ * envelopeLiftedD Q B p) * G p +
        Q⁻¹ * envelopeLiftedD Q R p + Q⁻¹ * envelopeLiftedD Q E p) := by
  intro L D V G hEq
  have hV := (contDiff_cylinderCutReadout_unshifted n 1 (L v)).differentiable one_ne_zero p
  have hG := (contDiff_cylinderCutReadout_unshifted n 1 (L g)).differentiable one_ne_zero p
  have hD := (((hA.hasFDerivAt.mul hV.hasFDerivAt).add (hB.hasFDerivAt.mul hG.hasFDerivAt)).add
    hR.hasFDerivAt).add hE.hasFDerivAt
  have hDf := congrArg (fun T : Space3 × ℝ →L[ℝ] ℝ => T (axis 2,Q)) hD.fderiv
  simp only [add_apply, smul_apply, smul_eq_mul] at hDf
  have hLift : envelopeLiftedD Q (fun q => (cylinderCutReadout n 0 q.2 q.1 vdot).re) p =
      A p * envelopeLiftedD Q V p + V p * envelopeLiftedD Q A p +
      (B p * envelopeLiftedD Q G p + G p * envelopeLiftedD Q B p) +
      envelopeLiftedD Q R p + envelopeLiftedD Q E p := by
    rw [funext hEq]
    exact hDf
  rw [envelopeLiftedD_cylinderCutReadout] at hLift
  have hVL : envelopeLiftedD Q V p = (cylinderCutReadout n 0 p.2 p.1 (L (L v))).re :=
    envelopeLiftedD_cylinderCutReadout Q n (L v) p
  have hGL : envelopeLiftedD Q G p = (cylinderCutReadout n 0 p.2 p.1 (L (L g))).re :=
    envelopeLiftedD_cylinderCutReadout Q n (L g) p
  have hMap (h : CylinderL2) : (cylinderCutReadout n 0 p.2 p.1 (D h)).re =
      Q⁻¹ * (cylinderCutReadout n 0 p.2 p.1 (L h)).re := by
    change (cylinderCutReadout n 0 p.2 p.1 (Q⁻¹ • L h)).re = _
    rw [(cylinderCutReadout n 0 p.2 p.1).map_smul_of_tower]
    change ((↑(Q⁻¹) : ℂ) * cylinderCutReadout n 0 p.2 p.1 (L h)).re = _
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hCom (h : CylinderL2) : L (D h) = D (L h) :=
    L.map_smul_of_tower (Q⁻¹ : ℝ) (L h)
  rw [hCom v,hCom g,hMap,hMap,hMap,hLift,hVL,hGL]
  ring

end QG.Scalar.Geometry.AuxiliaryPrice
