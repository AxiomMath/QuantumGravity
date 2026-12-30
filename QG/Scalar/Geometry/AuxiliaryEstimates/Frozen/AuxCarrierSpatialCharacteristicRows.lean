import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOrdinaryMeanJets
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicPath

/-! Ordinary differentiated longitudinal equations of the original
cutoff state. The space derivative acts before the eigenrow is applied. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 3500
set_option maxHeartbeats 2400000

open private fderiv_realEnvelopeMode_apply_space from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOrdinaryMeanJets
open private cutPrice_finite cutDensity_measurable from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource

/-- Ordinary and lifted derivatives commute on every projected slot,
with their original cutoff and carrier. -/
theorem cylinderCutDerivative_commute_carriers (Q q : ℝ) (n : ℕ) (i j : Axis) (v : CylinderL2) :
    cylinderCutDerivative Q n i (cylinderCutDerivative q n j v) =
      cylinderCutDerivative q n j (cylinderCutDerivative Q n i v) := by
  apply Lp.ext
  filter_upwards [cylinderCutDerivative_ae Q n i (cylinderCutDerivative q n j v),
    cylinderCutDerivative_ae q n j (cylinderCutDerivative Q n i v),
    cylinderCutDerivative_ae Q n i v, cylinderCutDerivative_ae q n j v] with p hi hj hvi hvj
  by_cases hp : p ∈ cylinderCutSet n
  · have hi' := hi
    have hj' := hj
    simp only [Set.indicator_of_mem hp] at hi' hj' hvi hvj
    rw [hi', hj', hvi, hvj, mul_left_comm]
  · simp [hi,hj,hp]

theorem contDiff_cylinderCutReadout_unshifted (n k : ℕ) (v : CylinderL2) :
    ContDiff ℝ k (fun p : Space3 × ℝ => (cylinderCutReadout n 0 p.2 p.1 v).re) := by
  let f : ModeDensity := fun l k => cylinderCut n v (l,k)
  have hf : ∀ l, Measurable (f l) := cutDensity_measurable n v
  have hF : modeSourceNorm k 1 f < (∞ : ℝ≥0∞) := (cutPrice_finite k n v).1
  simp_rw [cylinderCutReadout_apply]
  change ContDiff ℝ k (realEnvelopeMode f)
  exact contDiff_realEnvelopeMode k hf hF

theorem envelopeLineD_cylinderCutReadout (n : ℕ) (v : CylinderL2) (p : Space3 × ℝ) (i : Axis) :
    envelopeLineD (fun q => (cylinderCutReadout n 0 q.2 q.1 v).re) p i =
      (cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative 0 n i v)).re := by
  rw [cylinderCutReadout_cutDerivative]
  simp_rw [cylinderCutReadout_apply]
  exact fderiv_realEnvelopeMode_apply_space
    (cutDensity_measurable n v) (cutPrice_finite 1 n v).1 p i

/-- Propagate the actual differentiated longitudinal gradient slot
along the same signed lifted curve as the differentiated velocity. -/
theorem hasDerivWithinAt_spatialGradient_liftedPath (n : ℕ) (Q θ : ℝ) (x : Space3)
    (i : Axis) {g v : ℝ → CylinderL2} {γ : ℝ → ℝ} {γ' t : ℝ} {J : Set ℝ}
    (hg : HasDerivWithinAt g (cylinderCutDerivative Q n 2 (v t)) J t)
    (hγ : HasDerivWithinAt γ γ' J t) :
    let y := x + γ t • axis 2
    let α := θ + Q * γ t
    let D := cylinderCutDerivative 0 n i
    let L := cylinderCutDerivative Q n 2
    HasDerivWithinAt (fun s => (cylinderCutReadout n 0 (θ + Q * γ s) (x + γ s • axis 2) (D (g s))).re)
      ((cylinderCutReadout n 0 α y (L (D (v t)))).re +
        γ' * (cylinderCutReadout n 0 α y (L (D (g t)))).re) J t := by
  intro y α D L
  have hD : HasDerivWithinAt (fun s => D (g s)) (D (L (v t))) J t :=
    (D.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hg
  have hh := hasDerivWithinAt_cylinderCutReadout_lifted_longitudinal n Q θ x hD hγ
  have he : D (L (v t)) = L (D (v t)) := cylinderCutDerivative_commute_carriers 0 Q n i 2 _
  simpa only [he] using hh

/-- Differentiate the actual longitudinal velocity equation in an ordinary
spatial direction. The source derivative includes the two derivatives
of the variable principal coefficients and the original cutoff defect. -/
theorem hasDerivAt_cylinderCompressed_spatialVelocity_longitudinal {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s n : ℕ) (Q θ : ℝ)
    (x : Space3) (i : Axis) (a : ReducedComponent → HarmonicLp 1)
    (u : ℝ → CylinderReducedState) (t : ℝ) (j : ReducedComponent)
    (z : Space3 × ℝ → ReducedComponent → ℝ) (w : Space3 × ℝ → ReducedRate → ℝ)
    (m : Space3 × ℝ → Axis → Index → ℝ)
    (hflow : HasDerivAt (fun τ => u τ (.inr (0,j)))
      (cylinderCompressedField P M s n Q a (u t) (.inr (0,j))) t)
    (ha : P.Fits s (configurationSources s n a (u t)))
    (hM : ‖cylinderMassSource M s (configurationSources s n a (u t))‖ < 1)
    (hz : ∀ p i, z p ∈ Metric.eball (0 : ReducedComponent → ℝ) (P.radius i))
    (hval : ∀ (p : Space3 × ℝ) k,
      evalMode 0 (sourceDensity s (configurationSources s n a (u t) k)) p.2 p.1 = (z p k : ℂ))
    (hrate : ∀ (p : Space3 × ℝ) k,
      evalMode 0 (intersectionDensity s (sourceRate s n (u t) k)) p.2 p.1 = (w p k : ℂ))
    (hderiv : ∀ (p : Space3 × ℝ) a b,
      evalMode 0 (intersectionDensity s (sourceRateDerivative s n Q (u t) a (b,j))) p.2 p.1 = (m p a b : ℂ))
    (hcompat : ∀ p (a : Axis), m p 2 a.succ = m p a ((2 : Axis).succ))
    (hA : DifferentiableAt ℝ (fun p => reducedLongitudinalVelocityCoeff (z p)) (x,θ))
    (hB : DifferentiableAt ℝ (fun p => reducedLongitudinalGradientCoeff (z p)) (x,θ))
    (hR : DifferentiableAt ℝ (fun p => reducedLongitudinalSource c (z p) j (w p) (m p)) (x,θ)) :
    let p : Space3 × ℝ := (x,θ)
    let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a (u t) j)
    let e := cylinderCompressedField P M s n Q a (u t) (.inr (0,j)) - f
    let E (q : Space3 × ℝ) := realEnvelopeMode (fun l k => e (l,k)) q
    let A q := reducedLongitudinalVelocityCoeff (z q)
    let B q := reducedLongitudinalGradientCoeff (z q)
    let R q := reducedLongitudinalSource c (z q) j (w q) (m q)
    let v (τ : ℝ) := u τ (.inr (0,j))
    let g (τ : ℝ) := u τ (.inr (((2 : Axis).succ),j))
    let D := cylinderCutDerivative 0 n i
    let L := cylinderCutDerivative Q n 2
    DifferentiableAt ℝ E p →
    HasDerivAt (fun τ => (cylinderCutReadout n 0 θ x (D (v τ))).re)
      (A p * (cylinderCutReadout n 0 θ x (L (D (v t)))).re +
       B p * (cylinderCutReadout n 0 θ x (L (D (g t)))).re +
       (envelopeLineD A p i * m p 2 0 + envelopeLineD B p i * m p 2 ((2 : Axis).succ)) +
       envelopeLineD R p i + envelopeLineD E p i) t := by
  intro p f e E A B R v g D L hE
  let vdot := cylinderCompressedField P M s n Q a (u t) (.inr (0,j))
  let J (b : Index) (q : Space3 × ℝ) :=
    (cylinderCutReadout n 0 q.2 q.1 (L (u t (.inr (b,j))))).re
  have hJ (q : Space3 × ℝ) b : J b q = m q 2 b := by
    have he := congrArg Complex.re (hderiv q 2 b)
    rw [sourceRateDerivative] at he
    rw [evalMode_congr_ae 0 q.2 q.1 (fun l => cylinderCutToRate_density s n
      (L (u t (.inr (b,j)))) l)] at he
    simpa only [J,cylinderCutReadout_apply,Complex.ofReal_re] using he
  have hEq (q : Space3 × ℝ) : (cylinderCutReadout n 0 q.2 q.1 vdot).re =
      A q * J 0 q + B q * J ((2 : Axis).succ) q + R q + E q := by
    rw [hJ,hJ]
    exact (hasDerivAt_cylinderCutReadout n 0 q.2 q.1 hflow).unique
      (hasDerivAt_cylinderCompressed_velocity_longitudinal P M s n Q 0 q.2 q.1 a u t j
        (z q) (w q) (m q) hflow ha hM (hz q) (hval q) (hrate q) (hderiv q) (hcompat q))
  have hj b : ContDiff ℝ 1 (J b) := contDiff_cylinderCutReadout_unshifted n 1 _
  have hDeriv := (((hA.hasFDerivAt.mul ((hj 0).differentiable one_ne_zero p).hasFDerivAt).add
    (hB.hasFDerivAt.mul ((hj ((2 : Axis).succ)).differentiable one_ne_zero p).hasFDerivAt)).add
    hR.hasFDerivAt).add hE.hasFDerivAt
  have hDf := congrArg (fun T : Space3 × ℝ →L[ℝ] ℝ => T (axis i,0)) hDeriv.fderiv
  have hF : envelopeLineD (fun q => (cylinderCutReadout n 0 q.2 q.1 vdot).re) p i =
      (A p * envelopeLineD (J 0) p i + envelopeLineD A p i * J 0 p +
        (B p * envelopeLineD (J ((2 : Axis).succ)) p i +
          envelopeLineD B p i * J ((2 : Axis).succ) p)) +
        envelopeLineD R p i + envelopeLineD E p i := by
    rw [funext hEq]
    simp only [add_apply,smul_apply,smul_eq_mul] at hDf
    change envelopeLineD (fun q => A q * J 0 q + B q * J ((2 : Axis).succ) q + R q + E q) p i =
      A p * envelopeLineD (J 0) p i + J 0 p * envelopeLineD A p i +
        (B p * envelopeLineD (J ((2 : Axis).succ)) p i +
          J ((2 : Axis).succ) p * envelopeLineD B p i) +
        envelopeLineD R p i + envelopeLineD E p i at hDf
    rw [hDf]
    ring
  rw [envelopeLineD_cylinderCutReadout] at hF
  have hJD (b : Index) : envelopeLineD (J b) p i =
      (cylinderCutReadout n 0 θ x (L (D (u t (.inr (b,j)))))).re := by
    unfold J
    rw [envelopeLineD_cylinderCutReadout]
    congr 2
    exact cylinderCutDerivative_commute_carriers 0 Q n i 2 _
  rw [hJD,hJD,hJ,hJ] at hF
  have hD := (D.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hflow
  apply (hasDerivAt_cylinderCutReadout n 0 θ x hD).congr_deriv
  change (cylinderCutReadout n 0 θ x (D vdot)).re = _
  rw [hF]
  dsimp only [v,g]
  ring

/-- Pull the differentiated velocity equation back to a lifted curve.
The fixed-point source is preserved, and the curve adds only its
transport velocity times the lifted derivative. -/
theorem hasDerivWithinAt_spatialVelocity_liftedPath (n : ℕ) (Q θ : ℝ) (x : Space3)
    (i : Axis) {g v : ℝ → CylinderL2} {vdot : CylinderL2} {γ : ℝ → ℝ}
    {γ' t : ℝ} {J : Set ℝ} (A B R : Space3 × ℝ → ℝ)
    (hv : HasDerivAt v vdot t)
    (hγ : HasDerivWithinAt γ γ' J t)
    (hrow : ∀ p : Space3 × ℝ,
      let D := cylinderCutDerivative 0 n i
      let L := cylinderCutDerivative Q n 2
      HasDerivAt (fun τ => (cylinderCutReadout n 0 p.2 p.1 (D (v τ))).re)
        (A p * (cylinderCutReadout n 0 p.2 p.1 (L (D (v t)))).re +
         B p * (cylinderCutReadout n 0 p.2 p.1 (L (D (g t)))).re + R p) t) :
    let p := (x + γ t • axis 2, θ + Q * γ t)
    let D := cylinderCutDerivative 0 n i
    let L := cylinderCutDerivative Q n 2
    HasDerivWithinAt
      (fun s => (cylinderCutReadout n 0 (θ + Q * γ s) (x + γ s • axis 2) (D (v s))).re)
      ((A p + γ') * (cylinderCutReadout n 0 p.2 p.1 (L (D (v t)))).re +
       B p * (cylinderCutReadout n 0 p.2 p.1 (L (D (g t)))).re + R p) J t := by
  intro p D L
  have hD : HasDerivAt (fun s => D (v s)) (D vdot) t :=
    (D.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hv
  have he := (hasDerivAt_cylinderCutReadout n 0 p.2 p.1 hD).unique (hrow p)
  have h := hasDerivWithinAt_cylinderCutReadout_lifted_longitudinal n Q θ x
    hD.hasDerivWithinAt hγ
  apply h.congr_deriv
  change (cylinderCutReadout n 0 p.2 p.1 (D vdot)).re +
    γ' * (cylinderCutReadout n 0 p.2 p.1 (L (D (v t)))).re = _
  rw [he]
  ring

end QG.Scalar.Geometry.AuxiliaryPrice
