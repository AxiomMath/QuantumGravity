import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickWeightedReconstruction
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickPairDerivative
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCauchyWeighted
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMovingGateHomogeneous
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOutgoingTensorSymbolRates

noncomputable section

open Filter MeasureTheory Set QG.Boson QG.Boson.Labels QG.ScalarModel
open scoped ContDiff InnerProductSpace Topology
open QG.Scalar.Evaporation.TerminalContractedShell QG.Scalar.Evaporation.TerminalActualShearSymbol
open QG.Scalar.Binding.PressureFillingSmoothCollarMomentum
open QG.Scalar.Binding.PressureFillingWeylHilbert (ComponentSpace)
open QG.Scalar.Binding.PressureFillingWeylTraceRemainder (fillingTT_gate)
open QG.Scalar.Binding.PressureFillingWeylPhaseVolume (scalarTTProjection)

namespace QG.Scalar.Laboratory

open QG.Boson.TensorTests (screenCoordinate)
open QG.Scalar.Evaporation.TerminalCottonInverse (inverseCotton)
open QG.Scalar.Evaporation.TerminalContractedPotentials (inverseWhiteFactor)

/-- The exact pre-Cotton column of the screened white coordinate. This is
the complex column before taking either real Cauchy projection. -/
def whiteWickCauchyInverseEntry (h : ℝ) (i j : Component) (k : Space3) : ℂ :=
  inverseCotton k (fun a => inverseWhiteFactor h a k * screenCoordinate j k a) i

/-- The two inverse Cauchy entries multiply the original first-leg contraction
before the two outgoing momenta are transformed. Each lift coordinate retains
the same physical length and exact Fourier normalization. -/
theorem whiteWickCauchyPair_sumInput (c : Constants) (cut : ShearCut) (a : Spins 3)
    (α β d K ℓ : ℝ) (h : ComponentSpace Component)
    (i₁ i₂ : Component) (q : Plane) :
    whiteWickCauchyInverseEntry c.hbar i₁ (a 1) q.1 *
      whiteWickCauchyInverseEntry c.hbar i₂ (a 2) q.2 *
        firstLeg (a 0) (fun k => actualSymbol c cut k a) (gatedCollarMomentum α β d K ℓ h) q =
      ∑ j : Component,
        whiteWickSumInput (-ℓ)
          (fun w => whiteWickCauchyInverseEntry c.hbar i₁ (a 1) w.1 *
            whiteWickCauchyInverseEntry c.hbar i₂ (a 2) w.2 *
            ((((ℓ / (2 * Real.pi)) ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
              (whiteWickPairSymbol c cut a w.1 w.2 *
                fillingTT_gate α β d ((ℓ / K) • (-w.1 - w.2)) (a 0) j)))
          (h j) q := by
  rw [oneDate_whiteWick_firstLegSumInput, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [whiteWickSumInput, mul_assoc]

/-- The difference between the original two-position potential and its
two compact cutoffs. -/
def whiteWickOmittedPair (χ : Test) (U : Plane → ℂ) (x : Plane) : ℂ :=
  (1 - (χ x.1 : ℂ) * (χ x.2 : ℂ)) * U x

theorem whiteWickOmittedPair_contDiff (χ : Test) {U : Plane → ℂ} (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (whiteWickOmittedPair χ U) := by
  have hχ : ContDiff ℝ ∞ (fun x : Space3 => (χ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (χ.smooth ⊤)
  exact (contDiff_const.sub ((hχ.comp contDiff_fst).mul (hχ.comp contDiff_snd))).mul hU

/-- Every mixed derivative vanishes where both positions lie in the open
inner ball of the original Cauchy mask. -/
theorem whiteWickOmittedPair_fderiv_zero {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (U : Plane → ℂ) (n : ℕ) {x : Plane} (hx₁ : ‖x.1‖ < r) (hx₂ : ‖x.2‖ < r) :
    iteratedFDeriv ℝ n (whiteWickOmittedPair (oneDateCauchyMask hr hR) U) x = 0 := by
  have h₁ : ∀ᶠ y : Plane in 𝓝 x, ‖y.1‖ < r :=
    (continuous_fst.norm.continuousAt.eventually (Iio_mem_nhds hx₁))
  have h₂ : ∀ᶠ y : Plane in 𝓝 x, ‖y.2‖ < r :=
    (continuous_snd.norm.continuousAt.eventually (Iio_mem_nhds hx₂))
  have he : whiteWickOmittedPair (oneDateCauchyMask hr hR) U =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [h₁, h₂] with y hy₁ hy₂
    have ha := oneDateCauchyMask_one hr hR (mem_closedBall_zero_iff.mpr hy₁.le)
    have hb := oneDateCauchyMask_one hr hR (mem_closedBall_zero_iff.mpr hy₂.le)
    simp only [whiteWickOmittedPair, ha, hb, Complex.ofReal_one, mul_one, sub_self, zero_mul]
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  cases n with
  | zero => ext v; simp
  | succ n => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply]

/-- Apply the two-leg Hilbert estimate to the same pair of physical compact
masks. The remaining spatial premise concerns the omitted potential of the
original two-leg transform. -/
theorem whiteWickCauchyOmitted_weighted_sq_le {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (d e : ℕ) (U : Plane → ℂ) (hU : ContDiff ℝ ∞ U) :
    ∃ C ≥ 0, ∀ (w₁ w₂ : Space3 → ℝ) {B : ℝ}, 0 ≤ B →
      let f := whiteWickOmittedPair (oneDateCauchyMask hr hR) U
      (∀ j ≤ d+e+4, Integrable (iteratedFDeriv ℝ j f) whiteWickPlaneVolume) →
      (∀ j ≤ d+e+4, (∫ x : Plane, ‖iteratedFDeriv ℝ j f x‖ ∂whiteWickPlaneVolume) ≤ B) →
      Measurable w₁ → Measurable w₂ →
      (∀ x, 0 ≤ w₁ x) → (∀ x, 0 ≤ w₂ x) →
      (∀ x, ‖x‖ ≤ 1 → w₁ x ≤ ‖x‖ ^ (-(5/2) : ℝ)) →
      (∀ x, ‖x‖ ≤ 1 → w₂ x ≤ ‖x‖ ^ (-(5/2) : ℝ)) →
      (∀ x, 1 < ‖x‖ → w₁ x ≤ (‖x‖^d)^2) → (∀ x, 1 < ‖x‖ → w₂ x ≤ (‖x‖^e)^2) →
      let g := fun q : Plane => w₁ q.1 * w₂ q.2 * ‖whiteWickPlaneMomentum f q‖^2
      Integrable g whiteWickPlaneVolume ∧ (∫ q, g q ∂whiteWickPlaneVolume) ≤ C * B^2 := by
  obtain ⟨C, hC, h⟩ := whiteWickPlaneMomentum_weighted_sq_le d e
  exact ⟨C, hC, fun w₁ w₂ B hB =>
    h _ w₁ w₂ B (whiteWickOmittedPair_contDiff _ hU) hB⟩

end QG.Scalar.Laboratory
