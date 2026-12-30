import QG.Scalar.Fields.Newton.Readings.HighSecond
import QG.Scalar.Fields.Newton.Readings.NewtonJetLine
import QG.Scalar.Fields.Newton.Activation.HighPolynomialStage

/-! The polynomial chain rule for the diagonal Hessian on the common energy core. -/

noncomputable section

open Filter
open scoped ComplexConjugate Polynomial Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral QG.Scalar.Dynamics.Radiation
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private pairAmp_im_real_smul_right
  from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadHessian

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants}
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))

/-- The first Taylor coefficient scales the input Hessian, and the second
Taylor coefficient scales the square of the first Stone action. -/
theorem HighSecond.polynomial {x u : Amp} {a : Amp → ℝ} {D B : EndJ} {K : ℝ}
    (h : HighSecond c x a D) (hB : NewtonJetLine completedSectors x a u B K)
    (p : ℝ[X]) :
    HighSecond c x (fun y => p.eval (a y))
      ((highPolynomialCoefficient p (a x) 1 : ℂ) • D +
        (highPolynomialCoefficient p (a x) 2 : ℂ) • (B * B)) := by
  have hLine : BroadLine c u B := by
    obtain ⟨X, hX⟩ := ordinaryStone_exists completedSectors hB.valid
    exact ⟨hB.valid, hB.weighted, X, hX, hB.stone X hX⟩
  have hp : ContDiff ℝ 2 p.eval := by
    simpa using p.contDiff_aeval (𝕜 := ℝ) 2
  have hp' := hp.differentiable (by decide)
  have hp'' := hp.differentiable_deriv_two
  let A := highPolynomialCoefficient p (a x) 1
  let C := highPolynomialCoefficient p (a x) 2
  have hA : deriv p.eval (a x) = A := (highPolynomialCoefficient_one p (a x)).symm
  have hC : deriv (deriv p.eval) (a x) = 2 * C := by
    dsimp only [C, highPolynomialCoefficient]
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    norm_num
    ring
  intro v hv hw
  obtain ⟨hNear, g, hg, hb₂⟩ := h v hv hw
  let b (r : ℝ) := a (x + r • v)
  let α := 2 * (pairAmp v u).im
  have hb₀ : b 0 = a x := by simp [b]
  have hb₁ : HasDerivAt b α 0 := by
    have hDeriv := hB.deriv v hv hw
    rw [← pair_conj v u, Complex.conj_im, neg_mul_neg] at hDeriv
    exact hDeriv
  refine ⟨?_, ?_⟩
  · filter_upwards [hNear] with r hr
    exact (hp' (b r)).comp r hr
  let q : Amp := α • u + α • u
  have hSquare : BroadHessian c v q (B * B) := hLine.product hLine hv
  have hq : Amplitude q := amplitude_add (line_valid hB.valid α) (line_valid hB.valid α)
  have hgValid : Amplitude g := by
    obtain ⟨_, hLabel, _⟩ := hg
    exact hLabel.amplitude
  have hPairSquare : (pairAmp v q).im = α ^ 2 := by
    dsimp only [q]
    rw [pair_add_right (line_valid hB.valid α) (line_valid hB.valid α) hv, Complex.add_im]
    simp only [pairAmp_im_real_smul_right]
    dsimp only [α]
    ring
  refine ⟨A • g + C • q, (hg.smul A).add hv (hSquare.smul C), ?_⟩
  have hOuter : HasDerivAt (fun r => deriv p.eval (b r)) ((2 * C) * α) 0 := by
    have hComp := (hp'' (b 0)).hasDerivAt.comp 0 hb₁
    rwa [hb₀, hC] at hComp
  have hProduct := hOuter.fun_mul hb₂
  rw [hb₀, hA, hb₁.deriv] at hProduct
  have hPair : 2 * (pairAmp v (A • g + C • q)).im =
      ((2 * C) * α) * α + A * (2 * (pairAmp v g).im) := by
    rw [pair_add_right (line_valid hgValid A) (line_valid hq C) hv, Complex.add_im,
      pairAmp_im_real_smul_right, pairAmp_im_real_smul_right, hPairSquare]
    ring
  rw [hPair]
  apply hProduct.congr_of_eventuallyEq
  filter_upwards [hNear] with r hr
  exact ((hp' (b r)).hasDerivAt.comp r hr.hasDerivAt).deriv

end QG.Scalar.Fields
