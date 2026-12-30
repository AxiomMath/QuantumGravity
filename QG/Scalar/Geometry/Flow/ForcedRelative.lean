import QG.Scalar.Geometry.Dirichlet.RelativeFlow
import QG.Scalar.Geometry.Flow.CutFlowMultiplier

/-! Relative-energy differentiation with an error in the Hamiltonian velocity. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

theorem normAmp_sub_le_add {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) :
    normAmp (u - v) ≤ normAmp u + normAmp v := by
  rw [← ampLp_norm (amplitude_sub hu hv), ampLp_sub hu hv, ← ampLp_norm hu, ← ampLp_norm hv]
  exact norm_sub_le _ _

private theorem amplitude_vectorField {g : Amp} (hg : X 2 g) : Amplitude (vectorField g) := by
  have h := vectorField_X0 hg
  have he : xWeight 0 (vectorField g) = vectorField g := by
    funext k
    simp [xWeight, weightedAmp]
  simpa only [X, he] using h

private theorem vectorField_sub (g h : Amp) :
    vectorField (g - h) = vectorField g - vectorField h := by
  funext k i
  simp only [vectorField, Pi.sub_apply, mul_sub]

/-- The physical error made by restricting the vector field to frequencies
below the cutoff is bounded by the order-two gradient norm. -/
theorem cutoff_velocity_error (n : ℕ) {g : Amp} (hg : X 2 g) :
    Amplitude (vectorField (energyCutoff n g) - vectorField g) ∧
      normAmp (vectorField (energyCutoff n g) - vectorField g) ≤
        2 * ((n : ℝ) + 1)⁻¹ * xNorm 2 g := by
  let S := Metric.ball (0 : Space3) (n : ℝ)
  let w (k : Space3) := Sᶜ.indicator (fun k => ‖k‖) k
  have hMeas : Measurable w := measurable_norm.indicator (show MeasurableSet S from measurableSet_ball).compl
  have hb (k : Space3) : |w k| ≤ 2 * ((n : ℝ) + 1)⁻¹ * bracket k ^ 2 := by
    have hkbr : bracket k ^ 2 = 1 + ‖k‖ ^ 2 := by
      rw [bracket, Real.sq_sqrt (by positivity)]
    rw [hkbr]
    by_cases hk : k ∈ S
    · simp only [w, indicator_of_notMem (notMem_compl_iff.mpr hk), abs_zero]
      positivity
    · have hn : (n : ℝ) ≤ ‖k‖ := le_of_not_gt (fun h => hk (mem_ball_zero_iff.mpr h))
      have hden : 0 < (n : ℝ) + 1 := by positivity
      have hk' : k ∈ Sᶜ := hk
      simp only [w, indicator_of_mem hk', abs_of_nonneg (norm_nonneg k)]
      calc
        ‖k‖ ≤ 2 * (1 + ‖k‖ ^ 2) / ((n : ℝ) + 1) := by
          apply (le_div_iff₀ hden).2
          have hmul := mul_le_mul_of_nonneg_right hn (norm_nonneg k)
          nlinarith only [hmul, sq_nonneg (‖k‖ - 1)]
        _ = 2 * ((n : ℝ) + 1)⁻¹ * (1 + ‖k‖ ^ 2) := by rw [div_eq_mul_inv]; ring
  have he : vectorField (energyCutoff n g) - vectorField g = Complex.I • weightedAmp g w := by
    funext k i
    classical
    by_cases hk : k ∈ S
    · simp [energyCutoff, vectorField, weightedAmp, w, S, hk]
    · simp [energyCutoff, vectorField, weightedAmp, w, S, hk, Complex.real_smul, mul_assoc]
  have hw := weighted_amplitude_of_X hg hMeas hb
  have hI := amplitude_smul Complex.I hw.1
  rw [he]
  refine ⟨hI, ?_⟩
  rw [← ampLp_norm hI, ampLp_smul _ hw.1, norm_smul, Complex.norm_I, one_mul, ampLp_norm hw.1]
  exact hw.2

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- For arbitrary order-two path velocities, relative energy differentiates
into a common-translation remainder and a pairing with the velocity difference. -/
theorem forced_relative_hasDerivAt {u v : ℝ → Amp} {t : ℝ} {a b : Amp}
    (hu : inBall G.radius (u t)) (hv : inBall G.radius (v t)) (ha : X 2 a) (hb : X 2 b)
    (hP : HasDerivAt (fun τ => coordinates 2 (u τ)) (coordinates 2 a) t)
    (hQ : HasDerivAt (fun τ => coordinates 2 (v τ)) (coordinates 2 b) t) :
    let p := coordinates 2 (u t)
    let q := coordinates 2 (v t)
    let β := coordinates 2 b
    HasDerivAt (fun τ => B.relative (coordinates 2 (u τ)) (coordinates 2 (v τ)))
      (fderiv ℝ B.e p β - fderiv ℝ B.e q β - fderiv ℝ (fderiv ℝ B.e) q β (p - q) +
        2 * (pairAmp (G.grad (u t) - G.grad (v t)) (a - b)).re) t := by
  let p := coordinates 2 (u t)
  let q := coordinates 2 (v t)
  let α := coordinates 2 a
  let β := coordinates 2 b
  have hp := G.energy_analytic hu
  have hq := G.energy_analytic hv
  have hEP := hp.differentiableAt.hasFDerivAt.comp_hasDerivAt t hP
  have hEQ := hq.differentiableAt.hasFDerivAt.comp_hasDerivAt t hQ
  have hDQ := hq.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt t hQ
  have hD : HasDerivAt (fun τ => B.relative (coordinates 2 (u τ)) (coordinates 2 (v τ)))
      (fderiv ℝ B.e p α - fderiv ℝ B.e q β -
        (fderiv ℝ (fderiv ℝ B.e) q β (p - q) + fderiv ℝ B.e q (α - β))) t := by
    simpa only [StationaryEnergy.relative, Function.comp_apply, Pi.sub_apply] using!
      (hEP.sub hEQ).sub (hDQ.clm_apply (hP.sub hQ))
  have hpair : fderiv ℝ B.e p (α - β) - fderiv ℝ B.e q (α - β) =
      2 * (pairAmp (G.grad (u t) - G.grad (v t)) (a - b)).re := by
    have hab := x_sub ha hb
    change fderiv ℝ B.e (coordinates 2 (u t)) (coordinates 2 a - coordinates 2 b) -
      fderiv ℝ B.e (coordinates 2 (v t)) (coordinates 2 a - coordinates 2 b) = _
    rw [← coordinates_sub ha hb, G.slope_eq hu hab, G.slope_eq hv hab,
      pair_sub_left (amplitude_norm_of_X (G.grad_X _)).1 (amplitude_norm_of_X (G.grad_X _)).1
        (amplitude_norm_of_X hab).1, Complex.sub_re, mul_sub]
  rw [map_sub (fderiv ℝ B.e p) α β, map_sub (fderiv ℝ B.e q) α β] at hpair
  have he : fderiv ℝ B.e p α - fderiv ℝ B.e q β -
        (fderiv ℝ (fderiv ℝ B.e) q β (p - q) + fderiv ℝ B.e q (α - β)) =
      fderiv ℝ B.e p β - fderiv ℝ B.e q β - fderiv ℝ (fderiv ℝ B.e) q β (p - q) +
        2 * (pairAmp (G.grad (u t) - G.grad (v t)) (a - b)).re := by
    rw [map_sub (fderiv ℝ B.e q) α β]
    linarith only [hpair]
  rw [he] at hD
  exact hD

end PhaseGradient

/-- Skewness removes the difference of the full Hamiltonian velocities
from the physical pairing. Only the velocity defects enter the bound. -/
theorem forced_velocity_pair_bound {g h a b : Amp} (hg : X 2 g) (hh : X 2 h)
    (ha : Amplitude a) (hb : Amplitude b) :
    |(pairAmp (g - h) (a - b)).re| ≤ normAmp (g - h) *
      (normAmp (a - vectorField g) + normAmp (b - vectorField h)) := by
  let f := g - h
  let e := a - vectorField g
  let d := b - vectorField h
  have hf := amplitude_norm_of_X (x_sub hg hh)
  have he := amplitude_sub ha (amplitude_vectorField hg)
  have hd := amplitude_sub hb (amplitude_vectorField hh)
  have hj : Amplitude (vectorField f) := amplitude_vectorField (x_sub hg hh)
  have hsplit : a - b = vectorField f + (e - d) := by
    change a - b = vectorField (g - h) + ((a - vectorField g) - (b - vectorField h))
    rw [vectorField_sub]
    abel
  have hz : (pairAmp f (vectorField f)).re = 0 := by
    linarith only [vectorField_pair_skew f f]
  rw [hsplit, pair_add_right hj (amplitude_sub he hd) hf.1, Complex.add_re, hz, zero_add]
  exact ((Complex.abs_re_le_norm _).trans (pair_bound hf.1 (amplitude_sub he hd))).trans
    (mul_le_mul_of_nonneg_left (normAmp_sub_le_add he hd) (Real.sqrt_nonneg _))

end QG.Scalar.Geometry.Dirichlet
