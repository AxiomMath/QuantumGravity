import QG.Scalar.Dynamics.Einstein.Fluctuations.KickTangentDifference
import QG.Scalar.Dynamics.Einstein.Transport.OrbitBounds
import QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitShearZero

/-! Closeness in the energy coordinate after undoing the physical shear. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order normAmp_sub_le_add x_sub)
open QG.Scalar.Laboratory (newton_energy_label)
open private response_drift_polar_tangent from QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseDriftPolar
open private orbit_energy_sq_le from QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitShearZero
open private orbit_moment_bounds from QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private bare_norm_le_weighted from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

private theorem orbit_fit_toEnergy_sub (c : Constants) (f g : Amp) :
    toEnergy c (f - g) = toEnergy c f - toEnergy c g := by
  funext k
  exact smul_sub _ _ _

private theorem orbit_drift_difference_bound {c : Constants} (A : Shear c) :
    ∃ D ≥ (0 : ℝ), ∀ {l : ℝ}, 0 < l → ∀ {a b : Amp}, Amplitude a → Amplitude b →
      X 2 (toEnergy c a) → X 2 (toEnergy c b) →
      normAmp ((scaleKickCentre A l a - a) - (scaleKickCentre A l b - b)) ≤
        D * xNorm 2 (toEnergy c a - toEnergy c b) * normAmp (a + b) := by
  obtain ⟨D,hD,hTangent⟩ := kick_tangent_difference A
  refine ⟨D,hD,?_⟩
  intro l hl a b ha hb haX hbX
  let f := toAmp c (toEnergy c a)
  let g := toAmp c (toEnergy c b)
  let v := f + g
  let F (u : Amp) := responseLargeKickCenterLabel A hl u - u
  let P := QuadraticMap.polar F
  have hfa : f =ᵐ[volume] a := toAmp_toEnergy c a
  have hgb : g =ᵐ[volume] b := toAmp_toEnergy c b
  have hf := (amplitude_congr hfa).mpr ha
  have hg := (amplitude_congr hgb).mpr hb
  have hv := amplitude_add hf hg
  have hSum {u : Amp} (hu : Amplitude u) : P u v =ᵐ[volume] P u f + P u g := by
    simpa only [v,one_smul] using response_drift_polar_ray A hl hu hg hf 1
  have hPolar : P f v - P g v =ᵐ[volume] (2 : ℝ) • (F f - F g) := by
    refine ((hSum hf).sub (hSum hg)).trans ?_
    have hComm : P g f = P f g := QuadraticMap.polar_comm F g f
    rw [hComm, smul_sub]
    have he : P f f + P f g - (P f g + P g g) = P f f - P g g := by abel
    rw [he]
    exact (response_drift_polar_diagonal A hl hf).sub (response_drift_polar_diagonal A hl hg)
  let u := (kickTangent A hl f).direct v
  let w := (kickTangent A hl g).direct v
  have he : u - w =ᵐ[volume] (2 : ℝ) • (F f - F g) := by
    have hT : (u - v) - (w - v) =ᵐ[volume] P f v - P g v :=
      ((response_drift_polar_tangent A hl hf hv).symm).sub
        (response_drift_polar_tangent A hl hg hv).symm
    rw [sub_sub_sub_cancel_right] at hT
    exact hT.trans hPolar
  have hF_valid {s : Amp} (hs : Amplitude s) : Amplitude (F s) :=
    amplitude_sub (amplitude_add hs (amplitude_smul _ (config_valid _))) hs
  have hNorm : normAmp (u - w) = 2 * normAmp (F f - F g) := by
    rw [normAmp_congr he, normAmp_real_smul _ (amplitude_sub (hF_valid hf) (hF_valid hg)),
      abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  simp only [scaleKickCentre, dite_eq_left hl]
  change normAmp (F a - F b) ≤ _
  have hFa : F f = F a := response_drift_congr A hl hf ha hfa
  have hFb : F g = F b := response_drift_congr A hl hg hb hgb
  rw [← hFa, ← hFb]
  calc
    _ ≤ 2 * normAmp (F f - F g) := le_mul_of_one_le_left (Real.sqrt_nonneg _) one_le_two
    _ = normAmp (u - w) := hNorm.symm
    _ ≤ D * xNorm 2 (toEnergy c a - toEnergy c b) * normAmp v :=
      hTangent hl haX hbX hf hg hv
    _ = _ := by rw [normAmp_congr (hfa.add hgb)]

/-- Undoing the same physical shear preserves closeness at every fixed energy order. -/
theorem orbit_undo_fit {c : Constants} (A : Shear c) {L : ℕ → ℝ} {x y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    (hx : BroadEntry c L (fun _ => 1) x) (hy : BroadEntry c L (fun _ => 1) y)
    (h0 : Tendsto (fun n => xNorm 2 (toEnergy c (x n) - toEnergy c (y n))) atTop (𝓝 0)) :
    ∀ m, Tendsto (fun n => xNorm m (toEnergy c (responseUndo A (L n) (x n)) -
      toEnergy c (responseUndo A (L n) (y n)))) atTop (𝓝 0) := by
  let d (n : ℕ) := (scaleKickCentre A (L n) (x n) - x n) - (scaleKickCentre A (L n) (y n) - y n)
  let u (n : ℕ) := responseUndo A (L n) (x n) - responseUndo A (L n) (y n)
  have hd : BroadEntry c L (fun _ => 1) d :=
    ((orbit_bounded_shear A hL hl hx).sub hx).sub ((orbit_bounded_shear A hL hl hy).sub hy)
  have hu : BroadEntry c L (fun _ => 1) u :=
    (orbit_bounded_undo A hL hl hx).sub (orbit_bounded_undo A hL hl hy)
  have hxX (n : ℕ) := (newton_energy_label c 2 (hx.input.valid n) (hx.input.weighted n 3)).1
  have hyX (n : ℕ) := (newton_energy_label c 2 (hy.input.valid n) (hy.input.weighted n 3)).1
  have hInputEnergy (n : ℕ) := amplitude_norm_of_order (x_sub (hxX n) (hyX n))
  have hInputZero : Tendsto (fun n => normAmp (toEnergy c (x n) - toEnergy c (y n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => (hInputEnergy n).2) h0
  obtain ⟨D,hD,hDifference⟩ := orbit_drift_difference_bound A
  let hSum := (hx.add hy).input
  obtain ⟨B,_,hSize⟩ := hSum.size 0
  have hDriftUpper : Tendsto (fun n => (D*B)*xNorm 2 (toEnergy c (x n) - toEnergy c (y n)))
      atTop (𝓝 0) := by simpa only [mul_zero] using h0.const_mul (D*B)
  have hDriftNorm : Tendsto (fun n => normAmp (d n)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _) ?_ hDriftUpper
    filter_upwards [hSize] with n hSize
    have hBare : normAmp (x n + y n) ≤ B :=
      (bare_norm_le_weighted (hSum.valid n) 0 (hSum.weighted n 0)).trans
        (by simpa only [abs_one, mul_one] using hSize)
    calc
      _ ≤ D * xNorm 2 (toEnergy c (x n) - toEnergy c (y n)) * normAmp (x n + y n) :=
        hDifference (hl n) (hx.input.valid n) (hy.input.valid n) (hxX n) (hyX n)
      _ ≤ _ := by
        rw [mul_right_comm D]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBare hD) (Real.sqrt_nonneg _)
  obtain ⟨K,_,hWeight⟩ := hd.input.size 1
  have hSquareUpper : Tendsto (fun n => normAmp (d n) * (c.hbar*K)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hDriftNorm.mul_const (c.hbar*K)
  have hSquare : Tendsto (fun n => normAmp (toEnergy c (d n))^2) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) ?_ hSquareUpper
    filter_upwards [hWeight] with n hWeight
    exact (orbit_energy_sq_le (hd.input.valid n) (hd.input.weighted n 1)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by simpa only [abs_one, mul_one] using hWeight) c.quantum.le) (Real.sqrt_nonneg _))
  have hRoot : Tendsto (fun n => Real.sqrt (normAmp (toEnergy c (d n))^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hSquare
  have hDriftEnergy : Tendsto (fun n => normAmp (toEnergy c (d n))) atTop (𝓝 0) :=
    hRoot.congr fun n => Real.sqrt_sq (Real.sqrt_nonneg _)
  have hdE (n : ℕ) := (amplitude_norm_of_order
    (newton_energy_label c 0 (hd.input.valid n) (hd.input.weighted n 1)).1).1
  have hSumZero : Tendsto (fun n => normAmp (toEnergy c (x n) - toEnergy c (y n)) +
      normAmp (toEnergy c (d n))) atTop (𝓝 0) := by
    simpa only [add_zero] using hInputZero.add hDriftEnergy
  have hZero : Tendsto (fun n => normAmp (toEnergy c (u n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) hSumZero
    have he : u n = (x n - y n) - d n := by
      dsimp only [u,d,responseUndo]
      abel
    rw [he, orbit_fit_toEnergy_sub c (x n - y n), orbit_fit_toEnergy_sub c (x n)]
    exact normAmp_sub_le_add (hInputEnergy n).1 (hdE n)
  have hSmooth (n : ℕ) (m : ℕ) :=
    newton_energy_label c m (hu.input.valid n) (hu.input.weighted n (m+1))
  have hBound (m : ℕ) : ∃ K : ℝ, ∀ n, xNorm m (toEnergy c (u n)) ≤ K := by
    obtain ⟨K,_,hK⟩ := orbit_moment_bounds (orbit_bounded_input hu) (m+1)
    exact ⟨Real.sqrt c.hbar*K, fun n => (hSmooth n m).2.trans
      (mul_le_mul_of_nonneg_left (hK n) (Real.sqrt_nonneg _))⟩
  intro m
  have hLimit := xNorm_tendsto_zero_of_normAmp (fun n j => (hSmooth n j).1) hBound hZero m
  simpa only [u, orbit_fit_toEnergy_sub] using hLimit

end QG.Scalar.Dynamics.Einstein
