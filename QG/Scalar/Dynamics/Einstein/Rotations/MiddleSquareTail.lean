import QG.Scalar.Dynamics.Einstein.Opening.OpeningRadius
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerSquare
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadSquare

/-! The middle square-count tail at the installed radial stage. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields QG.Spectral Radiation
open Scattering.RadialRegistration (base)
open private pulse_square_cut from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerSquare
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

/-- The stage-dependent square-count threshold encloses the soft-label
center and leaves a rapid tail on the displaced laboratory column. -/
theorem middle_square_tail {c : Constants} (W : Canonical.RadialDelay.Windows)
    {A : ℝ} (hA : 0 ≤ A) {L R D : ℕ → ℝ} {y : ℕ → Amp} {v : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y) (h : BroadInputs (base c) L R D v)
    (hSmall : ∀ᶠ n in atTop, xNorm 1 (y n) ≤ A * openingRadius W 1 (L n))
    {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let J := (2*c.hbar*(A^2+1))/(1+(W.stage (L n^5):ℝ))
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      ‖((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors).P (Ici J) u‖ ≤ L n^(-p)*D n := by
  have hε : 0 < (3/80:ℝ) := by norm_num
  filter_upwards [hL.eventually_gt_atTop (0:ℝ), hy.smooth, hSmall,
    opening_radius_slow W zero_lt_one hL (3/80) hε,
    ((tendsto_rpow_atTop (by norm_num : 0 < (3/40:ℝ))).comp hL).eventually_ge_atTop c.hbar,
    h.square hL hy hp] with n hLn hSmooth hSmall hSlow hLarge hCut
  intro J u
  let s : ℝ := 1 + (W.stage (L n^5) : ℝ)
  have hs : 0 < s := by dsimp only [s]; positivity
  have hbar := c.quantum
  have hRadius := opening_radius_pos W zero_lt_one (L n)
  rw [abs_of_pos (inv_pos.mpr hRadius), zero_add] at hSlow
  have hStage : s ≤ (L n)^(3/40:ℝ) := calc
    _ = ((openingRadius W 1 (L n))⁻¹)^2 := by
      change s = ((1 / Real.sqrt s)⁻¹)^2
      rw [one_div, inv_inv, Real.sq_sqrt hs.le]
    _ ≤ ((L n)^(3/80:ℝ))^2 := pow_le_pow_left₀ (inv_nonneg.mpr hRadius.le) hSlow 2
    _ = _ := by rw [← Real.rpow_mul_natCast hLn.le]; norm_num
  have hThreshold : J/c.hbar^2 = 2*(A^2+1)/(c.hbar*s) := by
    change (2*c.hbar*(A^2+1)/s)/c.hbar^2 = _
    field_simp [hbar.ne', hs.ne']
  have hFloor : (L n)^(-3/20:ℝ) ≤ J/c.hbar^2 := by
    rw [hThreshold, le_div_iff₀ (mul_pos hbar hs)]
    calc
      _ ≤ (L n)^(-3/20:ℝ) * ((L n)^(3/40:ℝ) * (L n)^(3/40:ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hLarge hStage hs.le (Real.rpow_nonneg hLn.le _)) (Real.rpow_nonneg hLn.le _)
      _ = 1 := by rw [← Real.rpow_add hLn, ← Real.rpow_add hLn]; norm_num
      _ ≤ _ := by linarith only [sq_nonneg A]
  have hNormSquare : (xNorm 1 (y n))^2 ≤ A^2/s := calc
    _ ≤ (A * openingRadius W 1 (L n))^2 :=
      (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hA hRadius.le)).mpr hSmall
    _ = _ := by
      change (A * (1 / Real.sqrt s))^2 = _
      rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hs.le, div_eq_mul_inv]
  have hCenter : responseCoherentSquareCenter (toAmp c (y n)) ≤ (J/c.hbar^2)/2 := calc
    _ ≤ (xNorm 1 (y n))^2 / c.hbar := softLabel_squareCenter c (hSmooth.1 1)
    _ ≤ (A^2/s)/c.hbar := div_le_div_of_nonneg_right hNormSquare hbar.le
    _ = A^2/(c.hbar*s) := by rw [div_div, mul_comm s]
    _ ≤ (A^2+1)/(c.hbar*s) := div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg hbar.le hs.le)
    _ = _ := by rw [hThreshold]; ring
  obtain ⟨z, hz, hSupport⟩ := hCut hFloor hCenter
  let P := responseSquareCut completedSectors (J/c.hbar^2)
  have hZero : P z = 0 := by
    apply completedSectors.ext
    intro m
    filter_upwards [responseSquareObservable.spectral_event completedSectors (Ici (J/c.hbar^2))
      measurableSet_Ici m z, hSupport m, completedSectors.wave_smul m (0:ℂ) (0 : completedHilbert.E)]
      with k hEvent hSupport hWaveZero
    have hZero : completedSectors.wave m (0 : completedHilbert.E) k = 0 := by
      simpa only [zero_smul, Pi.zero_apply] using hWaveZero
    change completedSectors.wave m
      ((responseSquareObservable.spectral completedSectors).P (Ici (J/c.hbar^2)) z) k = _
    rw [hEvent, hZero]
    by_cases hk : responseSquareObservable.value m k ∈ Ici (J/c.hbar^2)
    · rw [ite_eq_left hk]
      by_contra hn
      exact (hSupport hn).not_ge hk
    · rw [ite_eq_right hk]
  rw [pulse_square_cut completedSectors c J u]
  change ‖P u‖ ≤ _
  have hContract : ‖P (u-z)‖ ≤ ‖u-z‖ :=
    response_projection_contract (x := base c) (responseSquareObservable.spectral completedSectors)
      measurableSet_Ici _
  rw [map_sub, hZero, sub_zero] at hContract
  exact hContract.trans hz

end QG.Scalar.Dynamics.Einstein
