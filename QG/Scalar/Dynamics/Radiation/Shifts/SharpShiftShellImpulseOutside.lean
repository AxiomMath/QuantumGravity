import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellImpulseProjection

/-! Outside truncation in the disjoint-annulus case and the exact
exterior-band energy retained on those same projected columns. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Spectral QG.Canonical.BodyPlacement

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

open private impulse_shell_projection_norm from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseShell

variable {c : Constants} {x : Realized c}

theorem shell_impulse_eventual_rpow_le {p q A B : ℝ} (h : p < q) (hB : 0 < B) :
    ∀ᶠ d : ℝ in atTop, A*d^p ≤ B*d^q := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr h)).eventually_ge_atTop (A/B)] with d hd hr
  calc
    _ ≤ (d^(q-p)*B)*d^p :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hB).mp hr) (Real.rpow_nonneg hd.le _)
    _ = _ := by rw [mul_comm (d^(q-p)) B, mul_assoc, ← Real.rpow_add hd, sub_add_cancel]

/-- Projection onto the prescribed outside cap has rapid norm error at
every order, uniformly in the scales and in the measurable missed band. -/
theorem shell_impulse_missed_tail (a : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {f : Amp} (hf : Annular f)
    {r R θ θ' δ N : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hBand : ∀ k, ¬ (r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0)
    (hθ : 0 < θ) (hθGap : θ < θ') (hδ : 0 < δ) (hN : 0 ≤ N) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop, ∀ {L t : ℝ}, 1 ≤ L → |t| ≤ 1 →
      L ≤ d^(1/δ) → 1+L*t^2 ≤ d^(1-2*θ') →
      ∀ (B : WhiteBasis) {I : Set ℝ} (hI : MeasurableSet I),
      (∀ k ∈ impulseAnnulus r R L, frequency c k ∉ I) →
      ∀ v : x.H.E, Supported x v (fun _ k _ => (responseBandSums c I k).1 ≤ d^(1-θ')) →
      ∀ sign : Bool,
        let E := impulseOutsideEnergy S c hI
        let U := a.W S B (dilate L ((L*t) • f))
        let w := (if sign then U else U.symm) v
        ‖w - E.P (Iic (c.mass*d^(1-θ))) w‖ ≤ K*d^(-N)*‖v‖ := by
  let p := 1-(θ+θ')/2
  let q := (p+(1-θ))/2
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hp : 1-θ' < p := by dsimp only [p]; linarith
  have hpq : p < q := by dsimp only [p, q]; linarith
  have hq : q < 1-θ := by dsimp only [p, q]; linarith
  have hShiftGap : 1-2*θ' < 1-θ' := by linarith
  obtain ⟨K, hK, hTail⟩ := shifted_impulse_band_missed a S hF hf hr hR hBand hpq hδ hN
    (K := 1) zero_le_one (M := 1) zero_le_one
  refine ⟨K, zero_le_one.trans hK, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    shell_impulse_eventual_rpow_le (A := 1) (B := c.mass) hShiftGap hm,
    shell_impulse_eventual_rpow_le (A := c.mass) (B := 1) hp zero_lt_one,
    shell_impulse_eventual_rpow_le (A := 1) (B := c.mass) hq hm] with d hd hShift hIn hOut
  simp only [one_mul] at hShift hIn hOut
  intro L t hL ht hLd hb B I hI hMiss v hv sign E U w
  obtain ⟨hFwd, hRev⟩ := hTail hL (b := t) (t := t) ht (by rw [one_mul]) hd hLd B hI hMiss
    (hb.trans hShift) hIn hv
  have hLeak : ‖E.P (Ioi (d^q)) w‖ ≤ K*d^(-N)*‖v‖ := by
    cases sign
    · exact hRev
    · exact hFwd
  rw [shell_impulse_projection_error E measurableSet_Iic, compl_Iic]
  exact (shell_impulse_projection_mono E measurableSet_Ioi measurableSet_Ioi
    (fun _ he => lt_of_le_of_lt hOut he) w).trans hLeak

/-- The first-band energy is unchanged by a missed impulse. Cutting only
the outside energy suffices to enclose the total energy in a fixed-factor
shell, independently of the relative scale of the impulse and shell. -/
theorem shell_impulse_missed_support (a : Shear c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (B : WhiteBasis) {r R L : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (hBand : ∀ k, ¬ (r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0)
    (t : ℝ) {I : Set ℝ} (hI : MeasurableSet I)
    (hMiss : ∀ k ∈ impulseAnnulus r R L, frequency c k ∉ I)
    {lo hi A A' : ℝ} (v : x.H.E)
    (hv : Supported x v (fun _ k _ =>
      Body.energy c k ∈ Icc lo hi ∧ (responseBandSums c I k).1 ≤ A)) (sign : Bool) :
    let E := impulseOutsideEnergy S c hI
    let U := a.W S B (dilate L ((L*t) • f))
    let w := (if sign then U else U.symm) v
    let y := E.P (Iic (c.mass*A')) w
    Supported x y (fun _ k _ =>
      Body.energy c k ∈ Icc (lo-A) (hi+A') ∧ (responseBandSums c I k).1 ≤ A') := by
  intro E U w y
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  let D := Icc (c.mass*(lo-A)) (c.mass*hi)
  let P := (impulseOutsideEnergy S c hI.compl).P D
  have hD : MeasurableSet D := measurableSet_Icc
  have hInside : Supported x v (fun _ k _ => c.mass*(responseBandSums c Iᶜ k).1 ∈ D) := by
    intro n
    refine (hv n).mono fun k hk σ hσ => ?_
    obtain ⟨hTot, hOut⟩ := hk σ hσ
    have hBalance := shell_impulse_energy_partition c I k
    have hPos := shell_impulse_band_nonneg c I k
    exact ⟨mul_le_mul_of_nonneg_left (by linarith [hTot.1]) hm.le,
      mul_le_mul_of_nonneg_left (by linarith [hTot.2]) hm.le⟩
  have hFix := (shell_impulse_mask_fixed S hF P _ v (shell_impulse_outside_mask S hF hI.compl hD v)).mpr hInside
  have hBoth := shell_impulse_inside_event a S B hr hR hL hf hBand t hI hMiss hD v
  change P (U v) = U (P v) ∧ P (U.symm v) = U.symm (P v) at hBoth
  rw [hFix] at hBoth
  have hFixW : P w = w := by
    cases sign
    · exact hBoth.2
    · exact hBoth.1
  have hInsideW := (shell_impulse_mask_fixed S hF P _ w
    (shell_impulse_outside_mask S hF hI.compl hD w)).mp hFixW
  have hKeep := shell_impulse_mask_support (E.P (Iic (c.mass*A'))) _ w
    (shell_impulse_outside_mask S hF hI measurableSet_Iic w) hInsideW
  intro n
  refine (hKeep n).mono fun k hk σ hσ => ?_
  obtain ⟨hIn, hOut⟩ := hk σ hσ
  have hBalance := shell_impulse_energy_partition c I k
  have hPos := shell_impulse_band_nonneg c I k
  have hLow := (mul_le_mul_iff_right₀ hm).mp (mem_Icc.mp hIn).1
  have hHigh := (mul_le_mul_iff_right₀ hm).mp (mem_Icc.mp hIn).2
  have hCap := (mul_le_mul_iff_right₀ hm).mp (mem_Iic.mp hOut)
  exact ⟨⟨by linarith, by linarith⟩, hCap⟩

end QG.Scalar.Dynamics.Radiation
