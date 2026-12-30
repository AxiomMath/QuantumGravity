import QG.Scalar.Fields.Newton.Cubic.NewtonCubicDrift
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicGain
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicColumns

/-! Label admissibility and bounded frequency support for the Newton arc velocity. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering QG.Scalar.Dynamics.Radiation
open QG.Scalar.Integration.RegisteredSplitting (ramp profile_edges)
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private amplitude_sum from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {N : ℕ} {c : Constants} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)

private theorem velocity_ae_zero {L : ℝ} (hL : 1 ≤ L) {i : ℕ} {z : Bool}
    (hi : newtonProfileRegion w z L i) {f : Amp} (hf : Amplitude f) :
    ∀ᵐ k ∂volume, 6 < ‖k‖ → newtonCubicVelocity C w i hL hf k = 0 := by
  let R := idealColourCutRadius w i
  have hL₀ := zero_lt_one.trans_le hL
  have hJ : 1 ≤ w.J i := (by norm_num : (1 : ℝ) ≤ 3).trans (w.stage i).1
  have hCut : L ≤ R := (le_mul_of_one_le_right hL₀.le (one_le_pow₀ hJ)).trans hi.2.1
  have hR := hL₀.trans_le hCut
  have hUpper : L * (6 / R) ≤ 6 := calc
    _ ≤ R * (6 / R) := mul_le_mul_of_nonneg_right hCut (by positivity)
    _ = 6 := by field_simp
  let hX := dilate_valid hL₀ (line_valid hf L)
  have hLocal := (idealColourVelocity_shell_local C (ramp c) (QG.Scalar.Integration.RegisteredSplitting.profile c)
    (profile_edges c).1 (profile_edges c).2 w completedSectors i (newtonCubicContact C w i)
    (newton_cubic_contacts C w i) hX).1
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
    (inv_ne_zero hL₀.ne')).ae hLocal] with k hk hLarge
  have hOut : L⁻¹ • k ∉ idealColourLocalRegion w i := by
    intro hIn
    have hInUpper : ‖L⁻¹ • k‖ ≤ 6 / R :=
      (show ‖L⁻¹ • k‖ ∈ Set.Icc _ (6 / R) from hIn).2
    have hScale : ‖k‖ = L * ‖L⁻¹ • k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL₀.le),
        ← mul_assoc, mul_inv_cancel₀ hL₀.ne', one_mul]
    exact (not_le_of_gt hLarge) (hScale.le.trans
      ((mul_le_mul_of_nonneg_left hInUpper hL₀.le).trans hUpper))
  have hZero : idealColourVelocity completedSectors c (newtonCubicBlock C w i) hX (L⁻¹ • k) = 0 :=
    hk hOut
  funext l
  change _ * idealColourVelocity completedSectors c (newtonCubicBlock C w i) hX (L⁻¹ • k) l = 0
  rw [hZero, Pi.zero_apply, mul_zero]

/-- Each active shell direction has every label weight and vanishes
beyond the common bound from the cubic annulus and the meeting charge cut. -/
theorem newton_arc_drift_support (δ : ℝ) (j : ℕ) {L : ℝ} (hL : 1 ≤ L) {i : ℕ} {z : Bool}
    (hi : newtonProfileRegion w z L i) {f : Amp} (hf : Amplitude f)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) f)) :
    let d := newtonCubicDrift C w δ j i hL hf
    Amplitude d ∧ (∀ m, Amplitude (weightAmp (labelWeight m) d)) ∧
      ∀ᵐ k ∂volume, max 6 (L * (Real.sqrt (r j))⁻¹ / c.length) < ‖k‖ → d k = 0 := by
  intro d
  let t := (w.J i)^32 / r (w.d+i)
  let ψ := newtonColourAffineFactor δ (w.J i)
  let x := newtonProfileCentre c L (r j) t f
  let a := Complex.I • weightAmp (newtonChargeWeight c L (r j) t) f
  let g := newtonCubicVelocity C w i hL hf
  let α := newtonCubicScalar C w i L f / L^2
  let b := -(L*(2*ψ x*α*deriv ψ x))/c.hbar
  have hDirection : d = b • a + (ψ x)^2 • g := rfl
  have hRadius : 0 < r (w.d+i) := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have ht : |L*t| ≤ 1 := by
    dsimp only [t]
    rw [← mul_div_assoc, abs_of_nonneg (div_nonneg
      (mul_nonneg (zero_le_one.trans hL) (by positivity)) hRadius.le), div_le_one hRadius]
    exact hi.2.1
  obtain ⟨ha, haW⟩ := newton_cubic_charge_label (c := c) (B := r j) ht hf hw
  obtain ⟨_, _, hVelocity⟩ := newton_cubic_linear_core C w
  obtain ⟨hg, hgW, _⟩ := hVelocity hL hi hf (hw 0)
  rw [hDirection]
  refine ⟨amplitude_add (line_valid ha b) (line_valid hg ((ψ x)^2)), ?_, ?_⟩
  · intro m
    simp only [weighted_amp_add, weightAmp_real_smul]
    exact amplitude_add (line_valid (haW m).1 b) (line_valid (hgW m).1 ((ψ x)^2))
  · have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
    filter_upwards [velocity_ae_zero C w hL hi hf] with k hk hLarge
    have hAbove : L * (Real.sqrt (r j))⁻¹ < frequency c k := by
      rw [frequency, mul_comm c.length]
      exact (div_lt_iff₀ hLength).mp ((le_max_right _ _).trans_lt hLarge)
    have hCharge : newtonChargeWeight c L (r j) t k = 0 := ite_eq_right (not_le_of_gt hAbove)
    have haZero : a k = 0 := by simp [a, weightAmp, hCharge]
    have hgZero : g k = 0 := hk ((le_max_left _ _).trans_lt hLarge)
    simp only [Pi.add_apply, Pi.smul_apply, haZero, hgZero, smul_zero, add_zero]

/-- The actual finite Newton speed is an amplitude with every label weight,
uniformly supported in a bounded frequency ball for the chosen meeting. -/
theorem newton_arc_support (δ : ℝ) (j : ℕ) (s : Finset ℕ) {L : ℝ} (hL : 1 ≤ L) {z : Bool}
    (hs : ∀ i ∈ s, newtonProfileRegion w z L i) :
    ∃ B > (0 : ℝ), ∀ {f : Amp} (hf : Amplitude f),
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      let g := newtonCubicSpeed C w δ j s hL hf
      Amplitude g ∧ (∀ m, Amplitude (weightAmp (labelWeight m) g)) ∧
        ∀ᵐ k ∂volume, B < ‖k‖ → g k = 0 := by
  refine ⟨max 6 (L * (Real.sqrt (r j))⁻¹ / c.length),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro f hf hw g
  let d (i : ℕ) := newtonCubicDrift C w δ j i hL hf
  have hDrift (i : ℕ) (hi : i ∈ s) := newton_arc_drift_support C w δ j hL (hs i hi) hf hw
  refine ⟨amplitude_sum d s (fun i hi => (hDrift i hi).1), ?_, ?_⟩
  · intro m
    have hWeight : weightAmp (labelWeight m) g = ∑ i ∈ s, weightAmp (labelWeight m) (d i) := by
      change weightAmp (labelWeight m) (∑ i ∈ s, d i) = _
      funext k
      simp only [weightAmp, Finset.sum_apply, Finset.smul_sum]
    rw [hWeight]
    exact amplitude_sum _ s (fun i hi => (hDrift i hi).2.1 m)
  · filter_upwards [(Finset.eventually_all s).mpr fun i hi => (hDrift i hi).2.2] with k hk hLarge
    change (∑ i ∈ s, d i) k = 0
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero (fun i hi => hk i hi hLarge)

end QG.Scalar.Fields
