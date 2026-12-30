import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadSelectedMass
import QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels

/-! The selected Newton hit band retains mass at unit strength. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory (newtonHitBand)
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private selectedMiddle selected_band_geometry selected_middle_mass
  from QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadSelectedMass

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- A large broad entry retains power-sized amplitude in the selected physical Newton hit band. -/
theorem orbit_selected_mass {c : Constants} {W : Windows} {L : ℕ → ℝ}
    {x : ℕ → Amp} (h : BroadFrequencyLarge W L x) (hL : Tendsto L atTop atTop)
    (hx : BroadEntry c L (fun _ => 1) x) :
    ∀ᶠ n in atTop, ∀ j, L n^(99/100:ℝ)/8 ≤ c.mass*r j → c.mass*r j ≤ 8*L n →
      L n^(-1/16:ℝ) ≤ normAmp ((newtonHitBand c j).indicator (dilate (L n) (x n))) := by
  classical
  obtain ⟨M, _, hSize⟩ := (orbit_bounded_input hx).size 3
  have hPow : Tendsto (fun n => L n^5) atTop atTop :=
    (tendsto_pow_atTop (by decide : (5:ℕ) ≠ 0)).comp hL
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually (selected_band_geometry c),
    opening_radius_slow W zero_lt_one hL (1/100) (by norm_num),
    (W.unbounded.comp hPow).eventually_gt_atTop 0, h 4 (by norm_num), hSize,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp hL).eventually_ge_atTop M]
    with n hn hGeom hSlow hStage hLarge hSize hAbsorb
  intro j hj₀ hj₁
  let l := L n
  let t : ℝ := W.stage (L n^5)
  let U := newtonHitBand c j
  let V := (fun k : Space3 => l⁻¹ • k) ⁻¹' U
  let f := x n
  have hl : 1 ≤ l := hn
  have hp := zero_lt_one.trans_le hl
  have ht : 0 < t := by
    change 0 < W.stage (L n^5) at hStage
    change 0 < (W.stage (L n^5) : ℝ)
    exact_mod_cast hStage
  have htBound : t ≤ l^(1/50:ℝ) := by
    have hRadius := opening_radius_pos W zero_lt_one l
    rw [abs_of_pos (inv_pos.mpr hRadius), zero_add] at hSlow
    calc
      t ≤ 1+t := le_add_of_nonneg_left zero_le_one
      _ = ((openingRadius W 1 l)⁻¹)^2 := by
        change 1+t = ((1 / Real.sqrt (1+t))⁻¹)^2
        rw [one_div, inv_inv, Real.sq_sqrt (by positivity)]
      _ ≤ (l^(1/100:ℝ))^2 := pow_le_pow_left₀ (inv_nonneg.mpr hRadius.le) hSlow 2
      _ = _ := by rw [← Real.rpow_mul_natCast hp.le]; norm_num
  have hFrequency : 2*l^(-1/100:ℝ) ≤ normAmp (weightAmp (fun k => ‖k‖) f) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Real.sqrt_nonneg _)
    calc
      _ = 4*l^(-1/50:ℝ) := by rw [mul_pow, ← Real.rpow_mul_natCast hp.le]; norm_num
      _ ≤ 4*l^(-23/1600:ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hl (by norm_num)) (by norm_num)
      _ = 4*(l^(1/50:ℝ))^(-(23/32):ℝ) := by rw [← Real.rpow_mul hp.le]; norm_num
      _ ≤ 4*t^(-(23/32):ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ht htBound (by norm_num)) (by norm_num)
      _ ≤ _ := hLarge.le
  have hf := hx.input.valid n
  rw [mul_one] at hSize
  have hMiddle := selected_middle_mass hl hf (broad_frequency_valid hf (hx.input.weighted n 1)).1
    (hx.input.weighted n 3) (hSize.trans hAbsorb) hFrequency
  have hV : MeasurableSet V := by
    have hU : MeasurableSet U := measurableSet_Icc.preimage (by unfold frequency; fun_prop)
    exact hU.preimage (by fun_prop)
  have hA : MeasurableSet (selectedMiddle l) := measurableSet_Icc.preimage measurable_norm
  have hSub : selectedMiddle l ⊆ V := hGeom j hj₀ hj₁
  have hNorm : normAmp ((selectedMiddle l).indicator f) ≤ normAmp (V.indicator f) := by
    apply normAmp_le_of_component_le (amplitude_indicator hf hA) (amplitude_indicator hf hV)
    intro k i
    by_cases hk : k ∈ selectedMiddle l
    · rw [indicator_of_mem hk, indicator_of_mem (hSub hk)]
    · rw [indicator_of_notMem hk, Pi.zero_apply, norm_zero]
      exact norm_nonneg _
  have hMem (k : Space3) : l • k ∈ V ↔ k ∈ U := by
    change l⁻¹ • (l • k) ∈ U ↔ k ∈ U
    rw [smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  have hDilation : U.indicator (dilate l f) = dilate l (V.indicator f) := by
    funext k i
    by_cases hk : k ∈ U
    · rw [indicator_of_mem hk, dilate, dilate, indicator_of_mem ((hMem k).mpr hk)]
    · rw [indicator_of_notMem hk, dilate, indicator_of_notMem (mt (hMem k).mp hk)]
      simp
  change l^(-1/16:ℝ) ≤ normAmp (U.indicator (dilate l f))
  rw [hDilation, normAmp, dilate_pair hp, ← normAmp]
  exact hMiddle.trans hNorm

end QG.Scalar.Dynamics.Einstein
