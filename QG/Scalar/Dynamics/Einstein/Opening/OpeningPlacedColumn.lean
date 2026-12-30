import QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayTests
import QG.Scalar.Dynamics.Einstein.Opening.OpeningArcRotation
import QG.Scalar.Dynamics.Einstein.Opening.OpeningEnergyPowers
import QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalGraph
import QG.Scalar.Dynamics.Einstein.Opening.OpeningJointBand
import QG.Scalar.Dynamics.Einstein.Opening.OpeningNarrowColumn
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadMeeting

/-! Finite-count opening placements and their approximations in the incident frame. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral Radiation QG.Scalar.Laboratory
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open Scattering.RadialRegistration (base)
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement
open private outer_energy_multiplier_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterCountGuards
open private narrowSquare_borel narrowSquare_norm_le_projection wideSupport_measurable
  from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- Each placement of the actual cut has the same finite count ceiling and
is within four inverse eighth powers of a displaced joint core column. -/
theorem opening_placed_column (c : Constants) (s : Schedule)
    (hSchedule : ∀ j ≥ s.floor, s.χ j = fun t => normalizedScheduleGate (t / r j))
    {W : Windows} {L b : ℕ → ℝ} {f : ℕ → Amp} {j : ℕ → ℕ} {ρ J : ℝ}
    (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n) (hb : Tendsto b atTop (𝓝 0))
    (hρ : 0 < ρ) (hr : ∀ n, openingRadius W ρ (L n) < b n)
    (hm : ∀ᶠ n in atTop, L n*(b n)^2/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*(L n*(b n)^2))
    (hx : MiddleInput b f)
    (hBand : ∀ᶠ n in atTop, OpeningBand c W J (L n) (L n*(b n)^2) (f n))
    {v : ℕ → completedHilbert.E} (hv : JointColumn (completedSectors.jointEnergy c.hbar 1) L v)
    (t : Bool) :
    let Jc := completedSectors.jointEnergy c.hbar 1
    let U (n : ℕ) := (completedSectors.displacement (L n • f n)).trans
      (completedSectors.scaling (L n))
    let w (n : ℕ) := newtonColourInput c (L n) (f n) (v n)
    let E := (completedSectors.fock c.hbar).energy
    let M (n : ℕ) := E.bounded (fun e => narrow c s (j n) e * narrow c s (j n) e)
    ∃ z : ℕ → movingEnergyCore Jc, JointColumn Jc L (fun n => (z n).1) ∧
      ∀ᶠ n in atTop,
        let x := if t then M n (w n) else w n
        finiteCount (base c) ⌈(L n)^4⌉₊ x ∧ ‖x - U n (z n).1‖ ≤ 4*((L n)^8)⁻¹ := by
  intro Jc U w E M
  have hJc : Jc.nonnegative := completedSectors.joint_nonnegative c.quantum zero_le_one
  obtain ⟨u, hu, hCore⟩ := broad_column_core hJc hL hv
  have hPower (n k : ℕ) : (L n)^(-(k : ℝ)) = ((L n)^k)⁻¹ := by
    rw [Real.rpow_neg (hp n).le, Real.rpow_natCast]
  have cut : ∀ᶠ n in atTop, finiteCount (base c) ⌈(L n)^4⌉₊ (w n) ∧
      ‖w n - U n (u n).1‖ ≤ 3*((L n)^8)⁻¹ := by
    filter_upwards [hBand, (hv.opening_band hJc hL).2,
      hL.eventually (opening_colour_input (c := c)), hCore 8 (by norm_num)] with n hn hJoint hInput hNear
    obtain ⟨_, _, _, hvGraph, _, _, _⟩ := hJoint
    have h17 := newton_ray_weight hn.valid hn.weighted hn.size (m := 17) (by decide)
    obtain ⟨_, hwCount, _, hwErr, _⟩ :=
      hInput hn.valid hn.weighted hn.energy hn.lower h17 hvGraph
    have huErr : ‖U n (v n) - U n (u n).1‖ ≤ ((L n)^8)⁻¹ := by
      rw [← map_sub, (U n).norm_map, ← hPower n 8]
      exact hNear
    have hwErr' : ‖w n - U n (v n)‖ ≤ 2*((L n)^8)⁻¹ := by
      rw [norm_sub_rev]
      exact hwErr
    refine ⟨hwCount, (norm_sub_le_norm_sub_add_norm_sub _ (U n (v n)) _).trans ?_⟩
    exact (add_le_add hwErr' huErr).trans_eq (by ring)
  cases t
  · refine ⟨u, hu, ?_⟩
    filter_upwards [cut] with n hn
    exact ⟨hn.1, hn.2.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))⟩
  · obtain ⟨hd, hScale⟩ := opening_meeting_scale W hL hb hρ hr
    have hj := (broad_meeting_radii hL hd zero_lt_one
      (hScale.mono fun _ hn => by simpa only [one_mul] using hn.2) hm).1
    have hRatio : subpower atTop L (fun n => L n / (c.mass * r (j n))) 0 := by
      let R (n : ℕ) := openingRadius W ρ (L n)
      have hR := opening_radius_slow W hρ hL
      have hRate := closing_pair_subpower_mul hL (response_constant_cost hL 8)
        (closing_pair_subpower_mul hL hR hR)
      intro ε hε
      filter_upwards [hm, hRate ε hε] with n hn hBound
      have hR₀ : 0 < R n := opening_radius_pos W hρ (L n)
      have hb₀ := hR₀.trans (hr n)
      have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
      have hRadius : 0 < r (j n) := pow_pos (by norm_num) _
      change |8 * ((R n)⁻¹ * (R n)⁻¹)| ≤ L n ^ (0 + ε) at hBound
      rw [abs_of_pos (div_pos (hp n) (mul_pos hMass hRadius))]
      calc
        _ ≤ L n / (L n*(b n)^2/8) :=
          div_le_div_of_nonneg_left (hp n).le
            (div_pos (mul_pos (hp n) (pow_pos hb₀ 2)) (by norm_num)) hn.1
        _ = 8 * ((b n)⁻¹)^2 := by field_simp [(hp n).ne', hb₀.ne']
        _ ≤ 8 * ((R n)⁻¹ * (R n)⁻¹) := by
          rw [← pow_two]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.mpr hb₀).le
            (inv_anti₀ hR₀ (hr n).le) 2) (by norm_num)
        _ ≤ _ := (le_abs_self _).trans hBound
    obtain ⟨a, K, hK, hGraph⟩ := opening_energy_powers c hL hx hb
    have hApprox : BroadApproxColumn Jc L (fun n => (U n).symm (M n (U n (u n).1))) :=
      opening_narrow_column c s hSchedule hj hL hRatio U a K hK hGraph u hu
    obtain ⟨y, hy, hyErr⟩ := hApprox 9 (by norm_num)
    obtain ⟨z, hz, hzErr⟩ := broad_column_core hJc hL hy
    refine ⟨z, hz, ?_⟩
    filter_upwards [cut, hyErr, hzErr 9 (by norm_num), hL.eventually_ge_atTop (2 : ℝ)]
      with n hn hyNear hzNear hL₂
    have hPlacedCount : finiteCount (base c) ⌈(L n)^4⌉₊ (M n (w n)) :=
      outer_energy_multiplier_finiteCount (x := base c) (narrowSquare_borel c s (j n)) hn.1
    have hContract (q : completedHilbert.E) : ‖M n q‖ ≤ ‖q‖ :=
      (narrowSquare_norm_le_projection c s (j n) q).trans
        ((fromSpectral E).contract (wideSupport_measurable c (j n)) q)
    have hCutErr : ‖M n (w n) - M n (U n (u n).1)‖ ≤ 3*((L n)^8)⁻¹ := by
      rw [← map_sub]
      exact (hContract _).trans hn.2
    have hCoreErr : ‖M n (U n (u n).1) - U n (z n).1‖ ≤ ((L n)^8)⁻¹ := by
      rw [← (U n).symm.norm_map (_ - _), map_sub, (U n).symm_apply_apply]
      calc
        _ ≤ ‖(U n).symm (M n (U n (u n).1)) - y n‖ + ‖y n - (z n).1‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (L n)^(-(9:ℝ)) + (L n)^(-(9:ℝ)) := add_le_add hyNear hzNear
        _ = 2*((L n)^9)⁻¹ := by
          have hNine : L n ^ (-(9 : ℝ)) = ((L n)^9)⁻¹ := by
            simpa only [Nat.cast_ofNat] using hPower n 9
          rw [hNine, two_mul]
        _ ≤ L n*((L n)^9)⁻¹ := mul_le_mul_of_nonneg_right hL₂ (by positivity)
        _ = _ := by field_simp [(hp n).ne']
    refine ⟨hPlacedCount, (norm_sub_le_norm_sub_add_norm_sub _ (M n (U n (u n).1)) _).trans ?_⟩
    exact (add_le_add hCutErr hCoreErr).trans_eq (by ring)

end QG.Scalar.Dynamics.Einstein
