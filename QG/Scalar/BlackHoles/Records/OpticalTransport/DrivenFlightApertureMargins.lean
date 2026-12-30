import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightApertureMargins
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightSlowDiagonal

/-! Uniform optical collars for the constructed driven route at bounded initial mass. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open Canonical.BH.Driven (Refinement)
open private relaySlotWidth from QG.Scalar.BlackHoles.Records.OpticalTransport.RelayChronology

/-- For fixed mesh, delay and macroscopic mass bound, all three apertures
keep a fixed spatial margin on every scheduled port of the actual route. -/
theorem eventually_drivenFlight_aperture_margins (d : Mesh) (U : Refinement) (B : ℝ) :
    ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (optics : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR optics
        ∀ (u : t.Port) (q z : ℝ),
          let center := Lw d R + (q - portTime t u)
          let position := L.slit.G (L.m q) z
          (q ∈ Icc (relayLaunchFirst t u) (portTime t u) →
            z ∉ openingDistanceWindow d R 1 → Lw d R / 40 ≤ |position - center|) ∧
          (q ∈ Icc (relayReadFirst L u) (L.recv u) →
            z ∉ openingDistanceWindow d R 4 → Lw d R / 40 ≤ |position - center|) ∧
          (q ∈ Icc (relayLaunchFirst t u) (L.recv u) →
            z ∉ apertureSpatialWindow d R → Lw d R / 3 ≤ |position - center|) := by
  obtain ⟨K, hK⟩ := drivenAperture_flow_distortion
  let c := (2 * Real.log 6) * B * (∫ s, ‖deriv U.delayDensity s‖)
  have hsmall := (tendsto_rpow_neg_atTop (by norm_num : 0 < (3 / 2 : ℝ))).const_mul c
  rw [mul_zero] at hsmall
  have hdist := (tendsto_rpow_neg_atTop d.positive.2.2.1.1).const_mul ((K : ℝ) * B)
  rw [mul_zero] at hdist
  filter_upwards [eventually_flight_tick_le d, hsmall.eventually_lt_const zero_lt_one,
    hdist.eventually_lt_const (Real.log_pos (by norm_num : 1 < (2 : ℝ)))] with R htick hs hd
  intro F s₀ t hR hgap optics hmass
  let L := drivenRoute t U hR optics
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hm (q : ℝ) : 0 ≤ L.m q := ((delayedEnergy_law t U hR).2.2 q).1
  have hM (q : ℝ) : L.m q ≤ B * R := (((delayedEnergy_law t U hR).2.2 q).2).trans hmass
  have hratio : R / Lw d R = R ^ (-d.ζ) := by
    calc
      R / Lw d R = R ^ (1 : ℝ) / R ^ (1 + d.ζ) := by rw [Real.rpow_one, Lw]
      _ = R ^ (-d.ζ) := by rw [← Real.rpow_sub hR]; ring_nf
  have hflow (q z w : ℝ) : dist z w ≤ 2 * dist (L.slit.G (L.m q) z) (L.slit.G (L.m q) w) := by
    have hg := (hK d hR hgap (L.m q) z w).2
    have hcoef : (K : ℝ) * (|L.m q| / Lw d R) ≤ Real.log 2 := by
      rw [abs_of_nonneg (hm q)]
      calc
        _ ≤ (K : ℝ) * ((B * R) / Lw d R) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hM q) hL.le) K.coe_nonneg
        _ = (K : ℝ) * B * R ^ (-d.ζ) := by rw [← hratio]; ring
        _ ≤ _ := hd.le
    refine hg.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    simpa only [Real.exp_log (by norm_num : 0 < (2 : ℝ))] using Real.exp_le_exp.mpr hcoef
  have hsmall' : (2 * Real.log 6) *
      (massLevel d R s₀ * ((∫ s, ‖deriv U.delayDensity s‖) / R ^ (5/2 : ℝ))) ≤ 1 := by
    have hnon : 0 ≤ (∫ s, ‖deriv U.delayDensity s‖) := integral_nonneg fun _ => norm_nonneg _
    have hpow : R / R ^ (5 / 2 : ℝ) = R ^ (-(3 / 2) : ℝ) := by
      calc
        R / R ^ (5 / 2 : ℝ) = R ^ (1 : ℝ) / R ^ (5 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hR]; norm_num
    calc
      _ ≤ (2 * Real.log 6) *
          ((B * R) * ((∫ s, ‖deriv U.delayDensity s‖) / R ^ (5/2 : ℝ))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hmass (div_nonneg hnon (Real.rpow_nonneg hR.le _)))
          (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
      _ = c * R ^ (-(3 / 2) : ℝ) := by rw [← hpow]; dsimp only [c]; ring
      _ ≤ 1 := hs.le
  have hslow := relay_retiming_deriv_bound_scaled L hR hm
    ((U.delayUnit.1 1).differentiable one_ne_zero) rfl hsmall'
  dsimp only
  intro u q z
  have ha := flight_opening_flow_margin L hR (htick.2 t) hslow hflow u q z
  exact ⟨ha.1, ha.2, fun hq hz => flight_belt_flow_margin L hR hm (htick.2 t) u hq hz⟩

end QG.Scalar.Records
