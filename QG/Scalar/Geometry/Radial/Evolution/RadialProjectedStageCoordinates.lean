import QG.Scalar.Geometry.Radial.Mesh.RadialFittedSymbolBound
import QG.Scalar.Geometry.Radial.Evolution.RadialQuantifiedWidth
import QG.Scalar.Geometry.Normalization.Difference
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuity of the actual recentered projected orbit in the weighted
free Fourier coordinates. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Canonical QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule units)
open QG.Canonical.BH.RegularFlow (coordinates)
open Dirichlet (x_sub coordinates_sub)

open private amplitude_translated scalar_L2_eq_dist scalar_translate_family_continuous
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private scalar_translate_project_sum from QG.Scalar.Geometry.Radial.Mesh.RadialFittedSymbolBound
open private ampLp_sum_of_valid from QG.Scalar.Geometry.Normalization.Difference
open private stage_cutoff_nonnegative from QG.Scalar.Geometry.Radial.Mesh.RadialProbeProfiles
open private dilatedEnergy_sub from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private translate_zero_amp from QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 2048

private theorem projected_scalar_ampLp_continuous {s : Schedule} {j : ℕ} (S : Stage s j)
    {z : Amp} (hz : Amplitude z) : Continuous (fun y => ampLp (scalar (S.project (DS.translate y z)))) := by
  let R (i : Fin S.modes.d) (y : Space3) := ∑ k, S.mesh i k * pairAmp (S.modes.b k) (DS.translate y z)
  have hR (i : Fin S.modes.d) : Continuous (R i) :=
    continuous_finsetSum _ fun k _ => (pair_translate_continuous (S.modes.valid k) hz).const_mul _
  have hEq (y : Space3) : scalar (S.project (DS.translate y z)) =
      ∑ i : Fin S.modes.d, R i y • scalar (S.modes.b i) := by
    have he := scalar_translate_project_sum S (DS.translate y z) 0
    simpa only [R, translate_zero_amp] using he
  simp_rw [hEq]
  have he (y : Space3) : ampLp (∑ i : Fin S.modes.d, R i y • scalar (S.modes.b i)) =
      ∑ i : Fin S.modes.d, R i y • ampLp (scalar (S.modes.b i)) := by
    rw [ampLp_sum_of_valid _ _ fun i => amplitude_smul _ (amplitude_scalar_part (S.modes.valid i))]
    exact Finset.sum_congr rfl fun i _ => ampLp_smul _ (amplitude_scalar_part (S.modes.valid i))
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ => (hR i).smul continuous_const

private theorem continuous_integral_supported_family
    {T E : Type*} [TopologicalSpace T] [FirstCountableTopology T] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {f : T → Space3 → E} (hf : Continuous (Function.uncurry f)) {H C : ℝ}
    (hs : ∀ t, Function.support (f t) ⊆ closedBall (0 : Space3) H)
    (hC : ∀ t x, ‖f t x‖ ≤ C) : Continuous (fun t => ∫ x, f t x) := by
  let K := closedBall (0 : Space3) H
  let bound : Space3 → ℝ := K.indicator (fun _ => C)
  have hBound : Integrable bound :=
    ((integrableOn_const (C := C) measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall)
  apply continuous_iff_continuousAt.mpr
  intro t
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hBound ?_
  · exact .of_forall fun u => (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact .of_forall fun u => .of_forall fun x => by
      by_cases hx : x ∈ K
      · simpa only [bound, indicator_of_mem hx] using hC u x
      · have he : f u x = 0 := by
          by_contra hn
          exact hx (hs u hn)
        simp [bound, hx, he]
  · exact .of_forall fun x => (hf.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto

private theorem projected_centre_continuous {s : Schedule} {j : ℕ} (S : Stage s j)
    {z : Amp} (hz : Amplitude z) (hValid : S.valid)
    (hProj : ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
      S.project (DS.translate y z) ∈ S.tube) :
    let w (y : Space3) := S.project (DS.translate y z)
    let U := {y : Space3 | S.edge < probePower S.probe (w y)}
    Continuous (fun y : U => centre S.probe S.cutoff (w y)) := by
  dsimp only
  let w (y : Space3) := S.project (DS.translate y z)
  let U := {y : Space3 | S.edge < probePower S.probe (w y)}
  let W (y : U) := weight S.probe S.cutoff (w y)
  have hAmp (y : Space3) := stage_project_amplitude S (DS.translate y z)
  have hProjCont := projected_scalar_ampLp_continuous S hz
  have hTranslated := scalar_translate_family_continuous hAmp hProjCont
  have hTrans (v : U × Space3) : Amplitude (DS.translate v.2 (w v.1)) :=
    amplitude_translated (hAmp v.1) _
  have hScalar (i : Fin S.count) (v : U × Space3) :
      pairAmp (S.probe i) (scalar (DS.translate v.2 (w v.1))) =
        ⟪ampLp (S.probe i), ampLp (scalar (DS.translate v.2 (w v.1)))⟫_ℂ :=
    (ampLp_inner (S.probes i).1.1 (amplitude_scalar_part (hTrans v))).symm
  have hC : Continuous (Function.uncurry W) := by
    change Continuous (fun v : U × Space3 => S.cutoff (probePower S.probe (DS.translate v.2 (w v.1))))
    apply (S.cutoffStep.2.1 0).continuous.comp
    simp only [probePower, hScalar]
    exact continuous_finsetSum _ fun i _ =>
      (continuous_const.inner (hTranslated.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))).norm.pow 2
  obtain ⟨_, _, hLower, H, hH, hLaw⟩ := hValid
  have hs (y : U) : Function.support (W y) ⊆ closedBall (0 : Space3) H :=
    (hLaw (w y) (hProj y y.prop)).1
  have hNorm (y : U) (x : Space3) : ‖W y x‖ ≤ 1 := by
    let A := probePower S.probe (DS.translate x (w y))
    change |S.cutoff A| ≤ 1
    rw [abs_of_nonneg (stage_cutoff_nonnegative S A)]
    have hh := S.cutoffStep.2.2.1 (le_max_left A (2 * S.edge))
    rwa [S.cutoffStep.2.2.2.2 _ (le_max_right A (2 * S.edge))] at hh
  have hD := continuous_integral_supported_family hC hs hNorm
  have hVec : Continuous (Function.uncurry (fun (y : U) (x : Space3) => W y x • x)) :=
    hC.smul continuous_snd
  have hvSupport (y : U) : Function.support (fun x => W y x • x) ⊆ closedBall (0 : Space3) H :=
    fun x hx => hs y (fun he => hx (by simp only [he, zero_smul]))
  have hVecNorm (y : U) (x : Space3) : ‖W y x • x‖ ≤ H := by
    by_cases hx : x ∈ closedBall (0 : Space3) H
    · rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (hNorm y x) (norm_nonneg _)).trans
        (by simpa only [one_mul, mem_closedBall, dist_zero_right] using hx)
    · have hw : W y x = 0 := by
        by_contra he
        exact hx (hs y he)
      simp [hw, hH.le]
  have hN := continuous_integral_supported_family hVec hvSupport hVecNorm
  exact ((hD.inv₀ fun y => (hLower.trans_le (hLaw (w y) (hProj y y.prop)).2.2.2.1).ne').neg).smul hN

private theorem inverse_dilated_coordinates_dist_le {L : ℝ} (hL : L ∈ Icc (1 / 4 : ℝ) 4)
    {m : ℕ} {e f : Amp} (he : X m e) (hf : X m f) :
    dist (coordinates m (dilatedEnergy L e)) (coordinates m (dilatedEnergy L f)) ≤
      2 * 4 ^ m * xNorm m (e - f) := by
  have hE := (dilatedEnergy_X_active hL he).1
  have hF := (dilatedEnergy_X_active hL hf).1
  obtain ⟨hDiff, hNorm⟩ := dilatedEnergy_X_active hL (x_sub he hf)
  rw [dist_eq_norm, ← coordinates_sub hE hF, ← dilatedEnergy_sub]
  exact (coordinates_norm_le_xNorm hDiff).trans hNorm

set_option maxHeartbeats 1800000 in
/-- The physical inverse-dilated free coordinates of a valid fixed
stage vary continuously on the stage's actual active projected orbit. -/
theorem stage_projected_radial_coordinates_continuous {s : Schedule} {j : ℕ} (S : Stage s j)
    (hb : 1 ≤ s.band j) {L : ℝ} (hL : L ∈ Icc (1 / 4 : ℝ) 4)
    {z : Amp} (hz : Amplitude z) (hValid : S.valid)
    (hProj : ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
      S.project (DS.translate y z) ∈ S.tube)
    (m : ℕ) :
    let w (y : Space3) := S.project (DS.translate y z)
    let U := {y : Space3 | S.edge < probePower S.probe (w y)}
    Continuous (fun y : U =>
      coordinates m (dilatedEnergy L⁻¹ (toEnergy units (S.radialData (w y))))) := by
  dsimp only
  let w (y : Space3) := S.project (DS.translate y z)
  let U := {y : Space3 | S.edge < probePower S.probe (w y)}
  let c (y : U) := centre S.probe S.cutoff (w y)
  let T (y : U) := DS.translate (-c y) (w y)
  let F (y : U) := ampLp (scalar (T y))
  let E (y : U) := toEnergy units (S.radialData (w y))
  have hAmp (y : Space3) := stage_project_amplitude S (DS.translate y z)
  have hES (y : U) : SmoothEnergy (E y) := stage_radialData_smoothEnergy S (hAmp y)
  have hc : Continuous c := projected_centre_continuous S hz hValid hProj
  have hTrans := scalar_translate_family_continuous (f := w) hAmp
    (projected_scalar_ampLp_continuous S hz)
  have hMap : Continuous (fun y : U => ((y : Space3), -c y)) :=
    continuous_subtype_val.prodMk hc.neg
  have hF := hTrans.comp hMap
  change Continuous F at hF
  have hLp : 0 < L := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hL.1
  have hLi : L⁻¹ ∈ Icc (1 / 4 : ℝ) 4 := by
    constructor
    · rw [← one_div, le_div_iff₀ hLp]
      linarith only [hL.2]
    · rw [← one_div, div_le_iff₀ hLp]
      linarith only [hL.1]
  let C := 2 * 4 ^ m * (2 ^ m * Real.sqrt units.hbar * s.band j ^ (m + 1))
  have hB (y v : U) : dist (coordinates m (dilatedEnergy L⁻¹ (E y)))
      (coordinates m (dilatedEnergy L⁻¹ (E v))) ≤ C * dist (F y) (F v) := by
    have hDist : dist (F y) (F v) = lpNorm (fun k => T y k sc - T v k sc) 2 volume :=
      scalar_L2_eq_dist (amplitude_translated (hAmp y) _) (amplitude_translated (hAmp v) _)
    have hE : xNorm m (E y - E v) ≤
        (2 ^ m * Real.sqrt units.hbar * s.band j ^ (m + 1)) * dist (F y) (F v) := by
      rw [hDist]
      exact stage_radialData_power_bound S m hb _ _ (hAmp y) (hAmp v)
    calc
      _ ≤ 2 * 4 ^ m * xNorm m (E y - E v) :=
        inverse_dilated_coordinates_dist_le hLi (hES y m) (hES v m)
      _ ≤ 2 * 4 ^ m * ((2 ^ m * Real.sqrt units.hbar * s.band j ^ (m + 1)) * dist (F y) (F v)) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  let G (y : U) := coordinates m (dilatedEnergy L⁻¹ (E y))
  change Continuous G
  apply continuous_iff_continuousAt.mpr
  intro y
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := tendsto_iff_dist_tendsto_zero.mp (hF.continuousAt (x := y)).tendsto
  have hC : Tendsto (fun v : U => C * dist (F v) (F y)) (𝓝 y) (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul C
  exact squeeze_zero (fun _ : U => dist_nonneg) (fun v => hB v y) hC

end QG.Scalar.Geometry
