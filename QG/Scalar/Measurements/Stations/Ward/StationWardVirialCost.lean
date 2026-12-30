import QG.Scalar.Measurements.Stations.Ward.StationWardWindowCost
import QG.Scalar.Measurements.Stations.Ward.StationWardVirial

/-! The integrated cost of the weighted station virial current. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

private theorem stationWardVirialCost_slices {S : Set (ℝ × ℝ)} {Y : ℝ × ℝ → ℝ}
    (hY : ∀ p ∈ S, ContDiffAt ℝ 1 Y p) :
    ContinuousOn (angularSliceDeriv Y) S ∧ ContinuousOn (radialSliceDeriv Y) S := by
  have hD : ContinuousOn (fderiv ℝ Y) S := fun p hp =>
    ((hY p hp).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  exact ⟨(hD.clm_apply continuousOn_const).congr
    (fun p hp => angularSliceDeriv_eq (hY p hp).differentiableAt_one),
    (hD.clm_apply continuousOn_const).congr
    (fun p hp => radialSliceDeriv_eq (hY p hp).differentiableAt_one)⟩

private theorem stationWardVirialCost_radialIntegral {s l d : ℝ} (hd : 0 ≤ d)
    {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H (Icc s l ×ˢ Icc 0 d)) :
    ContinuousOn (fun t => ∫ r in (0:ℝ)..d, H (t,r)) (Icc s l) := by
  let c (r : ℝ) : ℝ := projIcc 0 d hd r
  have hc : Continuous c := (LipschitzWith.projIcc hd).continuous.subtype_val
  have hCont : Continuous (Function.uncurry (fun (t : Icc s l) r => H (t,c r))) :=
    hH.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (hc.comp continuous_snd))
      (fun p => ⟨p.1.2, (projIcc _ _ hd p.2).2⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hCont 0 d).congr ?_
  intro t
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hd] at hr
  simp only [c, projIcc_of_mem _ hr]

theorem stationWardVirialCost {s l d C : ℝ} (hs : s < l) (hd : 0 < d) (hC : 1 ≤ C) :
    ∃ K > (0:ℝ), ∀ {ι : Type} [Fintype ι] (W E : ℝ × ℝ → ℝ) (Y : ι → ℝ × ℝ → ℝ),
    let S := Icc s l ×ˢ Icc (0:ℝ) d
    ContinuousOn E S →
    (∀ i, ∀ p ∈ S, ContDiffAt ℝ 1 (Y i) p) →
    (∀ i, ∀ t ∈ Icc s l, Y i (t,0) = 0) →
    (∀ p ∈ S, 0 < p.2 → 1 ≤ W p ∧ E p = (∑ i, stationWaveDensity W (Y i) p) ∧
      (∀ i, ContDiffAt ℝ 2 (Y i) p) ∧
      (∑ i, (stationWaveResidual W (Y i) p)^2) ≤ C * E p) →
    (∫ t in s..l, ∫ r in (0:ℝ)..d, (stationWardWindow s l d (t,r))^2 * E (t,r)) ≤
      K * ∫ t in s..l, ∫ r in (0:ℝ)..d, ∑ i, ((Y i (t,r))^2 + (angularSliceDeriv (Y i) (t,r))^2) := by
  let S := Icc s l ×ˢ Icc (0:ℝ) d
  let w := stationWardWindow s l d
  have hw : ContDiff ℝ 1 w := by
    unfold w stationWardWindow
    fun_prop
  have hw₀ : ContinuousOn w S := hw.continuous.continuousOn
  have hwSlices := stationWardVirialCost_slices (S := S) (fun _ _ => hw.contDiffAt)
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hS.bddAbove_image (hw₀.abs.sup (hwSlices.1.abs.sup hwSlices.2.abs))
  let M := max 1 B
  have hM₀ : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hM (p : ℝ × ℝ) (hp : p ∈ S) :
      max |w p| (max |angularSliceDeriv w p| |radialSliceDeriv w p|) ≤ M :=
    (hB ⟨p, hp, rfl⟩).trans (le_max_right _ _)
  let L := (C+8) * M^2
  have hL : 0 < L := mul_pos (by linarith) (pow_pos hM₀ _)
  refine ⟨2 * L, mul_pos two_pos hL, ?_⟩
  intro ι _ W E Y
  dsimp only
  intro hE hY hAxis hWave
  let T (p : ℝ × ℝ) := ∑ i, stationWardVirialTime w (Y i) p
  let F (p : ℝ × ℝ) := ∑ i, stationWardVirialSpace w (Y i) p
  let P (p : ℝ × ℝ) := (w p)^2 * E p
  let A (p : ℝ × ℝ) := ∑ i, ((Y i p)^2 + (angularSliceDeriv (Y i) p)^2)
  let G (p : ℝ × ℝ) := P p / 2 - L * A p
  have hY₀ (i : ι) : ContinuousOn (Y i) S := fun p hp =>
    (hY i p hp).continuousAt.continuousWithinAt
  have hYSlices (i : ι) := stationWardVirialCost_slices (hY i)
  have hT : ContinuousOn T S := continuousOn_finsetSum _ fun i _ =>
    (((hw₀.pow 2).neg.mul (hY₀ i)).mul (hYSlices i).1)
  have hF : ContinuousOn F S := continuousOn_finsetSum _ fun i _ =>
    (((hw₀.pow 2).mul (hY₀ i)).mul (hYSlices i).2)
  have hP : ContinuousOn P S := (hw₀.pow 2).mul hE
  have hA : ContinuousOn A S := continuousOn_finsetSum _ fun i _ =>
    ((hY₀ i).pow 2).add ((hYSlices i).1.pow 2)
  have hG : ContinuousOn G S := (hP.div_const 2).sub (hA.const_mul L)
  have hPoint (p : ℝ × ℝ) (hp : p ∈ S) (hr : 0 < p.2) :
      ContDiffAt ℝ 1 T p ∧ ContDiffAt ℝ 1 F p ∧
        G p ≤ angularSliceDeriv T p + radialSliceDeriv F p := by
    obtain ⟨hW, hDensity, hY₂, hR⟩ := hWave p hp hr
    rw [hDensity] at hR
    have h₀ := (le_max_left _ _).trans (hM p hp)
    have h₁ := (le_max_right _ _).trans (hM p hp)
    dsimp only [T, F, G, P, A]
    rw [hDensity]
    exact stationWardVirial hC hw.contDiffAt h₀
      ((le_max_left _ _).trans h₁) ((le_max_right _ _).trans h₁) hW hY₂ hR
  have hZeroAxis (t : ℝ) (ht : t ∈ Icc s l) : F (t,0) = 0 := by
    simp [F, stationWardVirialSpace, hAxis _ t ht]
  have hZeroRim (t : ℝ) : F (t,d) = 0 := by
    simp [F, stationWardVirialSpace, w, stationWardWindow]
  have hIntegrated := stationWardRectangle hs hd T F T F G hT hF hG hZeroAxis
    (fun t _ => hZeroRim t) (fun _ _ _ => ⟨rfl,rfl⟩)
    (fun p hp hr => ⟨(hPoint p hp hr).1, (hPoint p hp hr).2.1⟩)
    (fun p hp hr => (hPoint p hp hr).2.2)
  have hStart (r : ℝ) : T (s,r) = 0 := by
    simp [T, stationWardVirialTime, w, stationWardWindow]
  have hEnd (r : ℝ) : T (l,r) = 0 := by
    simp [T, stationWardVirialTime, w, stationWardWindow]
  simp only [hStart, hEnd, intervalIntegral.integral_zero, zero_add] at hIntegrated
  have hSlice {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H S) {t : ℝ} (ht : t ∈ Icc s l) :
      IntervalIntegrable (fun r => H (t,r)) volume 0 d :=
    (hH.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hr => ⟨ht,hr⟩)).intervalIntegrable_of_Icc hd.le
  have hPi : IntervalIntegrable (fun t => ∫ r in (0:ℝ)..d, P (t,r)) volume s l :=
    (stationWardVirialCost_radialIntegral hd.le hP).intervalIntegrable_of_Icc hs.le
  have hAi : IntervalIntegrable (fun t => ∫ r in (0:ℝ)..d, A (t,r)) volume s l :=
    (stationWardVirialCost_radialIntegral hd.le hA).intervalIntegrable_of_Icc hs.le
  have hSplit :
      (∫ t in s..l, ∫ r in (0:ℝ)..d, G (t,r)) =
        ∫ t in s..l, (∫ r in (0:ℝ)..d, P (t,r)) / 2 -
          L * (∫ r in (0:ℝ)..d, A (t,r)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.le] at ht
    simp only [G, intervalIntegral.integral_sub ((hSlice hP ht).div_const 2)
      ((hSlice hA ht).const_mul L), intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul]
  rw [hSplit, intervalIntegral.integral_sub (hPi.div_const 2) (hAi.const_mul L),
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul] at hIntegrated
  change (∫ t in s..l, ∫ r in (0:ℝ)..d, P (t,r)) ≤ 2 * L * ∫ t in s..l, ∫ r in (0:ℝ)..d, A (t,r)
  linarith only [hIntegrated]

end QG.Scalar.Measurements.Stations
