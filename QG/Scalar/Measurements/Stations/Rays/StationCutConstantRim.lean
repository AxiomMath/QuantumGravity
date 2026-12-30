import QG.Scalar.Measurements.Stations.Rays.StationCutCompact
import QG.Scalar.Measurements.Stations.Rays.StationCutSpace
import QG.Scalar.Measurements.Stations.Rays.StationCutOperations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth cuts with constant positions through the rim are dense at fixed rim value. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private smoothCutRegular from QG.Scalar.Measurements.Stations.Rays.StationCutCompact
open private compactCut_regular from QG.Scalar.Measurements.Stations.Rays.StationCutWeak

set_option autoImplicit false

def StationCutPlateau (b : ℝ) (n : ℕ) (X : StationCutMode b) : Prop :=
  ∃ f p : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ p ∧
    (∃ δ > (0:ℝ), ∀ x < δ, f x = 0 ∧ p x = 0) ∧
    (∃ δ > (0:ℝ), ∀ x > b-δ, f x = stationCutRim b X ∧ p x = 0) ∧
    stationCutMode b n f p = X

private theorem interiorSupportEndpoints {b : ℝ} (hb : 0 < b) {K : Set ℝ}
    (hClosed : IsClosed K) (hK : K ⊆ Ioo 0 b) :
    ∃ δ > (0:ℝ), δ ≤ b/4 ∧ (∀ x < δ, x ∉ K) ∧ (∀ x > b-δ, x ∉ K) := by
  have h0 : (0:ℝ) ∈ Kᶜ := fun h => (hK h).1.false
  have hB : b ∈ Kᶜ := fun h => (hK h).2.false
  obtain ⟨l, hl, hL⟩ := Metric.mem_nhds_iff.mp (hClosed.isOpen_compl.mem_nhds h0)
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp (hClosed.isOpen_compl.mem_nhds hB)
  let δ := min (b/4) (min l r)
  have hδl : δ ≤ l := (min_le_right _ _).trans (min_le_left _ _)
  have hδr : δ ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, lt_min (by positivity) (lt_min hl hr), min_le_left _ _, ?_, ?_⟩
  · intro x hx hxK
    have hBall : x ∈ Metric.ball 0 l := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hK hxK).1]
      exact hx.trans_le hδl
    exact hL hBall hxK
  · intro x hx hxK
    have hBall : x ∈ Metric.ball b r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr (hK hxK).2)]
      linarith
    exact hR hBall hxK

theorem stationCutPlateau_dense {b : ℝ} (hb : 0 < b) (n : ℕ) {X : StationCutMode b}
    (hX : X ∈ stationCutSpace b hb n) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : StationCutMode b, Y ∈ stationCutSpace b hb n ∧
      stationCutRim b Y = stationCutRim b X ∧ StationCutPlateau b n Y ∧ dist X Y < ε := by
  let step (x : ℝ) := stationCutRim b X * Real.smoothTransition ((x-b/4)/(b/2))
  have hStepSmooth : ContDiff ℝ ∞ step :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hStepLow (x : ℝ) (hx : x ≤ b/4) : step x = 0 := by
    have hArg : (x-b/4)/(b/2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by positivity)
    simp only [step, Real.smoothTransition.zero_of_nonpos hArg, mul_zero]
  have hStepHigh (x : ℝ) (hx : 3*b/4 ≤ x) : step x = stationCutRim b X := by
    have hArg : 1 ≤ (x-b/4)/(b/2) := (one_le_div (half_pos hb)).2 (by linarith)
    simp only [step, Real.smoothTransition.one_of_one_le hArg, mul_one]
  have hStepZero : step 0 = 0 := hStepLow 0 (by positivity)
  have hZeroSmooth : ContDiff ℝ ∞ (0 : ℝ → ℝ) := contDiff_zero_fun
  have hStep := smoothCutRegular (b := b) hStepSmooth hZeroSmooth hStepZero
  let U := stationCutMode b n step 0
  have hU : U ∈ stationCutSpace b hb n := stationCutSpace_mem hb n hStep
  have hURim : stationCutRim b U = stationCutRim b X :=
    (stationCutRim_apply hb n hStep).trans (hStepHigh b (by linarith))
  have hResidualRim : stationCutRim b (X-U) = 0 := by
    rw [map_sub, hURim, sub_self]
  have hClosure := stationCutCompact hb n (Submodule.sub_mem _ hX hU) hResidualRim
  obtain ⟨Z, hTest, hNear⟩ := Metric.mem_closure_iff.mp hClosure ε hε
  obtain ⟨f, p, hf, hp, _, _, hFSupport, hPSupport, rfl⟩ := hTest
  have hTestReg := compactCut_regular hf hp hFSupport
  have hFZero : f b = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => (hFSupport h).2.false
  have hYSmooth : ContDiff ℝ ∞ (f + step) := hf.add hStepSmooth
  have hYReg := smoothCutRegular (b := b) hYSmooth hp
    (by simp only [Pi.add_apply, hTestReg.2.1, hStepZero, add_zero])
  let Y := stationCutMode b n (f + step) p
  have hYRim : stationCutRim b Y = stationCutRim b X := by
    change stationCutRim b (stationCutMode b n (f + step) p) = _
    rw [stationCutRim_apply hb n hYReg, Pi.add_apply, hFZero, hStepHigh b (by linarith), zero_add]
  have hSub : Y - U = stationCutMode b n f p :=
    (stationCutMode_sub hb n hYReg hStep hTestReg
      (fun _ _ => ⟨(add_sub_cancel_right _ _).symm, (sub_zero _).symm⟩)).symm
  obtain ⟨δ, hδ, hδb, hLow, hHigh⟩ :=
    interiorSupportEndpoints hb (isClosed_tsupport f |>.union (isClosed_tsupport p))
      (union_subset hFSupport hPSupport)
  have hOff (x : ℝ) (hx : x ∉ tsupport f ∪ tsupport p) : f x = 0 ∧ p x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inl h)),
      image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inr h))⟩
  refine ⟨Y, stationCutSpace_mem hb n hYReg, hYRim,
    ⟨f + step, p, hYSmooth, hp, ⟨δ, hδ, ?_⟩, ⟨δ, hδ, ?_⟩, rfl⟩, ?_⟩
  · intro x hx
    obtain ⟨hfx, hpx⟩ := hOff x (hLow x hx)
    exact ⟨by simp only [Pi.add_apply, hfx, hStepLow x (hx.le.trans hδb), add_zero], hpx⟩
  · intro x hx
    obtain ⟨hfx, hpx⟩ := hOff x (hHigh x hx)
    exact ⟨by simp only [Pi.add_apply, hfx, hStepHigh x (by linarith), hYRim, zero_add], hpx⟩
  · have hDiff : X - U - stationCutMode b n f p = X - Y := by
      rw [← hSub]
      abel
    rw [dist_eq_norm, hDiff] at hNear
    exact (dist_eq_norm X Y).trans_lt hNear

end QG.Scalar.Measurements.Stations
