import QG.Scalar.Measurements.Stations.Rays.StationCollarProduct
import QG.Scalar.Measurements.Stations.Rays.StationCollarExtend
import QG.Scalar.Measurements.Stations.Rays.StationCollarTests
import QG.Scalar.Measurements.Stations.Rays.StationCutList
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A bounded collar extension and the form identity for a finite list of cut slots. -/

noncomputable section

open Set QG.ScalarModel.Null
open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationCollarLists {D : ℝ} (hD : 1 ≤ D) :
    ∃ K ≥ (1:ℝ), ∀ {b d : ℝ} (hb : 0 < b), b ≤ D → b⁻¹ ≤ D → 0 < d → d ≤ D → d⁻¹ ≤ D →
      ∀ {a : Bool} {S : Finset ModeIndex} {P : Finset StationPolarIndex},
      ∃ E : StationCutJoined hb a S P → StationCutList (b+d) S P,
        (∀ z, StationJoinedPlateau z → ‖E z‖^2 ≤ K * ‖z‖^2 ∧
          ∀ i, StationCutTest (b+d) (order a (stationCutIndex i)) (E z i)) ∧
        (∀ z, StationJoinedPlateau z → z.val.2 = 0 → ∀ v, StationJoinedPlateau v →
          (E z).form (E v) = stationJoinedForm z v) ∧
        ∀ f p : StationCutSlot S P → ℝ → ℝ, (∀ i, StationCutRegular (b+d) (f i) (p i)) →
          let X : StationCutList (b+d) S P := WithLp.toLp 2 fun i =>
            stationCutMode (b+d) (order a (stationCutIndex i)) (f i) (p i)
          ∃ x : StationCutJoined hb a S P, ‖x‖^2 ≤ K * ‖X‖^2 ∧
            (∀ i, x.val.1.val i = stationCutMode b (order a (stationCutIndex i)) (f i) (p i)) ∧
            ∀ z, StationJoinedPlateau z → X.form (E z) = stationJoinedForm x z := by
  classical
  let w (y : ℝ) : ℝ := Real.smoothTransition (2*y - 1/2)
  have hw : ContDiff ℝ ∞ w :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hw₀ (y : ℝ) (hy : y ≤ (1:ℝ)/4) : w y = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hw₁ (y : ℝ) (_ : y ∈ Icc (0:ℝ) 1) : |w y| ≤ 1 :=
    (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le (Real.smoothTransition.le_one _)
  have hR (y : ℝ) (hy : y ≥ (3:ℝ)/4) : w y = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  obtain ⟨Kp, hKp, hPull⟩ := stationCollarProduct hD hw hw₀ hw₁ (hR 1 (by norm_num))
  obtain ⟨Ke, _, hExtend⟩ := stationCollarExtend hD hw hw₁ hR
  refine ⟨max Kp Ke, hKp.trans (le_max_left _ _), ?_⟩
  intro b d hb hbD hbInv hd hdD hdInv a S P
  choose! F G hExtendNorm hExtendSlot using
    hExtend hb hbInv hd hdD hdInv (a := a) (S := S) (P := P)
  let cut (f p : StationCutSlot S P → ℝ → ℝ) : StationCutList (b+d) S P :=
    WithLp.toLp 2 fun i => stationCutMode (b+d) (order a (stationCutIndex i)) (f i) (p i)
  let E (z : StationCutJoined hb a S P) : StationCutList (b+d) S P := cut (F z) (G z)
  let restricts (f p : StationCutSlot S P → ℝ → ℝ) (x : StationCutJoined hb a S P) :=
    ∀ i, let g := fun y => w y * f i (b+d*(1-y))
         let q := fun y => d * w y * p i (b+d*(1-y))
         StationCutRegular b (f i) (p i) ∧ StationCutRegular 1 g q ∧
         x.val.1.val i = stationCutMode b (order a (stationCutIndex i)) (f i) (p i) ∧
         x.val.2.val i = stationCutMode 1 (order false (stationCutIndex i)) g q
  have hRestriction (f p : StationCutSlot S P → ℝ → ℝ)
      (h : ∀ i, StationCutRegular (b+d) (f i) (p i)) :
      ∃ x : StationCutJoined hb a S P, ‖x‖^2 ≤ max Kp Ke * ‖cut f p‖^2 ∧
        restricts f p x ∧ ∀ z, StationJoinedPlateau z → (cut f p).form (E z) = stationJoinedForm x z := by
    obtain ⟨x, hNorm, hSlot⟩ := hPull hb hbD hd hdD hdInv f p h (a := a)
    refine ⟨x, ?_, hSlot, ?_⟩
    · rw [PiLp.norm_sq_eq_of_L2]
      exact hNorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.sum_nonneg fun i _ => sq_nonneg ‖cut f p i‖))
    · intro z hz
      simp only [stationJoinedForm, StationCutList.form, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨hi, ho, hIn, hOut⟩ := hSlot i
      rw [hIn, hOut]
      exact (hExtendSlot z hz i).2.2.1 (f i) (p i) (h i) hi ho
  refine ⟨E, ?_, ?_, ?_⟩
  · intro z hz
    refine ⟨?_, fun i => (hExtendSlot z hz i).2.1⟩
    rw [PiLp.norm_sq_eq_of_L2]
    exact (hExtendNorm z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖z‖))
  · intro z hz hz₀ v hv
    obtain ⟨x, _, hSlot, hForm⟩ := hRestriction (F z) (G z) fun i => (hExtendSlot z hz i).1
    have hx : x = z := by
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        apply PiLp.ext
        intro i
        exact (hSlot i).2.2.1.trans ((hExtendSlot z hz i).2.2.2 hz₀).2.2
      · apply Subtype.ext
        apply PiLp.ext
        intro i
        have hZero := stationCollarZero (m := order false (stationCutIndex i))
          (hSlot i).2.1 ((hExtendSlot z hz i).2.2.2 hz₀).1
        exact ((hSlot i).2.2.2.trans hZero).trans
          (congrArg (fun y : StationCutInside (b := 1) zero_lt_one false S P => y.val i) hz₀).symm
    exact (hForm v hv).trans (congrArg (fun y => stationJoinedForm y v) hx)
  · intro f p h
    obtain ⟨x, hNorm, hSlot, hForm⟩ := hRestriction f p h
    exact ⟨x, hNorm, fun i => (hSlot i).2.2.1, hForm⟩

end QG.Scalar.Measurements.Stations
