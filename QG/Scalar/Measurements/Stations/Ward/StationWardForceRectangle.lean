import QG.Scalar.Measurements.Stations.Ward.StationWardRectangle
import QG.Scalar.Measurements.Stations.Ward.StationWardVirialCost

/-! The integrated energy bound for a forced current with vanishing final energy. -/

noncomputable section

open MeasureTheory Set QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private stationWardVirialCost_radialIntegral from QG.Scalar.Measurements.Stations.Ward.StationWardVirialCost

theorem stationWardForceRectangle {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (E F E₀ F₀ G : ℝ × ℝ → ℝ)
    (hE : ContinuousOn E₀ (Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b))
    (hF : ContinuousOn F₀ (Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b))
    (hG : ContinuousOn G (Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b))
    (pos : ∀ q ∈ Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b, 0 < q.2 → 0 ≤ E q ∧ 0 ≤ G q)
    (axis : ∀ t ∈ Icc 0 b, F₀ (t,0) = 0)
    (rim : ∀ t ∈ Icc 0 b, F₀ (t,b) = 0)
    (last : ∀ x ∈ Ioc 0 b, E₀ (b,x) = 0)
    (rep : ∀ q ∈ Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b, 0 < q.2 → E₀ q = E q ∧ F₀ q = F q)
    (reg : ∀ q ∈ Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b, 0 < q.2 →
      ContDiffAt ℝ 1 E q ∧ ContDiffAt ℝ 1 F q)
    (bound : ∀ q ∈ Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b, 0 < q.2 →
      -(C*E q + 2*G q) ≤ angularSliceDeriv E q + radialSliceDeriv F q) :
    (∫ t in (0:ℝ)..b, ∫ x in (0:ℝ)..b, E₀ (t,x)) ≤
      2 * Real.exp ((C+1)*b) * ∫ t in (0:ℝ)..b, ∫ x in (0:ℝ)..b, G (t,x) := by
  let S := Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b
  let w (q : ℝ × ℝ) := Real.exp ((C+1)*q.1)
  let U (q : ℝ × ℝ) := w q * E q
  let P (q : ℝ × ℝ) := w q * F q
  let U₀ (q : ℝ × ℝ) := w q * E₀ q
  let P₀ (q : ℝ × ℝ) := w q * F₀ q
  let K := 2 * Real.exp ((C+1)*b)
  let V (q : ℝ × ℝ) := E₀ q - K * G q
  have hw : ContDiff ℝ 1 w := (contDiff_const.mul contDiff_fst).exp
  have hC₁ : 0 ≤ C+1 := add_nonneg hC zero_le_one
  have hU₀ : ContinuousOn U₀ S := hw.continuous.continuousOn.mul hE
  have hP₀ : ContinuousOn P₀ S := hw.continuous.continuousOn.mul hF
  have hV : ContinuousOn V S := hE.sub (hG.const_mul K)
  have hDiv (q : ℝ × ℝ) (hq : q ∈ S) (hx : 0 < q.2) :
      V q ≤ angularSliceDeriv U q + radialSliceDeriv P q := by
    obtain ⟨hEd, hFd⟩ := reg q hq hx
    have hwt : HasDerivAt (fun t => w (t,q.2)) (w q * (C+1)) q.1 := by
      simpa only [w, mul_one] using ((hasDerivAt_id' q.1).const_mul (C+1)).exp
    have hwr : HasDerivAt (fun x => w (q.1,x)) 0 q.2 :=
      hasDerivAt_const q.2 (w q)
    have hUt : angularSliceDeriv U q =
        w q * (C+1) * E q + w q * angularSliceDeriv E q :=
      (hwt.fun_mul (seedUpper_sliceU hEd.differentiableAt_one)).deriv
    have hPr : radialSliceDeriv P q = w q * radialSliceDeriv F q := by
      have h := hwr.fun_mul (seedUpper_sliceR hFd.differentiableAt_one)
      exact (h.congr_deriv (by simp only [zero_mul, zero_add])).deriv
    obtain ⟨hEpos, hGpos⟩ := pos q hq hx
    have hwLower : 1 ≤ w q := Real.one_le_exp (mul_nonneg hC₁ hq.1.1)
    have hwUpper : w q ≤ Real.exp ((C+1)*b) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq.1.2 hC₁)
    have hKe : E q ≤ w q * E q := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hwLower hEpos
    have hKg : w q * (2 * G q) ≤ K * G q := by
      calc
        _ ≤ Real.exp ((C+1)*b) * (2 * G q) :=
          mul_le_mul_of_nonneg_right hwUpper (mul_nonneg zero_le_two hGpos)
        _ = _ := by unfold K; ring
    calc
      V q = E q - K * G q := by
        change E₀ q - K * G q = _
        rw [(rep q hq hx).1]
      _ ≤ w q * E q - w q * (2 * G q) := sub_le_sub hKe hKg
      _ = w q * ((C+1)*E q + (-(C*E q + 2*G q))) := by ring
      _ ≤ w q * ((C+1)*E q + (angularSliceDeriv E q + radialSliceDeriv F q)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right (bound q hq hx) _) (Real.exp_pos _).le
      _ = _ := by rw [hUt, hPr]; ring
  have hIntegrated := stationWardRectangle hb hb U P U₀ P₀ V hU₀ hP₀ hV
    (fun t ht => by simp only [P₀, axis t ht, mul_zero])
    (fun t ht => by simp only [P₀, rim t ht, mul_zero])
    (fun q hq hx => by
      obtain ⟨he, hf⟩ := rep q hq hx
      exact ⟨by simp only [U₀, U, he], by simp only [P₀, P, hf]⟩)
    (fun q hq hx => by
      obtain ⟨he, hf⟩ := reg q hq hx
      exact ⟨hw.contDiffAt.mul he, hw.contDiffAt.mul hf⟩)
    hDiv
  have hSlice {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H S) {t : ℝ} (ht : t ∈ Icc 0 b) :
      IntervalIntegrable (fun x => H (t,x)) volume 0 b :=
    (hH.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht,hx⟩)).intervalIntegrable_of_Icc hb.le
  have hStart : 0 ≤ ∫ x in (0:ℝ)..b, U₀ (0,x) := by
    calc
      (0:ℝ) = ∫ _ in (0:ℝ)..b, (0:ℝ) := by simp
      _ ≤ _ := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hb.le intervalIntegrable_const
          (hSlice hU₀ ⟨le_rfl,hb.le⟩) fun x hx => ?_
        have hq : (0,x) ∈ S := ⟨⟨le_rfl,hb.le⟩,Ioo_subset_Icc_self hx⟩
        change 0 ≤ w (0,x) * E₀ (0,x)
        rw [(rep (0,x) hq hx.1).1]
        exact mul_nonneg (Real.exp_pos _).le (pos (0,x) hq hx.1).1
  have hEnd : (∫ x in (0:ℝ)..b, U₀ (b,x)) = 0 := by
    calc
      _ = ∫ _ in (0:ℝ)..b, (0:ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hb.le
        intro x hx
        simp only [U₀, last x ⟨hx.1,hx.2.le⟩, mul_zero]
      _ = _ := by simp
  have hInner :
      (∫ t in (0:ℝ)..b, ∫ x in (0:ℝ)..b, V (t,x)) =
        ∫ t in (0:ℝ)..b, (∫ x in (0:ℝ)..b, E₀ (t,x)) -
          K * (∫ x in (0:ℝ)..b, G (t,x)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hb.le] at ht
    simp only [V, intervalIntegral.integral_sub (hSlice hE ht) ((hSlice hG ht).const_mul K),
      intervalIntegral.integral_const_mul]
  have hEInt : IntervalIntegrable (fun t => ∫ x in (0:ℝ)..b, E₀ (t,x)) volume 0 b :=
    (stationWardVirialCost_radialIntegral hb.le hE).intervalIntegrable_of_Icc hb.le
  have hGInt : IntervalIntegrable (fun t => ∫ x in (0:ℝ)..b, G (t,x)) volume 0 b :=
    (stationWardVirialCost_radialIntegral hb.le hG).intervalIntegrable_of_Icc hb.le
  rw [hEnd, hInner, intervalIntegral.integral_sub hEInt (hGInt.const_mul K),
    intervalIntegral.integral_const_mul] at hIntegrated
  change _ ≤ K * _
  linarith only [hIntegrated, hStart]

end QG.Scalar.Measurements.Stations
