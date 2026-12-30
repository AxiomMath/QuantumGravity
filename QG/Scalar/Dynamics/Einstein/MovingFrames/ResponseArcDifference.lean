import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseArcCurve
import Mathlib.Analysis.Calculus.MeanValue

/-! First and symmetric second strength differences along a signed arc. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem response_curve_difference_bounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → E} {D G r b u : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G)
    (h : ∀ t, |t| < r → ResponseCurveBound G D F t) (hu : |b| + |u| < r) :
    ‖F (b + u) - F b‖ ≤ D * |u| ∧
      ‖(F (b + u) - F b) + (F (b - u) - F b)‖ ≤ 2 * (D * G) * u^2 := by
  have hb : |b| < r := (le_add_of_nonneg_right (abs_nonneg u)).trans_lt hu
  have hPlus {a : ℝ} (ha : |a| ≤ |u|) : |b + a| < r :=
    ((abs_add_le b a).trans (add_le_add le_rfl ha)).trans_lt hu
  have hMinus {a : ℝ} (ha : |a| ≤ |u|) : |b - a| < r := by
    rw [sub_eq_add_neg]
    exact hPlus (by simpa only [abs_neg] using ha)
  have hSegment {a z : ℝ} (ha : |a| < r) (hz : |z| < r) :
      uIcc a z ⊆ Ioo (-r) r := ordConnected_Ioo.uIcc_subset (abs_lt.mp ha) (abs_lt.mp hz)
  have hDiff (t : ℝ) (ht : |t| < r) : DifferentiableAt ℝ F t :=
    (h t ht).smooth.differentiableAt (by norm_num)
  have hFirst (t : ℝ) (ht : |t| < r) : ‖deriv F t‖ ≤ D := by
    simpa only [iteratedDeriv_one] using (h t ht).first
  have hAbs {a : ℝ} (ha : a ∈ uIcc 0 u) : |a| ≤ |u| :=
    abs_le.mpr (uIcc_subset_Icc (abs_le.mp (by simpa only [abs_zero] using abs_nonneg u))
      (abs_le.mp le_rfl) ha)
  constructor
  · have hSub := hSegment hb (hPlus le_rfl)
    have hMean := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t ht => hDiff t (abs_lt.mpr (hSub ht))) (fun t ht => hFirst t (abs_lt.mpr (hSub ht)))
      (convex_uIcc b (b + u)) left_mem_uIcc right_mem_uIcc
    simpa only [add_sub_cancel_left, Real.norm_eq_abs] using hMean
  · have hPrime (t : ℝ) (ht : |t| < r) : DifferentiableAt ℝ (deriv F) t :=
      ((h t ht).smooth.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)
    have hSecond (t : ℝ) (ht : |t| < r) : ‖deriv (deriv F) t‖ ≤ D * G := by
      simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
        iteratedDeriv_zero] using (h t ht).second
    have hPrimeDiff (a : ℝ) (ha : a ∈ uIcc 0 u) :
        ‖deriv F (b + a) - deriv F (b - a)‖ ≤ D * G * (2 * |u|) := by
      have hSub := hSegment (hMinus (hAbs ha)) (hPlus (hAbs ha))
      have hMean := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t ht => hPrime t (abs_lt.mpr (hSub ht)))
        (fun t ht => hSecond t (abs_lt.mpr (hSub ht)))
        (convex_uIcc (b - a) (b + a)) left_mem_uIcc right_mem_uIcc
      refine hMean.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hD hG))
      rw [Real.norm_eq_abs, show (b + a) - (b - a) = 2 * a by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hAbs ha) (by norm_num)
    let S (a : ℝ) := (F (b + a) - F b) + (F (b - a) - F b)
    have hSym (a : ℝ) (ha : a ∈ uIcc 0 u) :
        HasDerivAt S (deriv F (b + a) - deriv F (b - a)) a := by
      have h₁ := (hDiff (b + a) (hPlus (hAbs ha))).hasDerivAt.scomp a
        ((hasDerivAt_id' a).const_add b)
      have h₂ := (hDiff (b - a) (hMinus (hAbs ha))).hasDerivAt.scomp a
        ((hasDerivAt_id' a).const_sub b)
      simpa only [S, Function.comp_def, Pi.add_def, one_smul, neg_one_smul, sub_eq_add_neg] using
        (h₁.sub_const (F b)).add (h₂.sub_const (F b))
    have hMean := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun a ha => (hSym a ha).hasDerivWithinAt) hPrimeDiff
      (convex_uIcc 0 u) left_mem_uIcc right_mem_uIcc
    have hZero : S 0 = 0 := by simp only [S, add_zero, sub_zero, sub_self]
    simp only [hZero, sub_zero, Real.norm_eq_abs] at hMean
    exact hMean.trans_eq (by rw [← sq_abs u]; ring)

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {w : SplittingWindows N c}
    {C : WickVertexCubeFamily N} {I : ℕ → Finset ℕ} {L : ℕ → ℝ}
    {x : ℕ → ℝ → Amp} {f : ℕ → ℝ → ℝ → Amp}

/-- On the whole signed arc, the one-sided difference costs one strength
increment and the symmetric difference costs its square times the response root. -/
theorem ResponseArc.difference (h : ResponseArc C w W I L x f)
    (hw : Scheduled W j₀ w) (hL : Tendsto L atTop atTop) {m : ℕ} (hm : 2 ≤ m) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ b u : ℝ,
      |b| + |u| < responseWidth (responseRoot W (L n)) →
      let d := fun v => f n (b + v) s - f n b s
      normAmp (weightAmp (labelWeight m) (d u)) ≤ K * |u| ∧
        normAmp (weightAmp (labelWeight m) (d u + d (-u))) ≤
          K * responseRoot W (L n) * u^2 := by
  obtain ⟨D, hD, hp⟩ := h.price hw hL hm
  refine ⟨2 * D, mul_nonneg (by norm_num) hD, ?_⟩
  filter_upwards [hp, h.motion] with n hp ⟨_, hMotion⟩ s hs b u hu
  intro d
  let F (t : ℝ) := responseLabel m (f n t s)
  let G := responseRoot W (L n)
  have hG : 0 ≤ G := zero_le_one.trans (response_root_one W (L n))
  obtain ⟨hFirst, hSecond⟩ := response_curve_difference_bounds (F := F) hD hG
    (fun t ht => hp t ht s hs) hu
  have hb : |b| < responseWidth G := (le_add_of_nonneg_right (abs_nonneg u)).trans_lt hu
  have hWeight (t : ℝ) (ht : |t| < responseWidth G) :
      Amplitude (weightAmp (labelWeight m) (f n t s)) := (hMotion t ht).choose_spec.2.1 s m
  have hSub (v : ℝ) (hv : |v| ≤ |u|) :
      Amplitude (weightAmp (labelWeight m) (d v)) ∧
        ampLp (weightAmp (labelWeight m) (d v)) = F (b + v) - F b := by
    have hv' : |b + v| < responseWidth G :=
      ((abs_add_le b v).trans (add_le_add le_rfl hv)).trans_lt hu
    have he : weightAmp (labelWeight m) (d v) =
        weightAmp (labelWeight m) (f n (b + v) s) - weightAmp (labelWeight m) (f n b s) :=
      weightAmp_sub _ _ _
    exact ⟨he.symm ▸ amplitude_sub (hWeight _ hv') (hWeight _ hb),
      (congrArg ampLp he).trans (ampLp_sub (hWeight _ hv') (hWeight _ hb))⟩
  have hPos := hSub u le_rfl
  have hNeg := hSub (-u) (abs_neg u).le
  constructor
  · rw [← ampLp_norm hPos.1, hPos.2]
    exact hFirst.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hD (by norm_num)) (abs_nonneg _))
  · rw [weighted_amp_add, ← ampLp_norm (amplitude_add hPos.1 hNeg.1), ampLp_add hPos.1 hNeg.1,
      hPos.2, hNeg.2, ← sub_eq_add_neg b u]
    exact hSecond.trans_eq (by change 2 * (D * G) * u^2 = 2 * D * G * u^2; ring)

end QG.Scalar.Dynamics.Einstein
