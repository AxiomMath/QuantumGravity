import QG.Scalar.Geometry.Flow.LabelHessianEnergy
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Physical energy bounds for rapidly decreasing Cartesian field errors. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MeasureTheory QG.ScalarModel QG.Geometry QG.Boson QG.Canonical
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open scoped ContDiff

set_option autoImplicit false

theorem pilotGrazingWeightedError (c : Constants) :
    ∃ C ≥ (1:ℝ), ∀ {δ : ℝ}, 0 ≤ δ →
      ∀ (q p q' p' : TT),
      (∀ i j k x, (1+‖x‖)^4 * |partialD ((q-q').val i j) k x| ≤ δ) →
      (∀ i j x, (1+‖x‖)^4 * |(p-p').val i j x| ≤ δ) →
      normAmp (energyData c ((q,0),(p,0)) - energyData c ((q',0),(p',0))) ≤ C*δ := by
  let w (x : Space3) : ℝ := ((1 + ‖x‖)^8)⁻¹
  have hw : Integrable w := by
    have h := integrable_one_add_norm (E := Space3) (μ := volume) (r := (↑(8:ℕ) : ℝ))
      (by simp [Space3]; norm_num)
    have hwEq (x : Space3) : (1 + ‖x‖) ^ (-(↑(8:ℕ) : ℝ)) = w x := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    simpa only [hwEq] using h
  let J := ∫ x, w x
  have hJ : 0 ≤ J := integral_nonneg fun x => by dsimp only [w]; positivity
  let C := 1 + Real.sqrt (18 * J)
  have hC : 1 ≤ C := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  refine ⟨C, hC, fun {δ} hδ q p q' p' hQ hP => ?_⟩
  have hSquare (x : Space3) (a : ℝ) (ha : (1+‖x‖)^4 * |a| ≤ δ) :
      a^2 ≤ δ^2 * w x := by
    dsimp only [w]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h := pow_le_pow_left₀ (by positivity) ha 2
    rw [mul_pow, sq_abs, ← pow_mul] at h
    norm_num at h
    simpa only [mul_comm] using h
  let z : Label := ((q-q',0),(p-p',0))
  have hDensity (x : Space3) : freeDensity z x ≤ (18 * δ^2) * w x := by
    let B := δ^2 * w x
    have hGrad : (∑ i : Axis, ∑ j : Axis, ∑ k : Axis, partialD ((q-q').val i j) k x ^ 2) ≤ 27 * B := by
      calc
        _ ≤ ∑ _i : Axis, ∑ _j : Axis, ∑ _k : Axis, B :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
            hSquare x _ (hQ i j k x)
        _ = _ := by simp [Axis]; ring
    have hMom : (∑ i : Axis, ∑ j : Axis, ((p-p').val i j x)^2) ≤ 9 * B := by
      calc
        _ ≤ ∑ _i : Axis, ∑ _j : Axis, B :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hSquare x _ (hP i j x)
        _ = _ := by simp [Axis]; ring
    have hz : freeDensity z x =
        ((∑ i : Axis, ∑ j : Axis, ∑ k : Axis, partialD ((q-q').val i j) k x ^ 2) +
          ∑ i : Axis, ∑ j : Axis, ((p-p').val i j x)^2) / 2 := by
      simp [z, freeDensity, tensorGradient, tensorSquare, gradientSquare]
    rw [hz, mul_assoc]
    change _ ≤ 18 * B
    linarith
  have hEnergy : freeEnergy z ≤ 18 * J * δ^2 := by
    unfold freeEnergy
    calc
      _ ≤ ∫ x, (18 * δ^2) * w x :=
        integral_mono (freeDensity_integrable z) (hw.const_mul _) hDensity
      _ = _ := by rw [integral_const_mul]; dsimp only [J]; ring
  have hData : energyData c z =
      energyData c ((q,0),(p,0)) - energyData c ((q',0),(p',0)) := by
    have hZ : z = ((q,0),(p,0)) - ((q',0),(p',0)) := by simp [z]
    rw [hZ]
    funext k
    simp only [energyData, Boson.amplitude_sub_label, toEnergy, weightedAmp, Pi.sub_apply, smul_sub]
  rw [← hData]
  have hSq : normAmp (energyData c z)^2 ≤ 18 * J * δ^2 := by
    rw [← freeEnergy_eq_normAmp_sq c]
    exact hEnergy
  calc
    _ ≤ Real.sqrt (18 * J * δ^2) := Real.le_sqrt_of_sq_le hSq
    _ = Real.sqrt (18 * J) * δ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ]
    _ ≤ C * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ

theorem pilotGrazingWeightedFields (c : Constants) :
    ∃ C ≥ (1:ℝ), ∀ {δ : ℝ}, 0 ≤ δ →
      ∀ (q p q' p' : TT) (H : Bool → Axis → Axis → Space3 → ℂ),
      (∀ s i j, ContDiff ℝ ∞ (H s i j)) →
      (∀ i j x, (q-q').val i j x = (H false i j x).re) →
      (∀ i j x, (p-p').val i j x = (H true i j x).re) →
      (∀ s i j (m : ℕ), m ≤ 1 → ∀ x, (1+‖x‖)^4 * ‖iteratedFDeriv ℝ m (H s i j) x‖ ≤ δ) →
      normAmp (energyData c ((q,0),(p,0)) - energyData c ((q',0),(p',0))) ≤ C*δ := by
  obtain ⟨C, hC, bound⟩ := pilotGrazingWeightedError c
  refine ⟨C, hC, fun {δ} hδ q p q' p' H hSmooth hQ hP hJet => ?_⟩
  apply bound hδ q p q' p'
  · intro i j k x
    have hFirst := hJet false i j 1 le_rfl x
    rw [norm_iteratedFDeriv_one] at hFirst
    have hRe : fderiv ℝ (fun y => (H false i j y).re) x =
        Complex.reCLM.comp (fderiv ℝ (H false i j) x) :=
      (Complex.reCLM.hasFDerivAt.comp x
        ((hSmooth false i j).differentiable (by simp) x).hasFDerivAt).fderiv
    have hQFun : ((q-q').val i j : Space3 → ℝ) = fun y => (H false i j y).re := funext (hQ i j)
    rw [partialD, hQFun, hRe]
    change (1+‖x‖)^4 * |(fderiv ℝ (H false i j) x (axis k)).re| ≤ δ
    have hPartial : |(fderiv ℝ (H false i j) x (axis k)).re| ≤ ‖fderiv ℝ (H false i j) x‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      simpa only [show ‖axis k‖ = 1 by simp [axis], mul_one] using
        (fderiv ℝ (H false i j) x).le_opNorm (axis k)
    exact (mul_le_mul_of_nonneg_left hPartial (by positivity)).trans hFirst
  · intro i j x
    have hZero := hJet true i j 0 (by decide) x
    rw [norm_iteratedFDeriv_zero] at hZero
    rw [hP i j x]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans hZero

end QG.Scalar.Measurements.Stations
