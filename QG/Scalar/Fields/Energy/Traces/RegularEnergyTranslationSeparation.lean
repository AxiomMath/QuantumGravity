import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedGraphOverlap

/-! Large translations of a nonzero entrance are separated in the energy norm. -/

noncomputable section

open Filter Set Metric Bornology
open scoped Topology InnerProductSpace FourierTransform

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private regularEnergy_close_translated_entrances
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedGraphOverlap

private theorem regularEnergy_pair_translate_tendsto (u : Amp) :
    Tendsto (fun x : Space3 => pairAmp u (DS.translate x u)) (cocompact Space3) (𝓝 0) := by
  let f (k : Space3) : ℂ := ∑ i, star (u k i) * u k i
  let a : ℝ := (2 * Real.pi)⁻¹
  have ha : a ≠ 0 := by dsimp [a]; positivity
  let S := Units.mk0 a ha • ContinuousLinearEquiv.refl ℝ Space3
  have hFourier := (tendsto_integral_exp_inner_smul_cocompact f).comp
    S.toHomeomorph.toCocompactMap.cocompact_tendsto'
  refine hFourier.congr (fun x => ?_)
  unfold pairAmp
  refine MeasureTheory.integral_congr_ae (.of_forall fun k => ?_)
  have hS : S.toHomeomorph x = a • x := rfl
  change 𝐞 (-inner ℝ k (S.toHomeomorph x)) • f k =
    ∑ i, star (u k i) * DS.translate x u k i
  rw [hS, Circle.smul_def, Real.fourierChar_apply, inner_smul_right]
  have hPhase : (Complex.exp (↑(2 * Real.pi * -(a * inner ℝ k x)) * Complex.I)) =
      cis (-inner ℝ k x) := by
    have hScale : 2 * Real.pi * -(a * inner ℝ k x) = -inner ℝ k x := by
      dsimp only [a]
      rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul]
    rw [hScale, cis, mul_comm Complex.I]
  rw [hPhase]
  simp only [f, smul_eq_mul, DS.translate, Pi.smul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem regularEnergy_xWeight_translate (u : Amp) (x : Space3) :
    xWeight 6 (DS.translate x u) = DS.translate x (xWeight 6 u) := by
  funext k i
  simp [xWeight, weightedAmp, DS.translate, mul_comm, mul_left_comm, mul_assoc]

/-- The order-six Fourier norm has a fixed positive gap away from every
neighborhood of the zero translation, for each nonzero physical entrance.
Riemann–Lebesgue pays the unbounded part of the translation parameter. -/
theorem regularEnergyPrepared_translate_separated {u : Amp} (hu : X 6 u)
    (hNonzero : 0 < xNorm 6 u) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ e > (0 : ℝ), ∀ x : Space3, xNorm 6 (DS.translate x u - u) < e → ‖x‖ < ρ := by
  let v := xWeight 6 u
  have hv : Amplitude v := hu
  have hvp : 0 < normAmp v := hNonzero
  have hEvent : ∀ᶠ x in cobounded Space3, ‖pairAmp v (DS.translate x v)‖ < normAmp v ^ 2 / 2 := by
    rw [Metric.cobounded_eq_cocompact]
    exact ((regularEnergy_pair_translate_tendsto v).norm).eventually
      (Iio_mem_nhds (by simpa only [norm_zero] using half_pos (sq_pos_of_pos hvp)))
  obtain ⟨T, -, hT⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : Space3)).eventually_iff.mp hEvent
  obtain ⟨d, hd, hSmall⟩ := regularEnergy_close_translated_entrances hu hNonzero (max 0 T) hρ
  refine ⟨min d (normAmp v / 2), lt_min hd (half_pos hvp), fun x hx => ?_⟩
  have hBound : ‖x‖ ≤ max 0 T := by
    by_contra! hFar
    have hCorr := hT (show x ∈ (closedBall (0 : Space3) T)ᶜ from by
      simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using
        (le_max_right 0 T).trans_lt hFar)
    have hw : Amplitude (DS.translate x v) := by
      rw [← regularEnergy_xWeight_translate u x]
      exact X_translate hu x
    have hNorm : normAmp (DS.translate x v - v) < normAmp v / 2 := by
      rw [← regularEnergy_xWeight_translate, ← xWeight_sub]
      exact hx.trans_le (min_le_right _ _)
    have hPair := pair_bound hv (amplitude_sub hw hv)
    have he : pairAmp v (DS.translate x v - v) = pairAmp v (DS.translate x v) - pairAmp v v := by
      rw [← ampLp_inner hv (amplitude_sub hw hv), ampLp_sub hw hv, inner_sub_right,
        ampLp_inner hv hw, ampLp_inner hv hv]
    rw [he] at hPair
    have hSelf : ‖pairAmp v v‖ = normAmp v ^ 2 := by
      rw [← ampLp_inner hv hv, inner_self_eq_norm_sq_to_K, norm_pow]
      change ‖(↑(‖ampLp v‖ : ℝ) : ℂ)‖ ^ 2 = normAmp v ^ 2
      rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), ampLp_norm hv]
    have hTri := norm_sub_le (pairAmp v (DS.translate x v))
      (pairAmp v (DS.translate x v) - pairAmp v v)
    rw [sub_sub_cancel, hSelf] at hTri
    nlinarith only [hTri, hPair, hCorr, mul_lt_mul_of_pos_left hNorm hvp]
  have hZero : DS.translate 0 u = u := by
    funext k i
    simp [DS.translate, cis]
  simpa only [zero_sub, norm_neg] using hSmall x 0 hBound
    (by simpa only [norm_zero] using le_max_left 0 T)
    (by simpa only [hZero] using ((hx.trans_le (min_le_left _ _)).trans_le
      (show d ≤ 2 * d by linarith)))

end QG.Scalar.Fields
