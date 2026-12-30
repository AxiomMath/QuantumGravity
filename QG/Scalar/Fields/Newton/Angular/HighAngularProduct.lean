import QG.Scalar.Fields.Newton.Angular.HighAngularChart
import QG.Scalar.Fields.Newton.Angular.HighAngularGradient
import QG.Scalar.Fields.Newton.Angular.HighDirectionalProfile

/-! Weak scalar derivative bounds for the mass-weighted angular error. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory ScalarModel Geometry.Dirichlet
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private free_smooth from QG.Scalar.Laboratory.Newton.Flow.NewtonKernelFree
open private weak_multilinear_bound from QG.Scalar.Fields.Newton.Angular.HighAngularGradient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private abbrev E := ↥freeSpace
private abbrev Chart := ℝ × (Fin 3 → ℝ)

private theorem angular_chart_input_jets {x : E} {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    {D : ℝ} (hD : 0 ≤ D)
    (hTests : ∀ k ≤ 3, ∀ v : Fin k → E, (∀ i, weakNorm (v i) ≤ 1) →
      |iteratedFDeriv ℝ k g x v| ≤ D)
    (T : Chart →L[ℝ] E) (hAt : T (1, 0) = x)
    (hUnit : ∀ z, ‖z‖ ≤ 1 → weakNorm (T z) ≤ 1) :
    NewtonJets 3 (1, 0) (g ∘ T) D := by
  have hNorm : ‖weakHilbert.comp T‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun z hz => hUnit z hz.le
  refine ⟨hg.comp T.contDiff, fun k hk => ContinuousMultilinearMap.opNorm_le_bound hD ?_⟩
  intro v
  rw [T.iteratedFDeriv_comp_right hg (1, 0) (by simp), hAt,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, Real.norm_eq_abs]
  apply (weak_multilinear_bound (iteratedFDeriv ℝ k g x) hD (hTests k hk) (fun j => T (v j))).trans
  apply mul_le_mul_of_nonneg_left _ hD
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg (weakHilbert (T (v j)))) fun j _ => ?_
  simpa only [weakNorm, ContinuousLinearMap.comp_apply, one_mul] using
    (weakHilbert.comp T).le_of_opNorm_le hNorm (v j)

/-- On the scale `s * d^2 ≤ B`, the squared mass profile costs at most one
inverse factor of `d` per weak direction. The order-three tests of the product
therefore retain a factor `d` from the input bound `d^4`. -/
theorem high_angular_product (c : Constants) {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ {s : ℝ}, 1 ≤ s → ∀ (x : ↥freeSpace),
      let d := weakNorm x
      0 < d → d ≤ 1 / 48 → s * d ^ 2 ≤ B →
      ∀ {g : ↥freeSpace → ℝ}, ContDiff ℝ ∞ g →
        (∀ k ≤ 3, ∀ v : Fin k → ↥freeSpace, (∀ i, weakNorm (v i) ≤ 1) →
          |iteratedFDeriv ℝ k g x v| ≤ d ^ 4) →
        ∀ {K : ℝ}, |K| ≤ B →
        let f (y : ↥freeSpace) :=
          movingOrderedWaitTaylorMassProfile c a (s * strongFree y) ^ 2 * (K * g y)
        ∀ k ≤ 3, ∀ v : Fin k → ↥freeSpace, (∀ i, weakNorm (v i) ≤ 1) →
          |iteratedFDeriv ℝ k f x v| ≤ C * d := by
  obtain ⟨A, hA, hProfile⟩ := high_directional_profile Chart c 3 ha
    (B := (48 : ℝ)^2 * B) (by positivity)
  let C := (2 : ℝ)^3 * A * B
  refine ⟨C, by positivity, ?_⟩
  intro s hs x d hd hdSmall hsd g hg hTests K hK f
  -- The existing chart scales its test columns by the fifth power of its parameter.
  let u := d ^ (1 / 5 : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos hd _
  have hu₁ : u ≤ 1 := Real.rpow_le_one hd.le (hdSmall.trans (by norm_num)) (by norm_num)
  have huFive : u ^ 5 = d := by
    dsimp only [u]
    rw [← Real.rpow_mul_natCast hd.le]
    norm_num
  have huTwenty : u ^ 20 = d ^ 4 := by
    rw [show (20 : ℕ) = 5 * 4 by decide, pow_mul, huFive]
  have hScale : s * (48 * d) ^ 2 ≤ (48 : ℝ)^2 * B := calc
    _ = (48 : ℝ)^2 * (s * d ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsd (by positivity)
  have hf : ContDiff ℝ ∞ f :=
    ((high_price_profile_smooth c ha s).comp free_smooth).mul (contDiff_const.mul hg)
  have hChart (T : Chart →L[ℝ] E) (hAt : T (1, 0) = x)
      (hNear : ∀ z, ‖z‖ ≤ 12 → weakNorm (T z - z.1 • x) ≤ 36 * u ^ 5) :
      NewtonJets 3 (1, 0) (f ∘ T) ((C * u ^ 4) * u ^ 16) := by
    have hRadius (z : Chart) (hz : ‖z‖ ≤ 12) : weakNorm (T z) ≤ 48 * d := calc
      weakNorm (T z) = weakNorm ((T z - z.1 • x) + z.1 • x) := by rw [sub_add_cancel]
      _ ≤ weakNorm (T z - z.1 • x) + weakNorm (z.1 • x) := by
        simp only [weakNorm, map_add]
        exact norm_add_le _ _
      _ ≤ 36 * d + 12 * d := by
        refine add_le_add (by simpa only [huFive] using hNear z hz) ?_
        rw [weakNorm, map_smul, norm_smul]
        exact mul_le_mul_of_nonneg_right ((norm_fst_le z).trans hz) hd.le
      _ = _ := by ring
    have hUnit (z : Chart) (hz : ‖z‖ ≤ 1) : weakNorm (T z) ≤ 1 :=
      (hRadius z (hz.trans (by norm_num))).trans (by linarith only [hdSmall])
    have hInput := angular_chart_input_jets hg (pow_nonneg hd.le 4) hTests T hAt hUnit
    have hWeighted : NewtonJets 3 (1, 0) (fun z => K * g (T z)) (B * d ^ 4) := by
      simpa only [smul_eq_mul, Function.comp_apply] using
        (hInput.const_smul K).mono (mul_le_mul_of_nonneg_right hK (pow_nonneg hd.le 4))
    have hMass := (hProfile hs T hRadius hScale (1, 0) (by simp)).value
    have hCost : (C * u ^ 4) * u ^ 16 = (2 : ℝ)^3 * A * (B * d ^ 4) := by
      rw [mul_assoc, ← pow_add, show (4 : ℕ) + 16 = 20 by decide, huTwenty]
      dsimp only [C]
      ring
    rw [hCost]
    exact hMass.mul hWeighted
  simpa only [mul_assoc C, ← pow_succ u 4, huFive] using
    high_angular_chart hf hu hu₁ (by positivity : 0 ≤ C * u ^ 4) hChart

end QG.Scalar.Fields
