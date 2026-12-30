import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanClosure
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialTransverseTrace

/-! The frozen entrance contributes only ordinary derivatives to the
phase-zero mean of the cutoff orbit. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderCutDerivative_density_section phaseModeDerivative_congr_section from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialTransverseTrace
open private cylinderCutDerivative_cut_input from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix

set_option maxHeartbeats 6000000 in
theorem frozen_entrance_mean_rows (Q : ℝ) (n : ℕ) (g : Axis → CylinderL2)
    (f : ModeDensity) (hf : ∀ l, Measurable (f l))
    (hg : ∀ b, (fun ξ => g b (0,ξ)) =ᵐ[volume] phaseModeDerivative Q b f 0)
    {B : ℝ} (hB : 0 ≤ B) (hPrice : modeSourceNorm 3 1 f ≤ ENNReal.ofReal B) :
    let A := ∑ b : Axis, cylinderCutDerivative Q n b (g b)
    let N := ‖(auxFourierNormalization : ℂ)‖
    let J := ∑ i : Axis, ‖(EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)‖
    (∀ x b, |(carrierCutMeanReadout n x (g b)).re| ≤ N*B) ∧
    (∀ x, |carrierRealMean n (fun _ => A) 0 x| ≤ (Fintype.card Axis : ℝ)*N*B) ∧
    ∀ x, ‖carrierCutRealMeanGradient n (fun _ => A) (0,x)‖ ≤
      (Fintype.card Axis : ℝ)*N*J*B := by
  classical
  intro A N J
  let F : ModeDensity := fun l ξ => {x | (l,x) ∈ cylinderCutSet n}.indicator (f l) ξ
  have hF (l : ℤ) : Measurable (F l) :=
    (hf l).indicator ((cylinderCutSet_measurable n).preimage (measurable_const.prodMk measurable_id))
  have hFn : modeSourceNorm 3 1 F ≤ ENNReal.ofReal B := by
    apply le_trans _ hPrice
    apply ENNReal.tsum_le_tsum
    intro l
    apply eLpNorm_mono_ae (weightedMode_measurable (hF l).aestronglyMeasurable)
    filter_upwards with ξ
    simp only [weightedMode,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    by_cases h : (l,ξ) ∈ cylinderCutSet n
    · simp [F,h]
    · simp [F,h]
  have hD (k : ℕ) (q : ModeDensity) (hq : ∀ l, Measurable (q l)) (b : Axis) :
      modeSourceNorm k 1 (phaseModeDerivative 0 b q) ≤ modeSourceNorm (k+1) 1 q := by
    simpa using modeSourceNorm_phaseModeDerivative_le 0 b k hq
  let D (b : Axis) (q : ModeDensity) := phaseModeDerivative 0 b q
  have hM (b : Axis) (q : ModeDensity) (hq : ∀ l, Measurable (q l)) :
      ∀ l, Measurable (D b q l) := phaseModeDerivative_measurable 0 b hq
  have hFB b : modeSourceNorm 2 1 (D b F) ≤ ENNReal.ofReal B := (hD 2 F hF b).trans hFn
  have hFBB b : modeSourceNorm 1 1 (D b (D b F)) ≤ ENNReal.ofReal B :=
    (hD 1 _ (hM b F hF) b).trans (hFB b)
  have hFoo i b : modeSourceNorm 0 1 (D i (D b (D b F))) ≤ ENNReal.ofReal B :=
    (hD 0 _ (hM b _ (hM b F hF)) i).trans (hFBB b)
  have hcut b : (fun ξ => cylinderCut n (g b) (0,ξ)) =ᵐ[volume] D b F 0 := by
    filter_upwards [cylinder_ae_section (cylinderCut_ae n (g b)) 0,hg b] with ξ hξ hgξ
    change _ = phaseModeDerivative 0 b F 0 ξ
    rw [hξ]
    by_cases h : (0,ξ) ∈ cylinderCutSet n
    · rw [indicator_of_mem h,hgξ]
      simp [phaseModeDerivative,auxModeMultiplier,F,h]
    · rw [indicator_of_notMem h]
      simp [phaseModeDerivative,F,h]
  have hcutD (q : ℝ) (v : CylinderL2) (b : Axis) {U : ModeDensity}
      (hv : (fun ξ => cylinderCut n v (0,ξ)) =ᵐ[volume] U 0) :
      (fun ξ => cylinderCut n (cylinderCutDerivative q n b v) (0,ξ)) =ᵐ[volume] D b U 0 := by
    refine (cylinderCutDerivative_density_section q n b v 0).trans ?_
    filter_upwards [hv] with ξ hξ
    simp [D,phaseModeDerivative,auxModeMultiplier,hξ]
  have hRead (x : Space3) (v : CylinderL2) (U : ModeDensity)
      (hu : ∀ l, Measurable (U l)) (hU : modeSourceNorm 0 1 U ≤ ENNReal.ofReal B)
      (hv : (fun ξ => cylinderCut n v (0,ξ)) =ᵐ[volume] U 0) :
      |(carrierCutMeanReadout n x v).re| ≤ N*B := by
    rw [carrierCutMeanReadout_apply, carrierMeanReadout_congr hv]
    refine (Complex.abs_re_le_norm _).trans ?_
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    exact (carrierMeanReadout_enorm_le x (hu 0).aestronglyMeasurable).trans
      (mul_le_mul_right hU _)
  have hVal x b := hRead x (g b) _ (hM b F hF)
    ((modeSourceNorm_order_mono (by decide : 0 ≤ 2) 1 _).trans (hFB b)) (hcut b)
  have hAcc x b := hRead x (cylinderCutDerivative Q n b (g b)) _ (hM b _ (hM b F hF))
    ((modeSourceNorm_order_mono (by decide : 0 ≤ 1) 1 _).trans (hFBB b))
    (hcutD Q (g b) b (hcut b))
  have hGrad x i b := hRead x (cylinderCutDerivative 0 n i (cylinderCutDerivative Q n b (g b))) _
    (hM i _ (hM b _ (hM b F hF))) (hFoo i b)
    (hcutD 0 (cylinderCutDerivative Q n b (g b)) i (hcutD Q (g b) b (hcut b)))
  refine ⟨hVal,?_⟩
  constructor
  · intro x
    simp only [A,carrierRealMean,map_sum,Complex.re_sum]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hAcc x b)).trans_eq
      (by simp [mul_assoc])
  · intro x
    have hPrice (i : Axis) : |carrierRealMean n (fun _ => cylinderCutDerivative 0 n i A) 0 x| ≤
        (Fintype.card Axis : ℝ)*N*B := by
      simp only [A,carrierRealMean,map_sum,Complex.re_sum]
      exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hGrad x i b)).trans_eq
        (by simp [mul_assoc])
    unfold carrierCutRealMeanGradient
    calc
      _ ≤ ∑ i : Axis, ((Fintype.card Axis : ℝ)*N*B) *
          ‖(EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)‖ := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hPrice i) (norm_nonneg _)
      _ = _ := by
        dsimp only [J]
        rw [← Finset.mul_sum]
        ring

end QG.Scalar.Geometry.AuxiliaryPrice
