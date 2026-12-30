import QG.Scalar.Fields.Newton.Readings.HighPhasePrice
import QG.Scalar.Laboratory.Newton.Flow.NewtonDilatedLow
import QG.Scalar.Laboratory.Newton.Flow.NewtonDilationPairing

/-! Fixed-scale bounds for a pullback by positive phase dilation. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Scattering Geometry.Dirichlet
open QG.Scalar.Geometry (dilatedEnergy)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private abbrev E := ↥freeSpace

private local instance : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace

/-- Dilation at scale at least one preserves the low-frequency support
condition. All transformed estimates are uniform on the inverse image. -/
theorem HighPhasePrice.dilation {Z : Set E} {f : E → ℝ} (hf : HighPhasePrice Z f)
    {s : ℝ} (hs : 1 ≤ s) :
    let D := newtonPhaseDilation (zero_lt_one.trans_le hs)
    HighPhasePrice (D ⁻¹' Z) (fun z => f (D z)) := by
  intro D
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  let Dinv := newtonPhaseDilation (inv_pos.mpr hs₀)
  obtain ⟨hPair, hSmooth, C, hC, hBound, hLow⟩ := hf
  have hRep (z : E) : HasFDerivAt (fun x => f (D x))
      (trialWeakPhasePair (s • Dinv (newtonGradient f (D z)))) z := by
    have h := (newton_dilated_pair hs₀ (hPair (D z))).const_mul s
    simpa only [← mul_assoc, mul_inv_cancel₀ hs₀.ne', one_mul, map_smul] using h
  have hGradient : newtonGradient (fun x => f (D x)) =
      fun z => s • Dinv (newtonGradient f (D z)) :=
    funext fun z => newton_gradient_eq (hRep z)
  have hPullSmooth : ContDiff ℝ ∞ (newtonGradient (fun z => f (D z))) := by
    rw [hGradient]
    exact (Dinv.contDiff.comp (hSmooth.comp D.contDiff)).const_smul s
  let M := s * ‖Dinv‖
  let K := 1 + M + M * ‖D‖ + s ^ 2
  have hM : 0 ≤ M := mul_nonneg hs₀.le (norm_nonneg _)
  have hFactors : 1 ≤ K ∧ M ≤ K ∧ M * ‖D‖ ≤ K ∧ s ^ 2 ≤ K := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [K] <;>
      linarith only [hM, mul_nonneg hM (norm_nonneg D), sq_nonneg s]
  refine ⟨NewtonKernelPair.of_exists (fun z => ⟨_, hRep z⟩), hPullSmooth,
    C * K, mul_nonneg hC (zero_le_one.trans hFactors.1), ?_, ?_⟩
  · intro z hz
    obtain ⟨hValue, hGrad, hDeriv⟩ := hBound (D z) hz
    refine ⟨hValue.trans ?_, ?_, ?_⟩
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left hFactors.1 hC
    · rw [hGradient, norm_smul, Real.norm_of_nonneg hs₀.le]
      calc
        _ ≤ s * (‖Dinv‖ * C) :=
          mul_le_mul_of_nonneg_left ((Dinv.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left hGrad (norm_nonneg _))) hs₀.le
        _ = C * M := by dsimp only [M]; ring
        _ ≤ C * K := mul_le_mul_of_nonneg_left hFactors.2.1 hC
    · have hDiff := (hSmooth.differentiable (by simp) (D z)).hasFDerivAt
      have hD : HasFDerivAt (fun x => s • Dinv (newtonGradient f (D x)))
          (s • Dinv.comp ((fderiv ℝ (newtonGradient f) (D z)).comp D)) z :=
        (Dinv.hasFDerivAt.comp z (hDiff.comp z D.hasFDerivAt)).const_smul s
      rw [hGradient, hD.fderiv, norm_smul, Real.norm_of_nonneg hs₀.le]
      calc
        _ ≤ s * (‖Dinv‖ * (C * ‖D‖)) :=
          mul_le_mul_of_nonneg_left ((Dinv.opNorm_comp_le _).trans
            (mul_le_mul_of_nonneg_left (((fderiv ℝ (newtonGradient f) (D z)).opNorm_comp_le D).trans
              (mul_le_mul_of_nonneg_right hDeriv (norm_nonneg _))) (norm_nonneg _))) hs₀.le
        _ = C * (M * ‖D‖) := by dsimp only [M]; ring
        _ ≤ C * K := mul_le_mul_of_nonneg_left hFactors.2.2.1 hC
  · intro u hu y v hy hw hv hsup hz
    obtain ⟨hY, hYW, hV, hVSupport, hYPoint, hVPoint, hYNorm, hVNorm⟩ :=
      newton_dilated_low hs hu.1 hy hw hv hsup
    let Y := dilatedEnergy s y
    let V := dilatedEnergy s v
    have hYZ : newtonPoint Y ∈ Z := hYPoint.symm ▸ hz
    have hOriginal := hLow hu hY hYW hV hVSupport hYZ
    have hDiff : HasFDerivAt (fun z => f (D z))
        ((fderiv ℝ f (D (newtonPoint y))).comp D) (newtonPoint y) :=
      (hPair (D (newtonPoint y))).differentiableAt.hasFDerivAt.comp (newtonPoint y) D.hasFDerivAt
    refine (show NewtonLowSlope (newtonPoint y) (newtonPoint v) (fun z => f (D z))
      (C * newtonLowPrice u Y V) from ⟨hDiff.differentiableAt, ?_⟩).mono ?_
    · rw [hDiff.fderiv, ContinuousLinearMap.comp_apply, ← hVPoint, ← hYPoint]
      exact hOriginal.2
    · have hRoot : 1 ≤ Real.sqrt s := Real.sqrt_one ▸ Real.sqrt_le_sqrt hs
      have hLead : 1 ≤ s * Real.sqrt s := hs.trans (le_mul_of_one_le_right hs₀.le hRoot)
      have hPrice : newtonLowPrice u Y V ≤ s ^ 2 * newtonLowPrice u y v := by
        let W := normAmp (weightAmp newtonInverseFrequency y)
        calc
          _ = (1 + s * Real.sqrt s * W) * Real.sqrt u * (Real.sqrt s * normAmp v) := by
            rw [newtonLowPrice, hYNorm, hVNorm]
          _ ≤ (s * Real.sqrt s * (1 + W)) * Real.sqrt u * (Real.sqrt s * normAmp v) := by
            have hLead' : 1 + s * Real.sqrt s * W ≤ s * Real.sqrt s * (1 + W) := by
              rw [mul_add, mul_one]
              exact add_le_add hLead le_rfl
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hLead' (Real.sqrt_nonneg u))
              (mul_nonneg (Real.sqrt_nonneg s) (Real.sqrt_nonneg _))
          _ = (s * (Real.sqrt s)^2) * newtonLowPrice u y v := by unfold newtonLowPrice W; ring
          _ = _ := by rw [Real.sq_sqrt hs₀.le, pow_two]
      calc
        C * newtonLowPrice u Y V ≤ C * (s ^ 2 * newtonLowPrice u y v) :=
          mul_le_mul_of_nonneg_left hPrice hC
        _ = (C * s ^ 2) * newtonLowPrice u y v := (mul_assoc _ _ _).symm
        _ ≤ (C * K) * newtonLowPrice u y v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFactors.2.2.2 hC)
            (newton_low_price_nonneg _ _ _)

end QG.Scalar.Fields
