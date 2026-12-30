import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowJets
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanJetPrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanUniformForcing
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealSymmetricFlow

/-! The original uncompressed phase-mean forcing and its ordinary gradient
from order-ten reached caps, the physical rate bootstrap, and the same
unprojected longitudinal entrance. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 3500
set_option maxHeartbeats 7500000

open private cutPrice_finite cutDensity_measurable from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
open private meanCoefficient exists_meanCoefficient_prices from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanCoefficientPrices

/-- At each attained slice the exact uncompressed forcing has value and
ordinary gradient of its normalized phase mean bounded by
`C * (μ ^ 2 + μ * W)`. The real constant is uniform in the carrier,
cutoff, position and attained slice. The Fourier norms use counting
measure on the phase modes times Lebesgue measure in ordinary frequency.
The longitudinal rate uses the original (uncut) entrance gradient. -/
theorem exists_carrierMeanReadout_reachedFlatForcing_majorant_from_frozen_split (c : Constants) :
    ∃ δ Kjet Ktail : ℝ, 0 < δ ∧ 0 ≤ Kjet ∧ 0 ≤ Ktail ∧
      ∀ G : ℝ, 0 ≤ G → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P : ReducedTaylorData c) (s : ℕ),
      ∀ (_hs : 2 ≤ s) (Q : ℝ), 1 ≤ Q → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ {μ L H E A : ℝ}, 0 ≤ μ → 1 ≤ L → L ^ 2 * μ ≤ 1 → L * μ ^ 2 < δ →
        0 ≤ H → 0 ≤ E → 0 ≤ A → Kjet * (A + (ε ^ (10 : ℕ))⁻¹ * max H E) ≤ L →
      ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
        (v₀ : ReducedComponent → CylinderL2) (j : ReducedComponent) (x : Space3)
        {B W : ℝ}, 0 ≤ B → 0 ≤ W →
      let Z := configurationSources s n a u
      let F := fun (k : ReducedRate) (l : ℤ) (ξ : Space3) => cylinderCut n (u (.inr k)) (l,ξ)
      let w := fun (p : Space3 × ℝ) k => realEnvelopeMode (F k) p
      P.Fits s Z →
      (∀ k, ModeConjugateSymmetric (sourceDensity s (a k))) → u.FourierReal →
      (∀ k, u (.inr (((2 : Axis).succ),k)) =
        cylinderCut n (v₀ k) + cylinderCutDerivative Q n 2 (u (.inl k))) →
      (∀ k l, (fun ξ => v₀ k (l,ξ)) =ᵐ[volume] phaseModeDerivative Q 2 (sourceDensity s (a k)) l) →
      (∀ k, eLpNorm (cylinderWeightedMode 4 (fun l ξ => v₀ k (l,ξ))) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal B) →
      Ktail * (1 + (n : ℝ) ^ 2)⁻¹ * B ≤ μ →
      (∀ k, modeSourceNorm 2 1 (sourceDensity s (a k)) ≤ ENNReal.ofReal (A*μ^2)) →
      (∀ k, eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => cylinderCut n (u (.inl k)) (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal (H * μ ^ 2)) →
      (∀ k, eLpNorm (cylinderRescaledMode ε 5 (F k)) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal (E * μ)) →
      (∀ θ k, |w (x,θ) k| ≤ G * μ) →
      (∀ θ i k, |envelopeLineD w (x,θ) i k| ≤ W) →
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      let U := f - ∑ i : Axis, cylinderCutDerivative Q n i (u (.inr (i.succ,j)))
      eLpNorm (cylinderWeightedMode 4 (fun l ξ => U (l,ξ))) 2 phaseFrequencyMeasure < (⊤ : ℝ≥0∞) →
      |(carrierMeanReadout (fun l k => U (l,k)) x).re| ≤ C * (μ ^ 2 + μ * W) ∧
        ‖fderiv ℝ (fun y => (carrierMeanReadout (fun l k => U (l,k)) y).re) x‖ ≤
          C * (μ ^ 2 + μ * W) := by
  obtain ⟨δ₁,K₀,hδ₁,hK₀,hMean⟩ := exists_carrierMeanReadout_reachedFlatForcing_majorant c
  obtain ⟨δ₂,_,hδ₂,_,hCoeff⟩ := exists_meanCoefficient_prices c
  obtain ⟨Jz,hJz,hConfig⟩ := exists_configuration_frozen_low_jets_le
  obtain ⟨Jw,hJw,hJet⟩ := exists_realEnvelopeMode_ordinary_jets_le_of_orderTen
  let Kjet := max Jz Jw
  have hKjet := hJz.trans (le_max_left Jz Jw)
  obtain ⟨Ktail,hKtail,hTail⟩ := exists_longitudinalEntranceTail_value_and_derivative_le
  refine ⟨min δ₁ δ₂,Kjet,Ktail,lt_min hδ₁ hδ₂,hKjet,hKtail,?_⟩
  intro G hG
  let J := G + 2
  let K := max K₀ J
  let C := 3 * (12 * K + 9256 * K ^ 2 + 4632 * K ^ 3)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hK : 0 ≤ K := hK₀.trans (le_max_left _ _)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro P s hs Q hQ ε hε hε₁ μ L H E A hμ hL hScale hSmall hH hE hA hPrice
    n a u v₀ j x B W hB hW Z F w hFit ha hu hFlow hMatch hEntry hTailPrice
    hAprice hZcap hWcap hWval hWder f U hU
  let V₀ (k : ReducedComponent) := sourceDensity s (Z k)
  let z (p : Space3 × ℝ) (k : ReducedComponent) := realEnvelopeMode (V₀ k) p
  have hRad y θ i : z (y,θ) ∈ eball (0 : ReducedComponent → ℝ) (P.radius i) :=
    reducedTaylor_readout_mem_eball_of_fits P s Z hFit 0 θ y i
  let dz (p : Space3 × ℝ) k := realEnvelopeMode (angularModeDerivative (V₀ k)) p
  let m (p : Space3 × ℝ) i b := realEnvelopeMode (phaseModeDerivative 0 i (F (b,j))) p
  let dw (p : Space3 × ℝ) b := realEnvelopeMode (angularModeDerivative (F (b,j))) p
  let X (p : Space3 × ℝ) k := realEnvelopeMode (phaseModeDerivative 0 2 (V₀ k)) p
  let R (p : Space3 × ℝ) k :=
    realEnvelopeMode (phaseModeDerivative Q 2 (sourceDensity s (a k))) p -
      (cylinderCutReadout n 0 p.2 p.1 (v₀ k)).re
  let xz (p : Space3 × ℝ) := X p - R p
  let G₃ (p : Space3 × ℝ) k := w p (((2 : Axis).succ),k)
  let V (p : Space3 × ℝ) := G₃ p - xz p
  have hVm k := sourceDensity_measurable s (Z k)
  have hWm (k : ReducedRate) : ∀ l, Measurable (F k l) := cutDensity_measurable n (u (.inr k))
  have hZ₂ (k : ReducedComponent) : modeSourceNorm 2 1 (V₀ k) < (∞ : ℝ≥0∞) :=
    ((modeSourceNorm_order_mono hs 1 (V₀ k)).trans_eq (modeSourceNorm_sourceDensity s (Z k))).trans_lt enorm_lt_top
  have hZ₁ k := (modeSourceNorm_order_mono (by decide : 1 ≤ 2) 1 (V₀ k)).trans_lt (hZ₂ k)
  have hW₁ k : modeSourceNorm 1 1 (F k) < (∞ : ℝ≥0∞) := (cutPrice_finite 1 n (u (.inr k))).1
  have hW₂ k : modeSourceNorm 2 1 (F k) < (∞ : ℝ≥0∞) := (cutPrice_finite 2 n (u (.inr k))).1
  have hX₁ k := modeSourceNorm_phaseModeDerivative_lt_top 0 2 1 (hVm k) (hZ₂ k)
  have hM₁ i b := modeSourceNorm_phaseModeDerivative_lt_top 0 i 1 (hWm (b,j)) (hW₂ (b,j))
  have hX : ContDiff ℝ 1 X := contDiff_pi.mpr fun k =>
    contDiff_realEnvelopeMode 1 (phaseModeDerivative_measurable 0 2 (hVm k)) (hX₁ k)
  have hRjets k := hTail s n hs Q (a k) (v₀ k) (hMatch k) hB (hEntry k)
  have hR : ContDiff ℝ 1 R := contDiff_pi.mpr fun k => (hRjets k).1
  have hxz : ContDiff ℝ 1 xz := hX.sub hR
  have hz : ContDiff ℝ 1 z := contDiff_pi.mpr fun k => contDiff_realEnvelopeMode 1 (hVm k) (hZ₁ k)
  have hw : ContDiff ℝ 1 w := contDiff_pi.mpr fun k => contDiff_realEnvelopeMode 1 (hWm k) (hW₁ k)
  have hm : ContDiff ℝ 1 m := contDiff_pi.mpr fun i => contDiff_pi.mpr fun b =>
    contDiff_realEnvelopeMode 1 (phaseModeDerivative_measurable 0 i (hWm (b,j))) (hM₁ i b)
  have hG₃ : ContDiff ℝ 1 G₃ := contDiff_pi.mpr fun k => contDiff_pi.mp hw (((2 : Axis).succ),k)
  have hZjet p k := hConfig hε hε₁ Q hQ s n a u k (mul_nonneg hA (sq_nonneg μ))
    (mul_nonneg hH (sq_nonneg μ)) (hAprice k) (hZcap k) p
  have hWjet p k := hJet hε hε₁ (hWm k) (mul_nonneg hE hμ) (hWcap k) p
  have hHL : Jz * (A + (ε ^ (10 : ℕ))⁻¹ * H) ≤ L :=
    (mul_le_mul (le_max_left _ _) (add_le_add_right
      (mul_le_mul_of_nonneg_left (le_max_left H E) (show 0 ≤ (ε^10)⁻¹ by positivity)) _) (by positivity) hKjet).trans hPrice
  have hEL : Jw * (ε ^ (10 : ℕ))⁻¹ * E ≤ L := by
    rw [mul_assoc]
    exact (mul_le_mul (le_max_right _ _) (le_trans
      (mul_le_mul_of_nonneg_left (le_max_right H E) (by positivity))
      (le_add_of_nonneg_left hA)) (by positivity) hKjet).trans hPrice
  have hZbudget : Jz * (A*μ^2 + (ε^10)⁻¹*(H*μ^2)) ≤ L*μ^2 := by
    rw [← mul_assoc _ H,← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hHL (sq_nonneg μ)
  have hZval (p : Space3 × ℝ) : ‖z p‖ ≤ L * μ ^ 2 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => (hZjet p k).1.trans hZbudget
  have hZsmall (p : Space3 × ℝ) : ‖z p‖ < min δ₁ δ₂ := (hZval p).trans_lt hSmall
  have hZd p i : ‖envelopeLineD z p i‖ ≤ L * μ ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
    rw [envelopeLineD_realEnvelopeMode_pi V₀ hVm hZ₁ p i k, Real.norm_eq_abs]
    exact ((hZjet p k).2.1 i).trans hZbudget
  have hMval θ i b : |m (x,θ) i b| ≤ W := by
    change |realEnvelopeMode (phaseModeDerivative 0 i (F (b,j))) (x,θ)| ≤ W
    rw [← envelopeLineD_realEnvelopeMode_pi F hWm hW₁ (x,θ) i (b,j)]
    exact hWder θ i (b,j)
  have hMd θ i a b : |envelopeLineD m (x,θ) i a b| ≤ L * μ := by
    have he := envelopeLineD_realEnvelopeMode_spatialRows (fun r k => phaseModeDerivative 0 r (F (k,j)))
      (fun r k => phaseModeDerivative_measurable 0 r (hWm (k,j))) hM₁ (x,θ) i a b
    change envelopeLineD m (x,θ) i a b = _ at he
    rw [he]
    exact ((hWjet (x,θ) (b,j)).2.2 i a).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hEL hμ)
  have hLμ : L * μ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (show 0 ≤ L by linarith) (sub_nonneg.mpr hL)]) hμ).trans hScale
  have hSmallScale : L * μ ^ 2 ≤ μ := by
    nlinarith [mul_le_mul_of_nonneg_right hLμ hμ]
  have hXval p : ‖X p‖ ≤ μ := by
    refine (pi_norm_le_iff_of_nonneg hμ).mpr fun k => ?_
    exact (((hZjet p k).2.1 2).trans hZbudget).trans hSmallScale
  have hXd p i : ‖envelopeLineD X p i‖ ≤ μ := by
    refine (pi_norm_le_iff_of_nonneg hμ).mpr fun k => ?_
    rw [envelopeLineD_realEnvelopeMode_pi _ (fun k => phaseModeDerivative_measurable 0 2 (hVm k))
      hX₁ p i k, Real.norm_eq_abs]
    exact (((hZjet p k).2.2.2 i 2).trans hZbudget).trans hSmallScale
  have hRval p : ‖R p‖ ≤ μ :=
    (pi_norm_le_iff_of_nonneg hμ).mpr fun k => ((hRjets k).2 p).1.trans hTailPrice
  have hRd p i : ‖envelopeLineD R p i‖ ≤ μ := by
    refine (pi_norm_le_iff_of_nonneg hμ).mpr fun k => ?_
    rw [envelopeLineD_apply (hR.differentiable one_ne_zero p), Real.norm_eq_abs]
    exact (((hRjets k).2 p).2 i).trans hTailPrice
  have hVsplit p : V p = G₃ p - X p + R p := by
    dsimp [V,xz]
    abel
  have hV θ i : ‖V (x,θ)‖ ≤ J * μ ∧ ‖envelopeLineD V (x,θ) i‖ ≤ W + J * μ := by
    have hGv : ‖G₃ (x,θ)‖ ≤ G * μ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => hWval θ (((2 : Axis).succ),k)
    have hGd : ‖envelopeLineD G₃ (x,θ) i‖ ≤ W := by
      refine (pi_norm_le_iff_of_nonneg hW).mpr fun k => ?_
      rw [envelopeLineD_apply (hG₃.differentiable one_ne_zero (x,θ)),
        ← envelopeLineD_apply (hw.differentiable one_ne_zero (x,θ))]
      exact hWder θ i (((2 : Axis).succ),k)
    obtain ⟨hv,hd⟩ := norm_envelope_angular_column_of_compatibility V G₃ X R (x,θ) i hVsplit
      (hG₃.differentiable one_ne_zero _) (hX.differentiable one_ne_zero _) (hR.differentiable one_ne_zero _)
      (L := 1) hGv (by simpa using hXval (x,θ)) (by simpa using hRval (x,θ))
      hGd (by simpa using hXd (x,θ) i) (by simpa using hRd (x,θ) i)
    exact ⟨by simpa [J] using hv, hd.trans (by dsimp [J]; nlinarith)⟩
  obtain ⟨hVal,hRate,hLift,hzθ,hwθ⟩ := carrierReachedMean_envelopeRows s n
    (by omega) Q a u j ha hu
  have hCompat y θ k : Q * dz (y,θ) k = w (y,θ) (((2 : Axis).succ),k) - xz (y,θ) k := by
    simpa only [dz,w,F,cylinderCutReadout_apply,xz,X,R,V₀,Z,realEnvelopeMode,Pi.sub_apply] using
      carrierReachedMean_angular_compatibility s n (by omega) Q θ y a u k (v₀ k) (hFlow k)
  have hA₀ (p : Space3 × ℝ) i b :
      ContDiffAt ℝ 2 (fun q => reducedPrincipalPerturbation q i b) (z p) :=
    (hCoeff (z p) ((hZsmall p).trans_le (min_le_right _ _)) (.inl (i,b))).1
  have hB₀ (p : Space3 × ℝ) i k :
      ContDiffAt ℝ 2 (fun q => reducedQuadratic c q j i k) (z p) :=
    (hCoeff (z p) ((hZsmall p).trans_le (min_le_right _ _)) (.inr (j,i,k))).1
  have hD y b : Continuous (fun θ => fderiv ℝ (fun q => reducedPrincipalPerturbation q 2 b)
      (z (y,θ)) (dz (y,θ))) := by
    have hPhase : Continuous (fun θ : ℝ => (y,θ)) := continuous_const.prodMk continuous_id
    have hCoeffD : Continuous (fun p : Space3 × ℝ =>
        fderiv ℝ (fun q => reducedPrincipalPerturbation q 2 b) (z p)) :=
      continuous_iff_continuousAt.mpr fun p =>
        (((hA₀ p 2 b).fderiv_right (m := 1) (by decide)).continuousAt).comp hz.continuous.continuousAt
    have hdz : Continuous dz := continuous_pi fun k => continuous_realEnvelopeMode_angular (hVm k) (hZ₁ k)
    exact (hCoeffD.comp hPhase).clm_apply (hdz.comp hPhase)
  have hDw y b : Continuous (fun θ => dw (y,θ) b) :=
    (continuous_realEnvelopeMode_angular (hWm (b,j)) (hW₁ (b,j))).comp (continuous_const.prodMk continuous_id)
  have hBaseSmooth : ContDiff ℝ 1
      (fun p : Space3 × ℝ => reducedFlatForcing c (z p) j (w p) (m p)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    simp only [reducedFlatForcing_eq]
    refine (ContDiffAt.sum fun i _ => ContDiffAt.sum fun b _ => ?_).add
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ => ?_)
    · exact (((hA₀ p i b).of_le (by decide)).comp p hz.contDiffAt).mul
        (contDiffAt_pi.mp (contDiffAt_pi.mp hm.contDiffAt i) b)
    · exact (((hB₀ p i k).of_le (by decide)).comp p hz.contDiffAt).mul
        ((contDiffAt_pi.mp hw.contDiffAt i).mul (contDiffAt_pi.mp hw.contDiffAt k))
  have hBase y : Continuous (fun θ => reducedFlatForcing c (z (y,θ)) j (w (y,θ)) (m (y,θ))) :=
    hBaseSmooth.continuous.comp (continuous_const.prodMk continuous_id)
  exact hMean P s n Q a u j x z dz xz w m dw hμ hL hScale hJ hW hFit hz hxz hw hm
    (fun p => (hZsmall p).trans_le (min_le_left _ _)) hRad hVal hRate hLift hzθ hwθ hCompat
    (fun y θ b => (hA₀ (y,θ) 2 b).differentiableAt (by decide)) hD hDw hBase
    (fun θ => hZval (x,θ)) (fun θ => hZd (x,θ))
    (fun θ k => (hWval θ k).trans (mul_le_mul_of_nonneg_right (by dsimp [J]; linarith) hμ))
    hWder hMval hMd (fun θ => (hV θ 2).1) (fun θ i => (hV θ i).2) hU

end QG.Scalar.Geometry.AuxiliaryPrice
