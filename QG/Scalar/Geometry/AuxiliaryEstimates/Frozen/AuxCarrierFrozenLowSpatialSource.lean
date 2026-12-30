import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowJets
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenTransverseRows
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSpatialSourceReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialTransverseTrace

/-! The differentiated transverse forcing on the reached physical slots. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cutPrice_finite cutDensity_measurable from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource

set_option maxRecDepth 3500
set_option maxHeartbeats 2400000

/-- Under the order-ten caps, one ordinary derivative of the actual
transverse longitudinal source costs C μ, uniformly in the point and the
cutoff. The scale condition separates the fixed envelope loss from μ.
The entrance and reached configuration increment use separate prices. -/
theorem exists_reached_spatialLongitudinalSource_le_of_frozen_split (c : Constants) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ G : ℝ, 0 ≤ G → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ), 1 ≤ Q → ∀ (s n : ℕ), 1 ≤ s →
    ∀ (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
      (g₀ : Axis → CylinderL2) (j : ReducedComponent) (p : Space3 × ℝ) (i : Axis) {μ L B H E : ℝ},
      0 ≤ μ → 1 ≤ L → L ^ 2 * μ ≤ 1 → L * μ ^ 2 < δ → 0 ≤ B → 0 ≤ H → 0 ≤ E →
      K * (B + (ε ^ (10 : ℕ))⁻¹ * max H E) ≤ L →
      (∀ b l, (fun ξ => g₀ b (l,ξ)) =ᵐ[volume] phaseModeDerivative Q b (sourceDensity s (a j)) l) →
      (∀ b : Axis, u (.inr (b.succ,j)) =
        cylinderCut n (g₀ b) + cylinderCutDerivative Q n b (u (.inl j))) →
      let Z := fun k => sourceDensity s (configurationSources s n a u k)
      let V := fun (k : ReducedRate) l ξ => cylinderCut n (u (.inr k)) (l,ξ)
      let z q k := realEnvelopeMode (Z k) q
      let w q k := realEnvelopeMode (V k) q
      let m (q : Space3 × ℝ) b k :=
        (cylinderCutReadout n 0 q.2 q.1 (cylinderCutDerivative Q n b (u (.inr (k,j))))).re
      (∀ k, modeSourceNorm 3 1 (sourceDensity s (a k)) ≤ ENNReal.ofReal (B*μ^2)) →
      (∀ k, eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => cylinderCut n (u (.inl k)) (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal (H * μ ^ 2)) →
      (∀ k, eLpNorm (cylinderRescaledMode ε 5 (V k)) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal (E * μ)) →
      (∀ k, |w p k| ≤ G * μ) →
      let R q := reducedLongitudinalSource c (z q) j (w q) (m q)
      DifferentiableAt ℝ R p ∧ |envelopeLineD R p i| ≤ C * μ := by
  obtain ⟨δ,hδ,hSource⟩ := exists_envelopeLineD_reducedLongitudinalSource_le c
  obtain ⟨K₁,hK₁,hJet⟩ := exists_realEnvelopeMode_ordinary_jets_le_of_orderTen
  obtain ⟨K₂,hK₂,hTrace⟩ := exists_reached_spatialTransverseTrace_le_of_frozen_split
  obtain ⟨K₃,hK₃,hConfig⟩ := exists_configuration_frozen_low_jets_le
  let K := max K₁ (max K₂ K₃)
  have hK : 0 ≤ K := hK₁.trans (le_max_left _ _)
  refine ⟨δ,K,hδ,hK,fun G hG => ?_⟩
  obtain ⟨C,hC,hSource⟩ := hSource G hG
  refine ⟨C,hC,?_⟩
  intro ε hε hε₁ Q hQ s n hs a u g₀ j p i μ L B H E hμ hL hScale hSmall hB hH hE hPrice hEntry hFlow
    Z V z w m hBcap hZcap hVcap hW R
  have hL₂ : 1 ≤ L ^ 2 := by nlinarith
  have hμ₁ : μ ≤ 1 := calc
    μ ≤ L ^ 2 * μ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL₂ hμ
    _ ≤ 1 := hScale
  have hPrice' (k X : ℝ) (hX₀ : 0 ≤ X) (hkK : k ≤ K) (hX : X ≤ max H E) :
      k * (B + (ε^10)⁻¹ * X) ≤ L :=
    (mul_le_mul hkK (add_le_add_right (mul_le_mul_of_nonneg_left hX
      (show 0 ≤ (ε^10)⁻¹ by positivity)) B) (by positivity) hK).trans hPrice
  have hKH := hPrice' K₃ H hH ((le_max_right _ _).trans (le_max_right _ _)) (le_max_left _ _)
  have hKE : K₁ * (ε^10)⁻¹ * E ≤ L := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hB) hK₁).trans
      (hPrice' K₁ E hE (le_max_left _ _) (le_max_right _ _))
  have hKT := hPrice' K₂ H hH ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _)
  have hBcap₂ k := (modeSourceNorm_order_mono (by decide : 2 ≤ 3) 1 _).trans (hBcap k)
  have hZm k := sourceDensity_measurable s (configurationSources s n a u k)
  have hVm (k : ReducedRate) : ∀ l, Measurable (V k l) := cutDensity_measurable n (u (.inr k))
  have hZ₁ k : modeSourceNorm 1 1 (Z k) < (∞ : ℝ≥0∞) :=
    ((modeSourceNorm_order_mono hs 1 (Z k)).trans_eq
      (modeSourceNorm_sourceDensity s (configurationSources s n a u k))).trans_lt enorm_lt_top
  have hV₁ k : modeSourceNorm 1 1 (V k) < (∞ : ℝ≥0∞) := (cutPrice_finite 1 n (u (.inr k))).1
  have hz := contDiff_pi.mpr (fun k => contDiff_realEnvelopeMode 1 (hZm k) (hZ₁ k))
  have hw := contDiff_pi.mpr (fun k => contDiff_realEnvelopeMode 1 (hVm k) (hV₁ k))
  have hm : ContDiff ℝ 1 m := contDiff_pi.mpr fun b => contDiff_pi.mpr fun k =>
    contDiff_cylinderCutReadout_unshifted n 1 (cylinderCutDerivative Q n b (u (.inr (k,j))))
  have hZjet k := hConfig hε hε₁ Q hQ s n a u k (mul_nonneg hB (sq_nonneg μ))
    (mul_nonneg hH (sq_nonneg μ)) (hBcap₂ k) (hZcap k) p
  have hZprice : K₃ * (B*μ^2+(ε^10)⁻¹*(H*μ^2)) ≤ L*μ^2 := by
    rw [← mul_assoc _ H,← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hKH (sq_nonneg μ)
  have hVjet k := hJet hε hε₁ (hVm k) (mul_nonneg hE hμ) (hVcap k) p
  have hZ : ‖z p‖ ≤ L * μ ^ 2 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k =>
    (hZjet k).1.trans hZprice
  have hZd : ‖envelopeLineD z p i‖ ≤ L * μ ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
    rw [envelopeLineD_realEnvelopeMode_pi Z hZm hZ₁ p i k, Real.norm_eq_abs]
    exact ((hZjet k).2.1 i).trans hZprice
  have hWd k : |envelopeLineD w p i k| ≤ L * μ := by
    rw [envelopeLineD_realEnvelopeMode_pi V hVm hV₁ p i k]
    exact ((hVjet k).2.1 i).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hKE hμ)
  let m₀ (q : Space3 × ℝ) b k := realEnvelopeMode (phaseModeDerivative 0 b (V (k,j))) q
  have hm₀ : ContDiff ℝ 1 m₀ := contDiff_pi.mpr fun b => contDiff_pi.mpr fun k =>
    contDiff_realEnvelopeMode 1 (phaseModeDerivative_measurable 0 b (hVm (k,j)))
      (modeSourceNorm_phaseModeDerivative_lt_top 0 b 1 (hVm (k,j))
        (cutPrice_finite 2 n (u (.inr (k,j)))).1)
  have hMfun b k (hb : b ≠ 2) : (fun q => m q b k) = fun q => m₀ q b k := by
    funext q
    change (cylinderCutReadout n 0 q.2 q.1 (cylinderCutDerivative Q n b (u (.inr (k,j))))).re = _
    rw [cylinderCutDerivative_transverse_eq_ordinary Q n b hb,cylinderCutReadout_cutDerivative]
    rfl
  have hM b k (hb : b ≠ 2) : |m p b k| ≤ L * μ := by
    have he := congrFun (hMfun b k hb) p
    rw [he]
    exact ((hVjet (k,j)).2.1 b).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hKE hμ)
  have hDiffM (N : Space3 × ℝ → Axis → Index → ℝ) (hN : DifferentiableAt ℝ N p) (b : Axis) (k : Index) :
      envelopeLineD N p i b k = envelopeLineD (fun q => N q b k) p i := by
    rw [envelopeLineD_apply hN, envelopeLineD_apply (differentiableAt_pi.mp hN b)]
  have hMd b k (hb : b ≠ 2) : |envelopeLineD m p i b k| ≤ L * μ := by
    rw [hDiffM m (hm.differentiable one_ne_zero p), hMfun b k hb,
      ← hDiffM m₀ (hm₀.differentiable one_ne_zero p)]
    have he := envelopeLineD_realEnvelopeMode_spatialRows
      (fun b' k' => phaseModeDerivative 0 b' (V (k',j)))
      (fun b' k' => phaseModeDerivative_measurable 0 b' (hVm (k',j)))
      (fun b' k' => modeSourceNorm_phaseModeDerivative_lt_top 0 b' 1 (hVm (k',j))
        (cutPrice_finite 2 n (u (.inr (k',j)))).1) p i b k
    change envelopeLineD m₀ p i b k = _ at he
    rw [he]
    exact ((hVjet (k,j)).2.2 i b).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hKE hμ)
  have hFlat b (hb : b ≠ 2) : |envelopeLineD m p i b b.succ| ≤ L * μ ^ 2 := by
    rw [hDiffM m (hm.differentiable one_ne_zero p)]
    refine (hTrace hε hε₁ Q n b i hb (sourceDensity s (a j)) (g₀ b) (u (.inl j))
      (u (.inr (b.succ,j))) (mul_nonneg hB (sq_nonneg μ)) (mul_nonneg hH (sq_nonneg μ))
      (sourceDensity_measurable s (a j)) (hEntry b) (hFlow b) (hBcap j) (hZcap j) p).trans ?_
    rw [← mul_assoc _ H,← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hKT (sq_nonneg μ)
  obtain ⟨hR,hB⟩ := hSource j p i z w m hμ hμ₁ hL (hZ.trans_lt hSmall) hZ hZd
    (hz.differentiable one_ne_zero p) (hw.differentiable one_ne_zero p)
    (hm.differentiable one_ne_zero p) hW hWd hM hMd hFlat
  exact ⟨hR,hB.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right hScale hμ]) hC)⟩

end QG.Scalar.Geometry.AuxiliaryPrice
