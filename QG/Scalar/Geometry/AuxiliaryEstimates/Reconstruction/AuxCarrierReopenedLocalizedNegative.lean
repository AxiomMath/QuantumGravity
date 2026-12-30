import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedNonzeroRate
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedReducedInputs
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderLocalizedInitial
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierDividedTameProduct

/-! The literal localized entrance supplies the nonzero-phase part of the
order-ten divided rate. The exact zero harmonic is isolated in the same
norm used in the signed configuration Duhamel estimate. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierBump_mode_norm_eq cutoff_norm_lt_top
  from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderLocalizedInitial
open private rescaledCylinder_le_ordinary enorm_cylinderCutRescaledWeight_cos_sub_le
  enorm_cylinderCutRescaledWeight_sine_cut_le
  from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderWaveBudget
open private carrierNonzeroMode_measurable from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedNonzeroRate
open private sourceToCylinder_mode_ae from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierProjectedEntrance

private theorem reopened_localCarrierMode_price_uniform {rIn rOut : ℝ}
    (hIn : 0 < rIn) (hOut : rIn < rOut) (s : ℕ) :
    ∃ K < (∞ : ℝ≥0∞), ∀ (o : Space3) (β : ContDiffBump o),
      β.rIn = rIn → β.rOut = rOut →
      ∀ {p : ℝ≥0∞}, p = 1 ∨ p = 2 → ∀ {f : ModeDensity}, (∀ l, Measurable (f l)) →
        modeSourceNorm s p (localCarrierMode (carrierBumpFourier β) f) ≤ K * modeSourceNorm s p f := by
  let β₀ : ContDiffBump (0 : Space3) := ⟨rIn, rOut, hIn, hOut⟩
  let K := normalizedProductConstant s * modeSourceNorm s 1 (spatialCutMode (carrierBumpFourier β₀))
  have hK : K < ∞ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top) (cutoff_norm_lt_top β₀ s 1)
  refine ⟨K,hK,fun o β hβIn hβOut p hp f hf => ?_⟩
  exact (localCarrierMode_L1_right hp (carrierBumpFourier β).continuous.measurable hf).trans_eq (by
    rw [← mul_assoc, carrierBump_mode_norm_eq β β₀ hβIn hβOut])

private theorem divided_rescaled_le_modeSourceNorm {ε : ℝ} (hε : |ε| ≤ 1) (m : ℕ)
    {f : ModeDensity} (hf : ∀ l, Measurable (f l)) :
    eLpNorm (cylinderRescaledMode ε m f) 2 phaseFrequencyMeasure ≤ modeSourceNorm (2*m) 2 f :=
  (rescaledCylinder_le_ordinary hε m hf).trans (cylinderL2_le_modeSourceNorm_two m hf)

private theorem reopened_divided_split_le {f : ModeDensity} (hf : ∀ l, Measurable (f l))
    {Q ε : ℝ} (hQ : 0 < Q) (hε : |ε| ≤ 1) (m : ℕ) :
    eLpNorm (cylinderRescaledMode ε m (carrierDividedMode Q f)) 2 phaseFrequencyMeasure ≤
      eLpNorm (cylinderRescaledMode ε m (carrierDividedMode Q (carrierMeanMode f))) 2 phaseFrequencyMeasure +
        ENNReal.ofReal (2 / Q) * modeSourceNorm (2*m+1) 2 f := by
  have hsplit : cylinderRescaledMode ε m (carrierDividedMode Q f) =
      cylinderRescaledMode ε m (carrierDividedMode Q (carrierMeanMode f)) +
        cylinderRescaledMode ε m (carrierDividedMode Q (carrierNonzeroMode f)) := by
    funext p
    by_cases h : p.1 = 0 <;>
      simp [cylinderRescaledMode, carrierDividedMode, carrierMeanMode, carrierNonzeroMode, h]
  have hNonzero := carrierDividedMode_measurable Q (carrierNonzeroMode_measurable hf)
  rw [hsplit]
  refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add_right ?_ _)
  exact (divided_rescaled_le_modeSourceNorm hε m hNonzero).trans
    (modeSourceNorm_divided_nonzero_le hQ (2*m) 2 hf)

/-- Localize the exact time-rate entry and package its actual cylindrical L²
representative. The nonzero-harmonic contribution to the negative-order
norm is uniform in the centre and in the Galerkin cutoff. The first term
is the zero harmonic of the same localized representative. -/
theorem exists_reopenedLocalized_divided_cut_rate_le {rIn rOut : ℝ}
    (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ K < (∞ : ℝ≥0∞), ∀ (o : Space3) (β : ContDiffBump o),
      β.rIn = rIn → β.rOut = rOut →
      ∀ {c : Constants} {Q t τ : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux}
        {B W : ℝ≥0∞} (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W)
        (_hW : W < ∞) (j : ReducedComponent), 0 < Q →
      let G := localCarrierMode (carrierBumpFourier β) (E.rate (0,j))
      ∃ g : CylinderL2,
        (⇑g =ᵐ[phaseFrequencyMeasure] fun p => G p.1 p.2) ∧
        (∀ θ x, evalMode Q (fun l ξ => g (l,ξ)) θ x =
          (β x : ℂ) * (d4 (carrierField (E.extension θ) j) 0 (τ,x) : ℂ)) ∧
        ∀ ε : ℝ, |ε| ≤ 1 → ∀ m : ℕ, 2*m+1 ≤ 20 → ∀ n : ℕ,
          carrierDividedRescaledNorm ε Q m (cylinderCut n g) ≤
            eLpNorm (cylinderRescaledMode ε m (carrierDividedMode Q (carrierMeanMode G)))
              2 phaseFrequencyMeasure + ENNReal.ofReal (2 / Q) * (K * W) := by
  obtain ⟨K,hK,hLocal⟩ := reopened_localCarrierMode_price_uniform hIn hOut 20
  refine ⟨K,hK,?_⟩
  intro o β hβIn hβOut c Q t τ v Z a B W E hW j hQ G
  let χ := carrierBumpFourier β
  have hχ := χ.continuous.measurable
  have hF := E.rate_measurable (0,j)
  have hG : ∀ l, Measurable (G l) := localCarrierMode_measurable hχ hF
  have hBound (p : ℝ≥0∞) (hp : p = 1 ∨ p = 2) : modeSourceNorm 20 p G ≤ K * W :=
    (hLocal o β hβIn hβOut hp hF).trans (mul_le_mul_right (E.rate_bound _ _ hp) _)
  have hG₂ : modeSourceNorm 20 2 G < ∞ := (hBound 2 (Or.inr rfl)).trans_lt (ENNReal.mul_lt_top hK hW)
  let g := sourceToCylinder 20 (sourceOfMode hG₂)
  have hg : ⇑g =ᵐ[phaseFrequencyMeasure] fun p => G p.1 p.2 :=
    sourceToCylinder_mode_ae 20 hG hG₂
  refine ⟨g,hg,?_,?_⟩
  · intro θ x
    rw [evalMode_congr_ae Q θ x (cylinder_ae_section hg),
      evalMode_localCarrierMode β hF ((E.rate_bound _ 1 (Or.inl rfl)).trans_lt hW),
      E.rate_read]
  · intro ε hε m hm n
    apply (carrierDividedRescaledNorm_cut_le ε Q m n g).trans
    have he : cylinderRescaledMode ε m (carrierDividedMode Q (fun l ξ => g (l,ξ))) =ᵐ[phaseFrequencyMeasure]
        cylinderRescaledMode ε m (carrierDividedMode Q G) :=
      hg.mono fun p hp => by simp [cylinderRescaledMode, carrierDividedMode, hp]
    rw [carrierDividedRescaledNorm, eLpNorm_congr_ae he]
    exact (reopened_divided_split_le hG hQ hε m).trans
      (add_le_add_right (mul_le_mul_right
        ((modeSourceNorm_order_mono hm 2 G).trans (hBound 2 (Or.inr rfl))) _) _)

/-- The homogeneous increment on the actual cutoff only needs the direct
rescaled configuration and divided velocity norms. -/
theorem reopened_homogeneous_increment_le (ε : ℝ) (m n : ℕ) (Q t : ℝ) (z v : CylinderL2) :
    ‖cylinderCutRescaledWeight ε m n (cylinderCutWaveCos Q n t (cylinderCut n z) -
      cylinderCut n z + cylinderCutWaveSine Q n t (cylinderCut n v))‖ₑ ≤
        2 * eLpNorm (cylinderRescaledMode ε m (fun l ξ => z (l,ξ))) 2 phaseFrequencyMeasure +
        ENNReal.ofReal (1 + |t|) * carrierDividedRescaledNorm ε Q m v := by
  rw [map_add]
  exact (enorm_add_le _ _).trans (add_le_add
    (enorm_cylinderCutRescaledWeight_cos_sub_le ε m n Q t z)
    (enorm_cylinderCutRescaledWeight_sine_cut_le ε m n Q t v))

end QG.Scalar.Geometry.AuxiliaryPrice
