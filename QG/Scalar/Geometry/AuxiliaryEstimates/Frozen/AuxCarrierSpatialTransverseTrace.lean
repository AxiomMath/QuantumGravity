import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialCharacteristicRows
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanJetPrices

/-! The flat transverse term in the differentiated longitudinal source
uses three ordinary configuration derivatives on the projected carrier. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private abs_realEnvelopeMode_le from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanJetPrices
open private cutDensity_measurable cylinder_ae_of_sections from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource

open private cylinderCutDerivative_cut_input from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix

set_option maxRecDepth 3500
set_option maxHeartbeats 2200000

private theorem transverse_phaseModeDerivative (Q : ℝ) (a : Axis) (ha : a ≠ 2)
    (f : ModeDensity) : phaseModeDerivative Q a f = phaseModeDerivative 0 a f := by
  funext l k
  simp [phaseModeDerivative, auxModeMultiplier, kr, ha]

private theorem cylinderCutDerivative_density_section (Q : ℝ) (n : ℕ)
    (i : Axis) (v : CylinderL2) (l : ℤ) :
    (fun k => cylinderCut n (cylinderCutDerivative Q n i v) (l,k)) =ᵐ[volume]
      phaseModeDerivative Q i (fun l k => cylinderCut n v (l,k)) l := by
  rw [cylinderCut_cutDerivative]
  filter_upwards [cylinder_ae_section (cylinderCutDerivative_ae Q n i v) l,
    cylinder_ae_section (cylinderCut_ae n v) l] with k hD hP
  by_cases hk : (l,k) ∈ cylinderCutSet n
  · rw [Set.indicator_of_mem hk] at hD hP
    simpa only [phaseModeDerivative, hP] using hD
  · rw [Set.indicator_of_notMem hk] at hD hP
    simp only [phaseModeDerivative, hP, mul_zero, hD]

private theorem phaseModeDerivative_congr_section (Q : ℝ) (i : Axis) (f g : ModeDensity)
    (h : ∀ l, f l =ᵐ[volume] g l) (l : ℤ) :
    phaseModeDerivative Q i f l =ᵐ[volume] phaseModeDerivative Q i g l :=
  (h l).mono fun k hk => by simp only [phaseModeDerivative, hk]

/-- On a fixed order-ten configuration cap, the ordinary derivative of
the transverse diagonal row costs three ordinary configuration jets.
The transverse assumption removes the carrier multiplier identically. -/
theorem exists_abs_spatialTransverseTrace_le_of_orderTen :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ (Q : ℝ) (n : ℕ) (a i : Axis), a ≠ 2 →
      ∀ (v : CylinderL2) {B : ℝ}, 0 ≤ B →
      eLpNorm (cylinderRescaledMode ε 5 (fun l k => cylinderCut n v (l,k)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal B →
      ∀ p : Space3 × ℝ,
      |envelopeLineD (fun q => (cylinderCutReadout n 0 q.2 q.1
        (cylinderCutDerivative Q n a (cylinderCutDerivative Q n a v))).re) p i| ≤
        K * (ε ^ (10 : ℕ))⁻¹ * B := by
  obtain ⟨K,hK,hJet⟩ := exists_evalMode_unscaled_jet_le_of_orderTen
  refine ⟨K.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro ε hε hε₁ Q n a i ha v B hB hCap p
  rw [envelopeLineD_cylinderCutReadout, cylinderCutReadout_cutDerivative]
  let f : ModeDensity := fun l k => cylinderCut n v (l,k)
  let f₁ : ModeDensity := fun l k => cylinderCut n (cylinderCutDerivative Q n a v) (l,k)
  let f₂ : ModeDensity := fun l k =>
    cylinderCut n (cylinderCutDerivative Q n a (cylinderCutDerivative Q n a v)) (l,k)
  have h₁ : ∀ l, f₁ l =ᵐ[volume] phaseModeDerivative 0 a f l := by
    intro l
    rw [← transverse_phaseModeDerivative Q a ha]
    exact cylinderCutDerivative_density_section Q n a v l
  have h₂ : ∀ l, f₂ l =ᵐ[volume] phaseModeDerivative 0 a (phaseModeDerivative 0 a f) l := by
    intro l
    have h := cylinderCutDerivative_density_section Q n a (cylinderCutDerivative Q n a v) l
    rw [transverse_phaseModeDerivative Q a ha] at h
    exact h.trans (phaseModeDerivative_congr_section 0 a _ _ h₁ l)
  have he : cylinderEnvelopeDifferentiated 1 ![some i.succ,some a.succ,some a.succ] f =
      phaseModeDerivative 0 i (phaseModeDerivative 0 a (phaseModeDerivative 0 a f)) := by
    funext l k
    simp [cylinderEnvelopeDifferentiated,cylinderEnvelopeEnergySymbol,cylinderEnvelopeSymbol,
      phaseModeDerivative, Fin.prod_univ_three, mul_assoc]
  rw [evalMode_congr_ae 0 p.2 p.1 (phaseModeDerivative_congr_section 0 i _ _ h₂), ← he]
  apply abs_realEnvelopeMode_le p (by positivity)
  have h := (hJet hε hε₁ (cutDensity_measurable n v) (by decide : 3 ≤ 6)
    ![some i.succ,some a.succ,some a.succ] 0 p.2 p.1).trans (mul_le_mul' le_rfl hCap)
  rwa [← ENNReal.ofReal_toReal hK.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity)] at h

/-- Restricting the reached full configuration to the original cutoff
does not increase its rescaled norm when the uncut entrance and the
evolved increments are supplied by the same configuration density. -/
theorem cylinderCut_configuration_rescaled_le
    (s n : ℕ) (ε : ℝ) (r : ℕ) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (z₀ : CylinderL2) (j : ReducedComponent)
    (hEntry : ⇑z₀ =ᵐ[phaseFrequencyMeasure] fun p => sourceDensity s (a j) p.1 p.2) :
    eLpNorm (cylinderRescaledMode ε r (fun l k => cylinderCut n (z₀ + u (.inl j)) (l,k)))
      2 phaseFrequencyMeasure ≤
    eLpNorm (cylinderRescaledMode ε r (sourceDensity s (configurationSources s n a u j)))
      2 phaseFrequencyMeasure := by
  let w := u (.inl j)
  let Z := sourceDensity s (configurationSources s n a u j)
  have hConf l : Z l =ᵐ[volume]
      (fun k => sourceDensity s (a j) l k + cylinderCut n w (l,k)) := by
    exact (sourceDensity_add s _ _ l).trans
      ((cylinderCutToSource_density s n (Or.inl rfl) w l).mono fun k hk => by
        change sourceDensity s (a j) l k + _ = _
        rw [hk])
  have hConfPair : (fun p : PhaseFrequency => Z p.1 p.2) =ᵐ[phaseFrequencyMeasure]
      (fun p => sourceDensity s (a j) p.1 p.2 + cylinderCut n w p) :=
    cylinder_ae_of_sections
      (measurable_from_prod_countable_right (sourceDensity_measurable s (configurationSources s n a u j)))
      ((measurable_from_prod_countable_right (sourceDensity_measurable s (a j))).add
        (Lp.stronglyMeasurable (cylinderCut n w)).measurable) hConf
  refine eLpNorm_mono_ae (cylinderRescaledMode_measurable ε r (cutDensity_measurable n (z₀ + w))).aestronglyMeasurable ?_
  filter_upwards [cylinderCut_ae n (z₀ + w), Lp.coeFn_add z₀ w, cylinderCut_ae n w, hConfPair, hEntry]
      with p hCut hSum hW hZ hZ₀
  change ‖cylinderRescaledMode ε r (fun l k => cylinderCut n (z₀ + w) (l,k)) p‖ ≤
    ‖cylinderRescaledMode ε r Z p‖
  by_cases hp : p ∈ cylinderCutSet n
  · rw [Set.indicator_of_mem hp] at hCut hW
    simp only [cylinderRescaledMode, hCut, hSum, Pi.add_apply, hZ, hW, hZ₀, le_refl]
  · rw [Set.indicator_of_notMem hp] at hCut
    simp only [cylinderRescaledMode, hCut, mul_zero, norm_zero, norm_nonneg]

theorem cylinderCutDerivative_transverse_eq_ordinary (Q : ℝ) (n : ℕ) (a : Axis)
    (ha : a ≠ 2) (v : CylinderL2) :
    cylinderCutDerivative Q n a v = cylinderCutDerivative 0 n a v := by
  apply Lp.ext
  filter_upwards [cylinderCutDerivative_ae Q n a v, cylinderCutDerivative_ae 0 n a v] with p hQ hOrd
  rw [hQ,hOrd]
  congr 1
  funext q
  simp [auxModeMultiplier, kr, ha]

/-- The attained transverse diagonal rate uses the compatible projected
configuration column. The order-ten cap is on the actual configuration
with its uncut entrance, so the resulting estimate is uniform in n. -/
theorem exists_reached_spatialTransverseTrace_le_of_orderTen :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ (Q : ℝ) (s n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
        (z₀ : CylinderL2) (j : ReducedComponent) (a₁ i : Axis), a₁ ≠ 2 →
      (⇑z₀ =ᵐ[phaseFrequencyMeasure] fun p => sourceDensity s (a j) p.1 p.2) →
      u (.inr (a₁.succ,j)) = cylinderCutDerivative Q n a₁ (cylinderCut n z₀ + u (.inl j)) →
      ∀ {B : ℝ}, 0 ≤ B →
      eLpNorm (cylinderRescaledMode ε 5 (sourceDensity s (configurationSources s n a u j)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal B →
      ∀ p : Space3 × ℝ,
      |envelopeLineD (fun q => (cylinderCutReadout n 0 q.2 q.1
        (cylinderCutDerivative Q n a₁ (u (.inr (a₁.succ,j))))).re) p i| ≤
        K * (ε ^ (10 : ℕ))⁻¹ * B := by
  obtain ⟨K,hK,hJet⟩ := exists_abs_spatialTransverseTrace_le_of_orderTen
  refine ⟨K,hK,?_⟩
  intro ε hε hε₁ Q s n a u z₀ j a₁ i ha hEntry hFlow B hB hCap p
  let v := z₀ + u (.inl j)
  have hCapCut := (cylinderCut_configuration_rescaled_le s n ε 5 a u z₀ j hEntry).trans hCap
  have hSlot : cylinderCutDerivative Q n a₁ (cylinderCut n z₀ + u (.inl j)) =
      cylinderCutDerivative Q n a₁ v := by
    rw [map_add, cylinderCutDerivative_cut_input, ← map_add]
  rw [hFlow, hSlot]
  exact hJet hε hε₁ Q n a₁ i ha v hB hCapCut p

end QG.Scalar.Geometry.AuxiliaryPrice
