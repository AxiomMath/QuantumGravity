import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierNormalizedMixedPrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialTransverseTrace

/-! Ordinary cutoff columns and their mixed lifted readouts at the same
order-ten cap. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cutPrice_finite cutDensity_measurable from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
open private cylinderCutDerivative_density_section phaseModeDerivative_congr_section from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialTransverseTrace
open private cylinderEnvelopeDifferentiated_cons_space from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierNormalizedMixedPrices

set_option maxRecDepth 3500
set_option maxHeartbeats 4800000

theorem exists_cylinderCutReadout_liftedMixedJets_le_of_orderTen :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ), 1 ≤ Q →
      ∀ (n : ℕ) (v : CylinderL2) {B : ℝ}, 0 ≤ B →
      eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => cylinderCut n v (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal B →
      ∀ p : Space3 × ℝ,
        let W (v : CylinderL2) (q : Space3 × ℝ) := (cylinderCutReadout n 0 q.2 q.1 v).re
        let Y (v : CylinderL2) := Q⁻¹ * envelopeLiftedD Q (W v) p
        let D := cylinderCutDerivative 0 n
        let C := K * (ε ^ (10 : ℕ))⁻¹ * B
        (|W v p| ≤ C ∧ |Y v| ≤ C) ∧
        (∀ i, |W (D i v) p| ≤ C ∧ |Y (D i v)| ≤ C) ∧
        ∀ i j, |W (D i (D j v)) p| ≤ C ∧ |Y (D i (D j v))| ≤ C := by
  obtain ⟨K,hK,hJet⟩ := exists_realEnvelopeMode_liftedMixedJets_le_of_orderTen
  refine ⟨K,hK,?_⟩
  intro ε hε hε₁ Q hQ n v B hB hCap p W Y D C
  let f : ModeDensity := fun l k => cylinderCut n v (l,k)
  have hf := cutDensity_measurable n v
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hFund (m : ℕ) (I : Fin m → Option Index) (hI : m ≤ 5) (g : CylinderL2)
      (hEq : ∀ l, (fun k => cylinderCut n g (l,k)) =ᵐ[volume] cylinderEnvelopeDifferentiated 1 I f l) :
      |W g p| ≤ C ∧ |Y g| ≤ C := by
    let f₁ : ModeDensity := fun l k => cylinderCut n g (l,k)
    let F := cylinderEnvelopeDifferentiated 1 I f
    have hF : modeSourceNorm 1 1 F < (⊤ : ℝ≥0∞) := by
      rw [← modeSourceNorm_congr_ae hEq]
      exact (cutPrice_finite 1 n g).1
    have hP := hJet hε hε₁ Q hQ hf hB hCap I hI hF p
    have hValue : W g p = realEnvelopeMode F p := by
      simp only [W,realEnvelopeMode,cylinderCutReadout_apply]
      rw [evalMode_congr_ae 0 p.2 p.1 hEq]
    have hDer : Y g = Q⁻¹ * realEnvelopeMode (phaseModeDerivative Q 2 F) p := by
      simp only [Y,W,envelopeLiftedD_cylinderCutReadout,cylinderCutReadout_cutDerivative,realEnvelopeMode]
      rw [evalMode_congr_ae 0 p.2 p.1 (phaseModeDerivative_congr_section Q 2 _ _ hEq)]
    refine ⟨hValue ▸ hP.1,?_⟩
    rw [hDer,abs_mul,abs_of_nonneg (inv_nonneg.mpr hQ₀.le)]
    refine (mul_le_mul_of_nonneg_left hP.2 (inv_nonneg.mpr hQ₀.le)).trans_eq ?_
    dsimp only [C]
    field_simp
  have hBase : cylinderEnvelopeDifferentiated 1 (![] : Fin 0 → Option Index) f = f := by
    funext l k
    simp [cylinderEnvelopeDifferentiated]
  have hOrd (i : Axis) :
      ∀ l, (fun k => cylinderCut n (D i v) (l,k)) =ᵐ[volume] phaseModeDerivative 0 i f l :=
    cylinderCutDerivative_density_section 0 n i v
  refine ⟨hFund 0 ![] (by decide) v (by rw [hBase]; exact fun _ => Filter.EventuallyEq.rfl), ?_, ?_⟩
  · intro i
    refine hFund 1 (Fin.cons (some i.succ) ![]) (by decide) (D i v) ?_
    rw [cylinderEnvelopeDifferentiated_cons_space,hBase]
    exact hOrd i
  · intro i j
    refine hFund 2 (Fin.cons (some i.succ) (Fin.cons (some j.succ) ![])) (by decide) (D i (D j v)) ?_
    rw [cylinderEnvelopeDifferentiated_cons_space,cylinderEnvelopeDifferentiated_cons_space,hBase]
    intro l
    exact (cylinderCutDerivative_density_section 0 n i (D j v) l).trans
      (phaseModeDerivative_congr_section 0 i _ _ (hOrd j) l)

end QG.Scalar.Geometry.AuxiliaryPrice
