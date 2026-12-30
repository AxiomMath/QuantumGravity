import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierLowerTimeCommutator
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix

/-! Ordinary moment finiteness for the exact time-block coefficients
used in the lower commuted Fourier Leibniz identity. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private eLpNorm_cylinderMode_L1_eq from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

private theorem norm_cylinderEnvelopeEnergySymbol_some_le {ε : ℝ} (hε : |ε| ≤ 1)
    (i : Index) (p : PhaseFrequency) :
    ‖cylinderEnvelopeEnergySymbol ε (some i) p‖ ≤ ‖cylinderEnvelopeSymbol i p‖ := by
  induction i using Fin.cases with
  | zero => exact le_rfl
  | succ i =>
    change ‖(ε : ℂ) * cylinderEnvelopeSymbol i.succ p‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hε

theorem modeSourceNorm_rescaledJet_normalizedCylinderCoefficient_lt_top {ε : ℝ} (hε : |ε| ≤ 1)
    {d s : ℕ} (I : Fin d → Index) (S : Finset (Fin d)) (hS : S.card ≤ s) (A : HarmonicLp 1) :
    modeSourceNorm 0 1 (carrierRescaledEnvelopeJet ε I S
      (fun l ξ => normalizedCylinderCoefficient s A (l,ξ))) < ∞ := by
  let b := normalizedCylinderCoefficient s A
  let f : ModeDensity := fun l ξ => b (l,ξ)
  have hf (l : ℤ) : Measurable (f l) :=
    (Lp.stronglyMeasurable b).measurable.comp (measurable_const.prodMk measurable_id)
  change modeSourceNorm 0 1 (carrierRescaledEnvelopeJet ε I S f) < ∞
  rw [← eLpNorm_cylinderMode_L1_eq _ (carrierRescaledEnvelopeJet_measurable ε I S hf)]
  have hm : Measurable (fun p : PhaseFrequency => carrierRescaledEnvelopeJet ε I S f p.1 p.2) :=
    measurable_from_prod_countable_right (carrierRescaledEnvelopeJet_measurable ε I S hf)
  refine ((eLpNorm_mono (g := cylinderEnvelopeJet I S b) hm.aestronglyMeasurable ?_).trans
    (eLpNorm_cylinderEnvelopeJet_normalizedCoefficient_le s I S hS A)).trans_lt
      (ENNReal.mul_lt_top enorm_lt_top enorm_lt_top)
  intro p
  change ‖(∏ j ∈ S, cylinderEnvelopeEnergySymbol ε (some (I j)) p) * b p‖ ≤
    ‖(∏ j ∈ S, cylinderEnvelopeSymbol (I j) p) * b p‖
  simp only [norm_mul,norm_prod]
  exact mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ =>
      norm_cylinderEnvelopeEnergySymbol_some_le hε (I j) p)) (norm_nonneg _)

theorem modeSourceNorm_rescaledJet_cylinderUndividedTimeTail_lt_top {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ)
    (A : ReducedComponent → HarmonicLp 1) {ε : ℝ} (hε : |ε| ≤ 1) {d : ℕ}
    (I : Fin d → Index) (S : Finset (Fin d)) (hS : S.card ≤ s) (a b : Index) :
    modeSourceNorm 0 1 (carrierRescaledEnvelopeJet ε I S
      (fun l ξ => cylinderUndividedTimeTail P M s A a b (l,ξ))) < ∞ := by
  have hz : modeSourceNorm 0 1 (carrierRescaledEnvelopeJet ε I S
      (fun l ξ => (0 : CylinderL1) (l,ξ))) < ∞ := by
    have hz' : ∀ l, carrierRescaledEnvelopeJet ε I S (fun l ξ => (0 : CylinderL1) (l,ξ)) l
        =ᵐ[volume] fun _ => 0 := fun l =>
      (cylinder_ae_section (Lp.coeFn_zero ℂ 1 phaseFrequencyMeasure) l).mono fun ξ hξ => by
        change (0 : CylinderL1) (l,ξ) = 0 at hξ
        simp only [carrierRescaledEnvelopeJet,hξ,mul_zero]
    rw [modeSourceNorm_congr_ae hz']
    have h0 : (fun (_ : ℤ) (_ : Space3) => (0 : ℂ)) = fun _ _ => (0 : ℂ) * 1 := by simp
    rw [h0,modeSourceNorm_const_mul]
    simp
  induction a using Fin.cases <;> induction b using Fin.cases
  · exact modeSourceNorm_rescaledJet_normalizedCylinderCoefficient_lt_top hε I S hS _
  · exact hz
  · exact hz
  · exact modeSourceNorm_rescaledJet_normalizedCylinderCoefficient_lt_top hε I S hS _

/-- The exact spatial coefficient has the ordinary moments needed by
the ninth-order commuted principal row. -/
theorem modeSourceNorm_rescaledJet_cylinderUndividedSpaceTail_lt_top {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ)
    (A : ReducedComponent → HarmonicLp 1) {ε : ℝ} (hε : |ε| ≤ 1) {d : ℕ}
    (I : Fin d → Index) (S : Finset (Fin d)) (hS : S.card ≤ s) (i : Axis) (a b : Index) :
    modeSourceNorm 0 1 (carrierRescaledEnvelopeJet ε I S
      (fun l ξ => cylinderUndividedSpaceTail P M s A i a b (l,ξ))) < ∞ := by
  induction a using Fin.cases with
  | zero => exact modeSourceNorm_rescaledJet_normalizedCylinderCoefficient_lt_top hε I S hS _
  | succ a =>
    induction b using Fin.cases with
    | zero => exact modeSourceNorm_rescaledJet_normalizedCylinderCoefficient_lt_top hε I S hS _
    | succ b => exact modeSourceNorm_rescaledJet_cylinderUndividedTimeTail_lt_top P M s A hε I S hS 0 1

end QG.Scalar.Geometry.AuxiliaryPrice
