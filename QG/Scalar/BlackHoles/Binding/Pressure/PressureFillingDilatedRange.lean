import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCentreClamp
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation

/-! The selected filling range at the exactly prescribed centre after
one common dilation of all its occupation columns. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Spectral Set

namespace QG.Scalar.Binding.PressureFillingDilatedRange

open QG.Canonical.BodyPlacement (Supported RotationSinglet)
open PressureFillingNeutralSpectral (momentumFrequency)
open PressureFillingNeutralFilter (bodyMomentum)
open PressureFillingEnergyFilter (energyDeviation)
open PressureFillingCentreClamp (clipCentre clipCentre_mem energy_graph_clipCentre)
open PressureFillingDilation

variable {c : Constants} (x : Realized c) {H : Hilbert}

/-- Clamping inside the supported interval and then multiplying all
ordinary momenta by the same factor centres the original range at
`target`. The two RMS bounds change by at most `target / lo`. -/
theorem exists_dilated_kinetic_range_positive (U : Iso H x.H) {A lo hi e target M : ℝ}
    (hlo : 0 < lo) (hInterval : lo ≤ hi) (hT : 0 < target) (hM : 0 ≤ M)
    (hEnergy : ∀ u, Supported x (U u) (fun _ k _ => BH.Body.energy c k ∈ Icc lo hi))
    (hGraph : ∀ u : H.E, ∃ (d : x.H.E) (p : Axis → x.H.E),
      Graph (x.F.charge.mult (energyDeviation c A e)) (U u) d ∧
      (∀ j, Graph (x.F.charge.mult (bodyMomentum A j ∘ momentumFrequency (c := c))) (U u) (p j)) ∧
      ‖d‖ ^ 2 + ∑ j, ‖p j‖ ^ 2 ≤ M * ‖u‖ ^ 2) :
    ∃ s ∈ Icc (target / hi) (target / lo), s * clipCentre lo hi e = target ∧
      ∀ u : H.E, ∃ (d : x.H.E) (p : Axis → x.H.E),
        Graph (x.F.charge.mult (energyDeviation c A target)) (momentumDilation x s (U u)) d ∧
        (∀ j, Graph (x.F.charge.mult (bodyMomentum A j ∘ momentumFrequency (c := c)))
          (momentumDilation x s (U u)) (p j)) ∧
        ‖d‖ ^ 2 + ∑ j, ‖p j‖ ^ 2 ≤ ((target / lo) ^ 2 * M) * ‖u‖ ^ 2 := by
  let e' := clipCentre lo hi e
  have hE' := clipCentre_mem hInterval e
  have hpos : 0 < e' := hlo.trans_le hE'.1
  let s := target / e'
  have hs : 0 < s := div_pos hT hpos
  have hScale : s ∈ Icc (target / hi) (target / lo) :=
    ⟨div_le_div_of_nonneg_left hT.le hpos hE'.2, div_le_div_of_nonneg_left hT.le hlo hE'.1⟩
  have hEq : s * e' = target := div_mul_cancel₀ _ hpos.ne'
  refine ⟨s, hScale, hEq, ?_⟩
  intro u
  obtain ⟨d, p, hD, hP, hMoment⟩ := hGraph u
  obtain ⟨d', hD', hd'⟩ := energy_graph_clipCentre x (hEnergy u) hD
  have hCentre := dilation_energy_graph x hs hD'
  change Graph (x.F.charge.mult (energyDeviation c A (s * e')))
    (momentumDilation x s (U u)) ((s : ℂ) • momentumDilation x s d') at hCentre
  rw [hEq] at hCentre
  refine ⟨(s : ℂ) • momentumDilation x s d', fun j => (s : ℂ) • momentumDilation x s (p j),
    hCentre, fun j => dilation_momentum_graph x hs (hP j), ?_⟩
  simp only [dilation_read_norm x hs, mul_pow, ← Finset.mul_sum, ← mul_add]
  calc
    _ ≤ s ^ 2 * (‖d‖ ^ 2 + ∑ j, ‖p j‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hd' _) le_rfl) (sq_nonneg _)
    _ ≤ s ^ 2 * (M * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hMoment (sq_nonneg _)
    _ ≤ ((target / lo) ^ 2 * M) * ‖u‖ ^ 2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hScale.2 _) (mul_nonneg hM (sq_nonneg _))

/-- The centre always determines a contraction of positions when the target lies at or above the kinetic interval. -/
theorem exists_dilated_kinetic_range (U : Iso H x.H) {A lo hi e target M : ℝ}
    (hlo : 0 < lo) (hInterval : lo ≤ hi) (hTarget : hi ≤ target) (hM : 0 ≤ M)
    (hEnergy : ∀ u, Supported x (U u) (fun _ k _ => BH.Body.energy c k ∈ Icc lo hi))
    (hGraph : ∀ u : H.E, ∃ (d : x.H.E) (p : Axis → x.H.E),
      Graph (x.F.charge.mult (energyDeviation c A e)) (U u) d ∧
      (∀ j, Graph (x.F.charge.mult (bodyMomentum A j ∘ momentumFrequency (c := c))) (U u) (p j)) ∧
      ‖d‖ ^ 2 + ∑ j, ‖p j‖ ^ 2 ≤ M * ‖u‖ ^ 2) :
    ∃ s ∈ Icc 1 (target / lo), s * clipCentre lo hi e = target ∧
      ∀ u : H.E, ∃ (d : x.H.E) (p : Axis → x.H.E),
        Graph (x.F.charge.mult (energyDeviation c A target)) (momentumDilation x s (U u)) d ∧
        (∀ j, Graph (x.F.charge.mult (bodyMomentum A j ∘ momentumFrequency (c := c)))
          (momentumDilation x s (U u)) (p j)) ∧
        ‖d‖ ^ 2 + ∑ j, ‖p j‖ ^ 2 ≤ ((target / lo) ^ 2 * M) * ‖u‖ ^ 2 := by
  have hT : 0 < target := (hlo.trans_le hInterval).trans_le hTarget
  obtain ⟨s, hs, hc, hScaled⟩ :=
    exists_dilated_kinetic_range_positive x U hlo hInterval hT hM hEnergy hGraph
  have hs₁ : 1 ≤ s := ((one_le_div (hlo.trans_le hInterval)).mpr hTarget).trans hs.1
  exact ⟨s, ⟨hs₁, hs.2⟩, hc, hScaled⟩

end QG.Scalar.Binding.PressureFillingDilatedRange
