import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilatedRange
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWindowPolar

/-! A common dilation and smooth shell, with exact support and a bounded
coefficient inverse on the selected physical singlet range. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Spectral Set

namespace QG.Scalar.Binding.PressureFillingAttainedRange

open QG.Canonical.BodyPlacement (Supported RotationSinglet)
open PressureFillingNeutralSpectral (momentumFrequency)
open PressureFillingNeutralFilter (bodyMomentum)
open PressureFillingEnergyFilter (energyDeviation)
open PressureFillingCentreClamp (clipCentre)
open PressureFillingDilation (momentumDilation dilation_supported dilation_singlet)
open PressureFillingDilatedRange (exists_dilated_kinetic_range_positive)
open PressureFillingFinalWindow (windowOp windowOp_error_of_moment)
open PressureFillingWindowPolar (windowOp_polar)

variable {c : Constants} (x : Realized c) {H : Hilbert}

/-- Clamp the preliminary centre, rescale all momenta by the same
positive dilation, then cut the physical kinetic shell. The normalized
isometry has exactly the same coefficient space; the displayed identity
keeps the original graph and localization arguments on that space. -/
theorem exists_attained_range_positive (U : Iso H x.H) {A lo hi e target σ M : ℝ}
    (hA : 0 < A) (hσ : 0 < σ) (hlo : 0 < lo) (hInterval : lo ≤ hi) (hT : 0 < target)
    (hM : 0 ≤ M)
    (hSmall : 2 * (2 * Real.sqrt ((target / lo) ^ 2 * M) / (A * σ)) < 1)
    {test : ∀ n, Shell n → Spins n → Prop} (hTest : ∀ u, Supported x (U u) test)
    (hSpin : ∀ u, RotationSinglet x (U u))
    (hEnergy : ∀ u, Supported x (U u) (fun _ k _ => BH.Body.energy c k ∈ Icc lo hi))
    (hGraph : ∀ u : H.E, ∃ (d : x.H.E) (p : Axis → x.H.E),
      Graph (x.F.charge.mult (energyDeviation c A e)) (U u) d ∧
      (∀ j, Graph (x.F.charge.mult (bodyMomentum A j ∘ momentumFrequency (c := c))) (U u) (p j)) ∧
      ‖d‖ ^ 2 + ∑ j, ‖p j‖ ^ 2 ≤ M * ‖u‖ ^ 2) :
    ∃ s ∈ Icc (target / hi) (target / lo), s * clipCentre lo hi e = target ∧
      ∃ (R : Op H) (W : Iso H x.H),
        let ε := 2 * Real.sqrt ((target / lo) ^ 2 * M) / (A * σ)
        ‖R‖ ≤ (1 - ε)⁻¹ ∧
        (∀ u, W u = windowOp x target σ (momentumDilation x s (U (R u)))) ∧
        (∀ u, ‖W u - momentumDilation x s (U u)‖ ≤ 3 * ε * ‖u‖) ∧
        ∀ u, RotationSinglet x (W u) ∧ Supported x (W u) (fun n k j =>
          test n (s⁻¹ • k) j ∧ |BH.Body.energy c k - target| < σ ∧ ‖BH.Body.momentum c k‖ < σ) := by
  obtain ⟨s, hs, hc, hScaled⟩ := exists_dilated_kinetic_range_positive x U hlo hInterval hT hM hEnergy hGraph
  have hspos : 0 < s := (div_pos hT (hlo.trans_le hInterval)).trans_le hs.1
  let V := (momentumDilation x s).toLinearIsometry.comp U
  let M' := (target / lo) ^ 2 * M
  have hM' : 0 ≤ M' := mul_nonneg (sq_nonneg _) hM
  let ε := 2 * Real.sqrt M' / (A * σ)
  have hε : 0 ≤ ε := by positivity
  have hLoss (u : H.E) : ‖V u - windowOp x target σ (V u)‖ ≤ ε * ‖u‖ := by
    obtain ⟨d, p, hD, hP, hB⟩ := hScaled u
    have hRead : ‖d‖ ^ 2 + ∑ j, ‖p j‖ ^ 2 ≤ M' * ‖V u‖ ^ 2 := by simpa only [V.norm_map] using hB
    have h : ‖V u - windowOp x target σ (V u)‖ ≤ ε * ‖V u‖ :=
      windowOp_error_of_moment x hA hσ hM' hD hP hRead
    rwa [V.norm_map] at h
  exact ⟨s, hs, hc, windowOp_polar x V hσ hε hSmall hLoss
    (fun u => dilation_supported x hspos (hTest u)) (fun u => dilation_singlet x hspos (hSpin u))⟩

/-- The centre always determines a contraction of positions when the target lies at or above the kinetic interval. -/
theorem exists_attained_range (U : Iso H x.H) {A lo hi e target σ M : ℝ}
    (hA : 0 < A) (hσ : 0 < σ) (hlo : 0 < lo) (hInterval : lo ≤ hi) (hTarget : hi ≤ target)
    (hM : 0 ≤ M)
    (hSmall : 2 * (2 * Real.sqrt ((target / lo) ^ 2 * M) / (A * σ)) < 1)
    {test : ∀ n, Shell n → Spins n → Prop} (hTest : ∀ u, Supported x (U u) test)
    (hSpin : ∀ u, RotationSinglet x (U u))
    (hEnergy : ∀ u, Supported x (U u) (fun _ k _ => BH.Body.energy c k ∈ Icc lo hi))
    (hGraph : ∀ u : H.E, ∃ (d : x.H.E) (p : Axis → x.H.E),
      Graph (x.F.charge.mult (energyDeviation c A e)) (U u) d ∧
      (∀ j, Graph (x.F.charge.mult (bodyMomentum A j ∘ momentumFrequency (c := c))) (U u) (p j)) ∧
      ‖d‖ ^ 2 + ∑ j, ‖p j‖ ^ 2 ≤ M * ‖u‖ ^ 2) :
    ∃ s ∈ Icc 1 (target / lo), s * clipCentre lo hi e = target ∧
      ∃ (R : Op H) (W : Iso H x.H),
        let ε := 2 * Real.sqrt ((target / lo) ^ 2 * M) / (A * σ)
        ‖R‖ ≤ (1 - ε)⁻¹ ∧
        (∀ u, W u = windowOp x target σ (momentumDilation x s (U (R u)))) ∧
        (∀ u, ‖W u - momentumDilation x s (U u)‖ ≤ 3 * ε * ‖u‖) ∧
        ∀ u, RotationSinglet x (W u) ∧ Supported x (W u) (fun n k j =>
          test n (s⁻¹ • k) j ∧ |BH.Body.energy c k - target| < σ ∧ ‖BH.Body.momentum c k‖ < σ) := by
  have hT : 0 < target := (hlo.trans_le hInterval).trans_le hTarget
  obtain ⟨s, hs, hc, hRange⟩ :=
    exists_attained_range_positive x U hA hσ hlo hInterval hT hM hSmall hTest hSpin hEnergy hGraph
  have hs₁ : 1 ≤ s := ((one_le_div (hlo.trans_le hInterval)).mpr hTarget).trans hs.1
  exact ⟨s, ⟨hs₁, hs.2⟩, hc, hRange⟩

end QG.Scalar.Binding.PressureFillingAttainedRange
