import QG.Scalar.Dynamics.Einstein.MarkedWords.BankSynthesis
import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentRow
import QG.Scalar.Fields.Probes.Moments.ResponseRegisteredSlopeWord

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral
open ScalarModel.BH (r)
open private capped_marked_sum from QG.Scalar.Dynamics.Einstein.MarkedWords.BankSynthesis
open private clipSpectrum clipSpectrum_nonnegative clipMomentGraph_iff
  from QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentWickKernel

set_option autoImplicit false

/-- Two spectral caps at the original row index control the mixed graph
of the grouped series and its ordinary first-graph residual. -/
theorem response_group_caps {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C ≥ (1 : ℝ), ∀ {u : x.H.E} {v : ℕ → x.H.E} {P : ℝ}, 0 ≤ P →
      (∀ j, x.F.energy.P (Iic (D * r j ^ (46 / 15 : ℝ))) (v j) = v j) →
      (∀ j, (clipSpectrum S).P (Iic (D * r j ^ (23 / 15 : ℝ))) (v j) = v j) →
      (∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ (23 / 15 : ℝ) * ‖v j‖)^2 ≤ P^2) →
      x.F.energy.graphBound 1 (u - ∑' j, v j) P →
      ResponseCutMixedBound x S (x.J u) (C * P) := by
  let Cenergy := 2 * (1 + D) ^ (1 / 2 : ℝ)
  let Cclip := 2 * (1 + D) ^ (1 : ℝ)
  let Cerror := 1 + Real.sqrt ((max 1 ((2 : ℝ) ^ (8 / 15 : ℝ) / c.hbar)) ^ (2 : ℕ))
  have hCerror : 1 ≤ Cerror := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hSeries : 0 ≤ Cenergy + Cclip := by dsimp only [Cenergy, Cclip]; positivity
  refine ⟨Cenergy + Cclip + Cerror, hCerror.trans (le_add_of_nonneg_left hSeries), ?_⟩
  intro u v P hP hEnergy hClip hBudget hResidual
  have hPositive : x.F.energy.nonnegative := by
    rw [hF]
    exact (S.energyScale c.quantum).nonnegative
  obtain ⟨zSum, hzSum, z, hz, hzN⟩ := capped_marked_sum x.F.energy hPositive
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 46 / 15) (by norm_num)
    hD hP v hEnergy hBudget
  obtain ⟨ySum, hySum, y, hy, hyN⟩ := capped_marked_sum (clipSpectrum S)
    (clipSpectrum_nonnegative S) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 23 / 15) (by norm_num) hD hP v hClip hBudget
  rw [hySum.unique hzSum] at hy
  rw [hF] at hz
  rw [hzSum.tsum_eq, hF] at hResidual
  obtain ⟨e, he, heN⟩ := hResidual
  obtain ⟨z', y', hz', hy', hN⟩ :=
    response_raised_moment_add_error S c.quantum hz ((clipMomentGraph_iff S zSum y).mpr hy) he
  refine ⟨z', y', by simpa only [x.J.symm_apply_apply] using hz',
    by simpa only [x.J.symm_apply_apply] using hy', hN.trans ?_⟩
  calc
    _ ≤ Cenergy * P + Cclip * P + Cerror * P :=
      add_le_add (add_le_add hzN hyN) (mul_le_mul_of_nonneg_left heN (zero_le_one.trans hCerror))
    _ = _ := by ring

end QG.Scalar.Fields
