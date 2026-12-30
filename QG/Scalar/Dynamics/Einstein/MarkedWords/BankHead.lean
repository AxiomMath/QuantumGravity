import QG.Scalar.Dynamics.Einstein.MarkedWords.BankSeries
import QG.Scalar.Fields.Probes.Moments.ResponseInitialClockPlacement
import QG.Scalar.Integration.Emission.RegisteredEmissionGrowth

/-! Extraction of the inverse emission head on the localized table.
The dyadic price is measured before inverse placement. -/

noncomputable section
open ContinuousLinearMap

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Witness Recognition QG.Spectral
open QG.Scalar.Microscopic.RadialEmissionBank (physicalLevels)
open QG.Scalar.Microscopic.PhysicalSecondColumns (dyad)
open private radial from QG.Scalar.Integration.Emission.RegisteredEmissionGrowth

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S n} {O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)}
    (L : QG.Scalar.Integration.Marked.Opening O)

local notation "X₀" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

/-- Read the selected head on both source levels, with no auxiliary
identification of the marked bank with a stationary opening. -/
theorem response_marked_emission (h : ResponseBankSeries L.bank) :
    ∃ C ≥ (0 : ℝ), ∀ v y : completedHilbert.E, Graph ((X₀).F.energy.power (23/15)) v y →
      QG.Scalar.Integration.RegisteredHead.Mixed c (L.bank.head.adjoint v) (C * ‖y‖) := by
  let Q j := (physicalLevels L.sources true).level 0 j
  let A := L.bank.head
  let Y := QG.Scalar.Microscopic.RadialEmissionBank.completion L.bank
  have hQ j : IsStarProjection (Q j) :=
    ⟨((physicalLevels L.sources true).projection 0 j).2,
      ((physicalLevels L.sources true).projection 0 j).1⟩
  have hD j : IsStarProjection (dyad L.bank j) :=
    ⟨(QG.Scalar.Microscopic.PhysicalEmissionHeads.dyadLevel_project L.bank.source 0 j).2,
      (QG.Scalar.Microscopic.PhysicalEmissionHeads.dyadLevel_project L.bank.source 0 j).1⟩
  have hRel j : A.adjoint * Q j = dyad L.bank j * A.adjoint := by
    have he := congrArg star (L.onDyad j)
    change star (Q j * A) = star (A * dyad L.bank j) at he
    rw [star_mul, star_mul, (hQ j).isSelfAdjoint.star_eq, (hD j).isSelfAdjoint.star_eq] at he
    exact he
  have hHead : A.adjoint * (A * A.adjoint) = A.adjoint := by
    rw [← mul_assoc, show A.adjoint * A = Y.fixed from Y.source]
    have he := congrArg star Y.headFixed
    change star (A * Y.fixed) = star A at he
    rwa [star_mul, Y.project.isSelfAdjoint.star_eq, star_eq_adjoint] at he
  obtain ⟨K, hK, square⟩ := response_initial_placed_projection_square
    (x := X₀) (LinearIsometryEquiv.refl ℂ _) Q hQ (show (0 : ℝ) < 8 by norm_num)
    (hi := 17) (fun j v => by
      have he := radial L.sources true j 0 v
      rw [mul_comm 8 c.mass, mul_comm 17 c.mass] at he
      exact he) (show (0 : ℝ) ≤ 23/15 by norm_num)
  obtain ⟨C, hC, series⟩ := h
  refine ⟨C * (‖A.adjoint‖ * K), by positivity, ?_⟩
  intro v y hy
  let u j := A.adjoint (Q j v)
  have hu (j : ℕ) : u j = dyad L.bank j (A.adjoint v) := DFunLike.congr_fun (hRel j) v
  have hSum : HasSum u (A.adjoint v) := by
    have hs := (L.bank.targetSum v).mapL A.adjoint
    change HasSum u ((A.adjoint * (A * A.adjoint)) v) at hs
    rwa [hHead] at hs
  suffices hBudget : ∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ (23/15 : ℝ) * ‖u j‖)^2 ≤
      (‖A.adjoint‖ * (K * ‖y‖))^2 by
    obtain ⟨out, ho, hp⟩ := series u _ (by positivity) (fun j => by
      rw [hu]
      exact DFunLike.congr_fun (hD j).isIdempotentElem.eq (A.adjoint v)) hBudget
    rw [ho.unique hSum] at hp
    simpa only [mul_assoc] using hp
  intro I
  calc
    _ ≤ ∑ j ∈ I, (‖A.adjoint‖ * (r j ^ (23/15 : ℝ) * ‖Q j v‖))^2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hp : 0 ≤ r j ^ (23/15 : ℝ) := by unfold r; positivity
      rw [mul_left_comm]
      exact pow_le_pow_left₀ (mul_nonneg hp (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (A.adjoint.le_opNorm (Q j v)) hp) 2
    _ = ‖A.adjoint‖^2 * (∑ j ∈ I, (r j ^ (23/15 : ℝ))^2 * ‖Q j v‖^2) := by
      simp only [mul_pow, Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (square v y hy I) (sq_nonneg _)

end QG.Scalar.Fields
