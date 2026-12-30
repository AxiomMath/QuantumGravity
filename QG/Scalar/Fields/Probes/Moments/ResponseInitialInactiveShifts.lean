import QG.Scalar.Integration.Placement.RegisteredPlacedHeads
import QG.Scalar.Fields.Probes.Moments.ResponseMomentError
import QG.Spectral.Core

/-! The complementary shifts in the three literal inverse completions
retain ordinary first energy and both response graphs. -/

noncomputable section
open Set ContinuousLinearMap QG.ScalarModel QG.Recognition QG.Spectral QG.Boson

namespace QG.Scalar.Fields

open QG.Scalar.Integration
open QG.Scalar.Binding.BindingCompletion (Data unitary unitaryOp_eq operator)
open private remainder from QG.Scalar.BlackHoles.Binding.Vacancies.BindingCompletion
open private graphBound_apply from QG.Scalar.Integration.Placement.RelativeOrders

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

/-- The complementary part of the original inverse completion. -/
def responseInverseShift {H : Hilbert} (D : Data H) : Op H :=
  D.first.toContinuousLinearMap * D.second.toContinuousLinearMap.adjoint

theorem response_completion_inverse_split {H : Hilbert} (D : Data H) (v : H.E) :
    (unitary D).symm v = D.head.adjoint v + responseInverseShift D v := by
  have h : unitaryOp (unitary D).symm = D.head.adjoint + responseInverseShift D := by
    rw [show unitaryOp (unitary D).symm = (unitaryOp (unitary D)).adjoint
      from (unitary D).adjoint_eq_symm.symm, unitaryOp_eq]
    simp only [operator, remainder, responseInverseShift, ← star_eq_adjoint, star_add, star_mul,
      star_star]
  exact DFunLike.congr_fun h v

theorem response_completion_inverse_head_fixed {H : Hilbert} (D : Data H) (v : H.E) :
    D.fixed (D.head.adjoint v) = D.head.adjoint v := by
  have h : D.fixed * D.head.adjoint = D.head.adjoint := by
    simpa only [← star_eq_adjoint, star_mul, D.project.isSelfAdjoint.star_eq] using
      congrArg star D.headFixed
  exact DFunLike.congr_fun h v

/-- The original inverse placed before the three complementary shifts
is only charged at first energy. The full incident bound can therefore
use the smaller order required by the mixed response estimate. -/
theorem response_initial_inactive_shift_graphs {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hh : 0 < c.hbar)
    (hE : x.F.energy.nonnegative) (V : Unitary x.H x.H) {B X Y : Data x.H}
    (hB : CompletionGrowth x.F.energy B) (hX : CompletionGrowth x.F.energy X)
    (hY : CompletionGrowth x.F.energy Y)
    (hV : PowerOrderOn x.F.energy V.symm univ 1 1) :
    ∃ C ≥ (0 : ℝ), ∀ v y : x.H.E, Graph (x.F.energy.power 1) v y →
      let out := responseInverseShift Y (responseInverseShift X (responseInverseShift B (V.symm v)))
      ∃ z m, Graph ((S.fock c.hbar).energy.power (1/2)) out z ∧ ResponseMomentGraph S 2 out m ∧
        ‖z‖ + ‖m‖ ≤ C * ‖y‖ := by
  have hs {D : Data x.H} (hD : CompletionGrowth x.F.energy D) :
      CutGrowth x.F.energy (responseInverseShift D) 1 := by
    exact hD.first.1.after hD.second.2 zero_le_one
  have hg := ((hs hY).after ((hs hX).after (hs hB) zero_le_one) zero_le_one).power
    hE zero_lt_one (show (0 : ℝ) ≤ 1 from zero_le_one)
  obtain ⟨C, hC, hC'⟩ := hV
  rw [mul_one] at hg
  obtain ⟨D, hD, hD'⟩ := hg
  let M := Real.sqrt ((max 1 ((2 : ℝ) ^ (8 / 15 : ℝ) / c.hbar)) ^ (2 : ℕ))
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  refine ⟨(1 + M) * (D * C), by positivity, ?_⟩
  intro v y hy out
  obtain ⟨q, hq, hqn⟩ := graphBound_apply hD hD' (mem_univ _) (hC' v (mem_univ _) y hy)
  change Graph (x.F.energy.power 1) out q at hq
  rw [hF] at hq
  obtain ⟨z, hz, hzn⟩ := powerMono (S.energyScale hh).nonnegative (by norm_num : (1/2 : ℝ) ≤ 1) hq
  have hqi : Graph ((S.fock c.hbar).energy.power ((2 : ℝ) / 2)) out q := by
    rwa [show (2 : ℝ) / 2 = 1 by norm_num]
  obtain ⟨m, hm, hmn⟩ := response_momentGraph_of_energy S hh 2 hqi
  refine ⟨z, m, hz, hm, ?_⟩
  calc
    ‖z‖ + ‖m‖ ≤ ‖q‖ + M * ‖q‖ := add_le_add hzn hmn
    _ = (1 + M) * ‖q‖ := by ring
    _ ≤ (1 + M) * (D * (C * ‖y‖)) := mul_le_mul_of_nonneg_left hqn (by positivity)
    _ = _ := by ring

end QG.Scalar.Fields
