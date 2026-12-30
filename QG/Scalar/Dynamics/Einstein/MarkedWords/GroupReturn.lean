import QG.Scalar.Dynamics.Einstein.MarkedWords.PropagatedCaps
import QG.Scalar.Dynamics.Einstein.MarkedWords.GroupCaps
import QG.Scalar.Dynamics.Einstein.MarkedWords.GroupPower
import QG.Scalar.Dynamics.Einstein.MarkedWords.GroupError

/-! `sp:II:letters`. Keep the price of the whole group through the inverse factors. A
polynomial second graph and one sufficiently high order of norm accuracy pay for all errors
in the first graph. -/

noncomputable section
open Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c}

/-- The error order is chosen before the error constant. No overlap
bound is required between the outputs of the different groups. -/
theorem response_group_return (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {D C q K : ℝ} (hD : 0 ≤ D) (hC : 1 ≤ C) (hq : 0 ≤ q) (hK : 0 ≤ K) :
    ∃ a ≥ (0 : ℝ), ∀ B ≥ (0 : ℝ), ∃ M ≥ (1 : ℝ),
      ∀ (U : Unitary x.H x.H),
      (∀ v y, Graph (x.F.energy.power q) v y → x.F.energy.graphBound 2 (U v) (K * ‖y‖)) →
      ∀ {u : x.H.E} {v : ℕ → x.H.E} {P : ℝ}, 0 ≤ P → HasSum (fun j => U (v j)) u →
      (∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ (23/15 : ℝ) * ‖v j‖)^2 ≤ P^2) →
      (∀ j, x.F.energy.P (Iic (D * r j ^ (5/3 : ℝ))) (v j) = v j) →
      (∀ j, ∃ z : x.H.E, ‖z‖ ≤ ‖v j‖ ∧
        (∀ n, ∀ᵐ k ∂volume, S.wave n z k ≠ 0 → ResponsePropagationShell c C (r j) k) ∧
        ‖U (v j) - z‖ ≤ B * r j ^ (-a-2) * ‖v j‖) →
      ResponseCutMixedBound x S (x.J u) (M * P) := by
  have hE := (freeOrbit x.F c.quantum).positive
  obtain ⟨F,hF',caps⟩ := response_propagated_caps S hF hC
  obtain ⟨a,ha,K',hK',top⟩ := response_group_cut_power x.F.energy hE hD hF' hq hK
  obtain ⟨J,hJ,applyCaps⟩ := response_group_caps S hF hF'
  refine ⟨a,ha,fun B hB => ?_⟩
  let A := 1 + 2 * Real.sqrt (B*K')
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  refine ⟨J*A,one_le_mul_of_one_le_of_one_le hJ hA,?_⟩
  intro U hU u v P hP hSum budget hCap hApprox
  choose z hn hs he using hApprox
  have hv (j : ℕ) : ‖v j‖ ≤ P := by
    have h := budget {j}
    rw [Finset.sum_singleton] at h
    have h1 := Real.one_le_rpow (r_one_le j) (by norm_num : (0:ℝ) ≤ 23/15)
    exact (le_mul_of_one_le_left (norm_nonneg _) h1).trans
      ((sq_le_sq₀ (by positivity) hP).mp h)
  let err := fun j => U (v j) - z j
  have hNorm (j : ℕ) : ‖err j‖ ≤ B * r j ^ (-a-2) * P :=
    (he j).trans (mul_le_mul_of_nonneg_left (hv j) (mul_nonneg hB
      (Real.rpow_nonneg (zero_le_one.trans (r_one_le j)) _)))
  have hTop (j : ℕ) : x.F.energy.graphBound 2 (err j) (K' * r j ^ a * P) :=
    top U hU j _ _ (hv j) ((hn j).trans (hv j)) (hCap j) (caps j _ (hs j)).1
  obtain ⟨e,hErr,w,hw,hwN⟩ := response_group_error x.F.energy hE hB hK' hP err hNorm hTop
  have hz : HasSum z (u-e) := (hSum.sub hErr).congr_fun fun j => by
    simp only [err,sub_sub_cancel]
  have hP' : P ≤ A*P := le_mul_of_one_le_left hP hA
  rw [mul_assoc]
  apply applyCaps (v := z) (hP.trans hP') (fun j => (caps j _ (hs j)).1)
    (fun j => (caps j _ (hs j)).2)
  · intro I
    refine le_trans ?_ ((budget I).trans (pow_le_pow_left₀ hP hP' 2))
    apply Finset.sum_le_sum
    intro j _
    have hr := Real.rpow_nonneg (zero_le_one.trans (r_one_le j)) (23/15 : ℝ)
    exact pow_le_pow_left₀ (mul_nonneg hr (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hn j) hr) 2
  · rw [hz.tsum_eq,sub_sub_cancel]
    exact ⟨w,hw,hwN.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hP)⟩

end QG.Scalar.Fields
