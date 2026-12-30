import QG.Scalar.Integration.Placement.RegisteredCompletionGrowth
import QG.Scalar.Integration.Placement.PrincipalInverseOrders

/-! `sp:I:one-increase`. Only the inverse head needs a separate entrance estimate. On the
two successive shifts one can pay the reverse price of the preceding product, including the
allowed placement loss. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Integration

open ScalarModel
open QG.Spectral Recognition QG.Scalar.Binding.BindingCompletion
open private graphBound_apply from QG.Scalar.Integration.Placement.RelativeOrders

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {A : Spectrum H} {p q : ℝ}

theorem PowerOrderOn.add_op {S T : Op H} (hS : PowerOrderOn A S univ p q)
    (hT : PowerOrderOn A T univ p q) :
    PowerOrderOn A (S + T : Op H) univ p q := by
  obtain ⟨C, hC, hs⟩ := hS
  obtain ⟨D, hD, ht⟩ := hT
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  intro v hv w hw
  obtain ⟨u, hu, bu⟩ := hs v hv w hw
  obtain ⟨z, hz, bz⟩ := ht v hv w hw
  rw [add_mul]
  exact ⟨u + z, graphMem.mpr ((A.power q).graph.add_mem (graphMem.mp hu) (graphMem.mp hz)),
    (norm_add_le _ _).trans (add_le_add bu bz)⟩

theorem CutGrowth.raised_op {T : Op H} (h : CutGrowth A T (5 / 3))
    (hA : A.nonnegative) (hq : 0 ≤ q) :
    PowerOrderOn A T univ (lateInverseOrder q) q := by
  have hp := h.power hA (by norm_num) hq
  rwa [show 5 / 3 * q = lateInverseOrder q by unfold lateInverseOrder; ring] at hp

namespace CompletionGrowth

variable {D : Data H} (g : CompletionGrowth A D) {V : Unitary H H}

include g

theorem inverse_step (hA : A.nonnegative) (hq : 0 ≤ q)
    (hV : PowerOrderOn A V.symm univ (lateInverseOrder q) q)
    (enter : CutGrowth A (D.head.adjoint * unitaryOp V.symm) (5 / 3)) :
    PowerOrderOn A ((unitary D).trans V).symm univ (lateInverseOrder q) q := by
  let I₁ := D.first.toContinuousLinearMap
  let I₂ := D.second.toContinuousLinearMap
  have hInv : unitaryOp (unitary D).symm = D.head.adjoint + I₁ * I₂.adjoint := by
    rw [show unitaryOp (unitary D).symm = (unitaryOp (unitary D)).adjoint
          from (unitary D).adjoint_eq_symm.symm, unitaryOp_eq]
    change (D.head + I₂ * I₁.adjoint).adjoint = _
    simp only [← star_eq_adjoint, star_add, star_mul, star_star]
  have hc : PowerOrderOn A (I₁ * I₂.adjoint : Op H) univ q q := by
    have hg := (g.first.1.after g.second.2 zero_le_one).power hA zero_lt_one hq
    rwa [one_mul] at hg
  change PowerOrderOn A ((unitaryOp (unitary D).symm * unitaryOp V.symm) : Op H)
    univ (lateInverseOrder q) q
  rw [hInv, add_mul]
  refine (enter.raised_op hA hq).add_op ?_
  obtain ⟨C, hC, hs⟩ := hc
  obtain ⟨M, hM, hm⟩ := hV
  refine ⟨C * M, mul_nonneg hC hM, fun v hv w hw => ?_⟩
  simpa only [mul_assoc, mul_apply_eq_comp, unitaryOp,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry] using
    graphBound_apply hC hs (mem_univ _) (hm v hv w hw)

theorem inverse_fixed_head (hA : A.nonnegative) (hq : 0 ≤ q)
    (hV : PowerOrderOn A V.symm univ (lateInverseOrder q) q)
    (fix : unitaryOp V * D.head = D.head) :
    PowerOrderOn A ((unitary D).trans V).symm univ (lateInverseOrder q) q := by
  have he : D.head.adjoint * unitaryOp V.symm = D.head.adjoint := by
    have hv : star (unitaryOp V) = unitaryOp V.symm := V.adjoint_eq_symm
    have hh := congrArg star fix
    rw [star_mul, hv, star_eq_adjoint] at hh
    exact hh
  apply g.inverse_step hA hq hV
  rw [he]
  exact g.rise

end CompletionGrowth

/-- Keep the whole stopped path and the clock correction as two terms.
On the latter, the extraction by the full active projection has
already absorbed the placement and binding maps at unit order. -/
theorem inverse_with_clock {U R X Y : Unitary H H} (hA : A.nonnegative) (hq : 0 ≤ q)
    (whole : PowerOrderOn A ((Y.trans X).trans U).symm univ (lateInverseOrder q) q)
    (hYX : CutGrowth A (unitaryOp Y.symm * unitaryOp X.symm) (5 / 3))
    (enter : CutGrowth A ((unitaryOp R - 1) * unitaryOp U.symm) 1) :
    PowerOrderOn A (((Y.trans X).trans R.symm).trans U).symm univ (lateInverseOrder q) q := by
  let T := unitaryOp Y.symm * unitaryOp X.symm
  have he : unitaryOp (((Y.trans X).trans R.symm).trans U).symm =
      T * unitaryOp U.symm + T * ((unitaryOp R - 1) * unitaryOp U.symm) := by
    rw [sub_mul, one_mul, mul_sub, add_comm, sub_add_cancel]
    exact ContinuousLinearMap.ext fun _ => rfl
  change PowerOrderOn A (unitaryOp (((Y.trans X).trans R.symm).trans U).symm)
    univ (lateInverseOrder q) q
  rw [he]
  exact PowerOrderOn.add_op (S := T * unitaryOp U.symm) whole
    ((hYX.before enter (by norm_num)).raised_op hA hq)

end QG.Scalar.Integration
