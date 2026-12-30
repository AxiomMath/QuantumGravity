import QG.Scalar.Laboratory.Communication.Probes.SignCoordinates
import QG.Scalar.Laboratory.Communication.Probes.SpinKernel

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096


variable {m d e : ℕ} {a : Fin m → Bool}

def shellWeight (q : Shell m) : ℝ := ∏ i, removalWeight (q i)

theorem shellWeight_measurable (m : ℕ) : Measurable (shellWeight (m := m)) := by
  unfold shellWeight
  exact Finset.measurable_prod _ fun i _ =>
    measurable_removalWeight.comp (measurable_pi_apply i)

theorem shellWeight_ge_one (q : Shell m) : 1 ≤ shellWeight q := by
  unfold shellWeight
  refine Finset.one_le_prod₀ fun i _ => ?_
  unfold removalWeight
  exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg (q i)) _)

namespace SignSplit

variable (P : SignSplit a d e)

theorem cost_zero (p : Modes d × Modes e) :
    cost 0 p.1 * cost 0 p.2 = shellWeight (P.collect (p.1.1,p.2.1)) := by
  let term (i : Fin m) := removalWeight (P.collect (p.1.1, p.2.1) i)
  symm
  calc
    shellWeight (P.collect (p.1.1, p.2.1)) =
        ∏ i : Fin d ⊕ Fin e, term (P.order i) :=
      (Fintype.prod_equiv P.order _ term (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.prod_sum_type]
      simp [term, collect, cost]

theorem weighted (s : Spins d) (t : Spins e) (F : Shell m → ℂ) :
    costly 0 (spinKernel s t (F ∘ P.collect)) =
      spinKernel s t ((fun q => (shellWeight q : ℂ) * F q) ∘ P.collect) := by
  funext p
  unfold costly spinKernel
  by_cases hp : p ∈ spinSlice s ×ˢ spinSlice t
  · simp only [Set.indicator_of_mem hp, Function.comp_apply]
    rw [mul_assoc, ← Complex.ofReal_mul, P.cost_zero p, mul_comm]
  · simp only [Set.indicator_of_notMem hp, zero_mul]

end SignSplit

end QG.Scalar.Measurements.Laboratory
