import QG.Scalar.Laboratory.Communication.Probes.ListTail
import QG.Scalar.Laboratory.Communication.Probes.SignWeight

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral
open private measurable_shellMajorant from QG.Boson.DyadicBound

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {m d e : ℕ} {a : Fin m → Bool}

theorem radialTail_measurable : Measurable radialTail := by
  unfold radialTail
  fun_prop

theorem weightedTail_measurable : Measurable weightedTail := by
  exact (measurable_shellMajorant 0).add radialTail_measurable

theorem weighted_prod_mem (m : ℕ) :
    MemLp (fun q : Shell m => ∏ i, weightedTail (q i)) 2 volume := by
  have hm : Measurable (fun q : Shell m => ∏ i, weightedTail (q i)) :=
    Finset.measurable_fun_prod _ fun i _ => weightedTail_measurable.comp (measurable_pi_apply i)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  simp only [← Finset.prod_pow]
  exact Integrable.fintype_prod (μ := fun _ : Fin m => (volume : Measure Space3))
    (f := fun _ k => weightedTail k ^ 2) fun _ => weightedTail_mem.integrable_sq

theorem removal_prod (q : Shell m) :
    shellWeight q * (∏ i, logTail (q i)) ≤ 24^m * ∏ i, weightedTail (q i) := by
  calc
    shellWeight q * (∏ i, logTail (q i)) = ∏ i, removalWeight (q i) * logTail (q i) :=
      Finset.prod_mul_distrib.symm
    _ ≤ ∏ i : Fin m, 24 * weightedTail (q i) :=
      Finset.prod_le_prod₀ (fun i _ => mul_nonneg (removalWeight_nonneg _) (logTail_pos (q i)).le)
        (fun i _ => removal_logTail (q i))
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end QG.Scalar.Measurements.Laboratory
