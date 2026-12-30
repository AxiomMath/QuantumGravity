import QG.Scalar.Laboratory.Communication.Probes.SignedLists

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (R : Smoothing)

theorem doubleList_entry (s t : Spins 3) (e d : Bool)
    (ρ : ℝ) (r : Space3) (n : ℕ) (f g : Amp) :
    signedEntry R ![e,d] ![s 1,t 1] (doubleList c K R s t e d) ρ r n f g =
      ∫ q : MomentumPair, doubleAverage c K R s t e d ρ r n q *
        incident e f g q.1 (s 1) * incident d f g q.2 (t 1) := by
  let total (q : MomentumPair) := doubleAverage c K R s t e d ρ r n q *
    incident e f g q.1 (s 1) * incident d f g q.2 (t 1)
  change _ = ∫ q, total q
  rw [← (volume_preserving_piFinTwo (fun _ => Space3)).integral_comp' total]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  change _ = total (q 0, q 1)
  simp only [signedAverage, signedFrequency, signedVector, signedIncident, doubleList, total,
    doubleAverage, pairFrequency, pairMomentum, Fin.sum_univ_two, Fin.prod_univ_two, sub_eq_add_neg,
    mul_assoc]
  rfl

end QG.Scalar.Measurements.Laboratory
