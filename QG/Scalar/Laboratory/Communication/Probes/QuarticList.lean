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

theorem quarticList_entry (s : Spins 3) (e b : Bool) (t : Spins 3) (d a : Bool)
    (ρ : ℝ) (r : Space3) (n : ℕ) (f g : Amp) :
    signedEntry R ![e,b,d,a] ![s 1,s 2,t 1,t 2] (quarticList c K R s e b t d a) ρ r n f g =
      ∫ q : MomentumPair × MomentumPair, quarticAverage c K R s e b t d a ρ r n q *
        incident e f g q.1.1 (s 1) * incident b f g q.1.2 (s 2) *
        incident d f g q.2.1 (t 1) * incident a f g q.2.2 (t 2) := by
  let splitTwo : Shell 2 ≃ᵐ MomentumPair := MeasurableEquiv.piFinTwo (fun _ => Space3)
  let splitThree : Shell 3 ≃ᵐ Space3 × MomentumPair :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Space3) 0).trans
      ((MeasurableEquiv.refl Space3).prodCongr splitTwo)
  let splitFour : Shell 4 ≃ᵐ MomentumPair × MomentumPair :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => Space3) 0).trans
      (((MeasurableEquiv.refl Space3).prodCongr splitThree).trans MeasurableEquiv.prodAssoc.symm)
  have hTwo : MeasurePreserving splitTwo volume volume := volume_preserving_piFinTwo _
  have hThree : MeasurePreserving splitThree volume volume :=
    ((MeasurePreserving.id volume).prod hTwo).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => Space3) 0)
  have hFour : MeasurePreserving splitFour volume volume :=
    ((measurePreserving_prodAssoc (volume : Measure Space3) volume
      (volume : Measure MomentumPair)).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id volume).prod hThree).comp
        (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => Space3) 0))
  let integrand (q : MomentumPair × MomentumPair) :=
    quarticAverage c K R s e b t d a ρ r n q *
      incident e f g q.1.1 (s 1) * incident b f g q.1.2 (s 2) *
      incident d f g q.2.1 (t 1) * incident a f g q.2.2 (t 2)
  change _ = ∫ q, integrand q
  rw [← hFour.integral_comp' integrand, signedEntry]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have hOrder : splitFour q = ((q 0, q 1), (q 2, q 3)) := rfl
  dsimp only
  rw [hOrder]
  have hVector : signedVector ![e,b,d,a] q = pairMomentum e b (q 0, q 1) +
      pairMomentum d a (q 2, q 3) := by
    simp [signedVector, pairMomentum, Fin.sum_univ_four, sub_eq_add_neg, add_assoc,
      add_left_comm, add_comm]
  simp [integrand, signedAverage, hVector, signedFrequency, signedIncident, quarticList,
    quarticAverage, pairFrequency, Fin.sum_univ_four, Fin.prod_univ_four, add_assoc, mul_assoc]

end QG.Scalar.Measurements.Laboratory
