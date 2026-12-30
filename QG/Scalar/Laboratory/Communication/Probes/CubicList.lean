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

theorem cubicList_entry (j : Index) (a : Bool) (s : Spins 3) (e b : Bool)
    (ρ : ℝ) (r : Space3) (n : ℕ) (f g : Amp) :
    signedEntry R ![a,e,b] ![sc,s 1,s 2] (cubicList c K R j a s e b) ρ r n f g =
      ∫ q : Space3 × MomentumPair, cubicAverage c K R j a s e b ρ r n q *
        incident a f g q.1 sc * incident e f g q.2.1 (s 1) * incident b f g q.2.2 (s 2) := by
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Space3) 0
  let pair := (MeasurableEquiv.refl Space3).prodCongr
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Space3))
  let coords : Shell 3 ≃ᵐ Space3 × MomentumPair := split.trans pair
  have hCoords : MeasurePreserving coords :=
    ((MeasurePreserving.id (volume : Measure Space3)).prod
      (volume_preserving_piFinTwo (fun _ : Fin 2 => Space3))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => Space3) 0)
  let F (q : Space3 × MomentumPair) :=
    cubicAverage c K R j a s e b ρ r n q *
      incident a f g q.1 sc * incident e f g q.2.1 (s 1) * incident b f g q.2.2 (s 2)
  change signedEntry R ![a,e,b] ![sc,s 1,s 2] (cubicList c K R j a s e b) ρ r n f g = ∫ q, F q
  rw [signedEntry, ← hCoords.integral_comp' F]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have hq : coords q = (q 0, q 1, q 2) := rfl
  simp only [hq, F, signedAverage, signedFrequency, signedVector, signedIncident,
    cubicList, cubicAverage, pairFrequency, pairMomentum, Fin.sum_univ_succ, Fin.prod_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty,
    Finset.prod_empty, add_zero, mul_one, sub_eq_add_neg,
    show (0 : Fin 2).succ = (1 : Fin 3) from rfl,
    show (0 : Fin 1).succ.succ = (2 : Fin 3) from rfl]
  ring

end QG.Scalar.Measurements.Laboratory
