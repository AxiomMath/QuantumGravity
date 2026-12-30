import QG.Scalar.Laboratory.Communication.Probes.ListApply
import QG.Scalar.Laboratory.Communication.Probes.ListProducts
import QG.Scalar.Laboratory.Communication.Probes.ListPrices
import QG.Scalar.Fields.SplitStress.LabSplitContractApplied

/-! One-leg and screened two-leg contractions together with the two
open products. No extra kernel estimate enters the physical row. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {H : Hilbert}

/-- The time-pair estimates before forming the finite tensor sums. -/
theorem shear_prices (A : Shear c) (S : Sectors H) : ShearPrices A S := by
  intro C K hC hK hlog hzero R
  apply ListPrices.momentum
  constructor
  · intro s t e d
    have entry := funext fun ρ => funext fun r => funext fun n =>
      funext fun f => funext fun g => doubleList_entry c K R s t e d ρ r n f g
    rw [entry]
    exact labSplit_double_price S hC hK hlog hzero R s t e d
  · intro j a s e b
    exact (cubicList_control (c := c) hC hK hlog hzero R j a s e b).price c S R
      ![sc,s 1,s 2] (by decide) (by decide)
  · intro s e b t d a
    exact (quarticList_control (c := c) hC hK hlog hzero R s e b t d a).price c S R
      ![s 1,s 2,t 1,t 2] (by decide) (by decide)

/-- All the vacuum-subtracted corrections for the actual supported
shear, including the single ordinary contraction. -/
theorem normal_prices (A : Shear c) (S : Sectors H) (R : Smoothing) :
    NormalPrices A S R :=
  normalPrices_of_flights (ShearPrices.flights (shear_prices A S)) R

end QG.Scalar.Measurements.Laboratory
