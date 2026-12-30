import QG.Scalar.Laboratory.Communication.Probes.DoubleList
import QG.Scalar.Laboratory.Communication.Probes.CubicList
import QG.Scalar.Laboratory.Communication.Probes.QuarticList

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {H : Hilbert} {S : Sectors H}
    {K : Shell 3 → Spins 3 → ℂ} {R : Smoothing}

structure ListPrices (c : Constants) (S : Sectors H) (K : Shell 3 → Spins 3 → ℂ)
    (R : Smoothing) : Prop where
  two : ∀ (s t : Spins 3) e d, MomentumPrice c S
    (signedEntry R ![e,d] ![s 1,t 1] (doubleList c K R s t e d))
  three : ∀ j a (s : Spins 3) e b, MomentumPrice c S
    (signedEntry R ![a,e,b] ![sc,s 1,s 2] (cubicList c K R j a s e b))
  four : ∀ (s : Spins 3) e b (t : Spins 3) d a, MomentumPrice c S
    (signedEntry R ![e,b,d,a] ![s 1,s 2,t 1,t 2] (quarticList c K R s e b t d a))

theorem ListPrices.momentum (h : ListPrices c S K R) : MomentumPrices c S K R := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t e d
    have entry := funext fun ρ => funext fun r => funext fun n =>
      funext fun f => funext fun g => doubleList_entry c K R s t e d ρ r n f g
    rw [← entry]
    exact h.two s t e d
  · intro j a s e b
    have entry := funext fun ρ => funext fun r => funext fun n =>
      funext fun f => funext fun g => cubicList_entry c K R j a s e b ρ r n f g
    rw [← entry]
    exact h.three j a s e b
  · intro s e b t d a
    have entry := funext fun ρ => funext fun r => funext fun n =>
      funext fun f => funext fun g => quarticList_entry c K R s e b t d a ρ r n f g
    rw [← entry]
    exact h.four s e b t d a

end QG.Scalar.Measurements.Laboratory
