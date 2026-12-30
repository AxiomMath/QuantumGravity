import QG.Scalar.Laboratory.Communication.Probes.DoubleEntry
import QG.Scalar.Laboratory.Communication.Controllers.MomentumPrice
import QG.Scalar.Laboratory.Communication.Probes.AppliedFlights

/-! One spatial transform and one time transform at the total signed
momentum and frequency of each term. The internal projection precedes
both transforms in the contracted term. -/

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

def MomentumPrices (c : Constants) (S : Sectors H)
    (K : Shell 3 → Spins 3 → ℂ) (R : Smoothing) : Prop :=
  (∀ s t e d, MomentumPrice c S (fun ρ r n f g =>
    ∫ q : MomentumPair, doubleAverage c K R s t e d ρ r n q *
      incident e f g q.1 (s 1) * incident d f g q.2 (t 1))) ∧
  (∀ j a s e b, MomentumPrice c S (fun ρ r n f g =>
    ∫ q : Space3 × MomentumPair, cubicAverage c K R j a s e b ρ r n q *
      incident a f g q.1 sc * incident e f g q.2.1 (s 1) * incident b f g q.2.2 (s 2))) ∧
  (∀ s e b t d a, MomentumPrice c S (fun ρ r n f g =>
    ∫ q : MomentumPair × MomentumPair, quarticAverage c K R s e b t d a ρ r n q *
      incident e f g q.1.1 (s 1) * incident b f g q.1.2 (s 2) *
      incident d f g q.2.1 (t 1) * incident a f g q.2.2 (t 2)))

def ShearPrices (A : Shear c) (S : Sectors H) : Prop :=
  ∀ {C : ℝ} {K : Shell 3 → Spins 3 → ℂ}, 0 < C →
    (∀ s, Measurable fun k => K k s) →
    (∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖)) →
    (∀ k s, A.cut.weight k = 0 → K k s = 0) →
    ∀ R, MomentumPrices c S K R

theorem ShearPrices.flights {A : Shear c} (h : ShearPrices A S) : SupportedPrices A S := by
  intro C K hC hK hlog hzero R
  obtain ⟨hTwo, hThree, hFour⟩ := h hC hK hlog hzero R
  refine ⟨?_, ?_, ?_⟩
  · intro s t e d
    exact MomentumPrice.applied (hTwo s t e d) fun {_} hρ r n {_ _} hf hg =>
      double_entry (cut := A.cut) hC hK hlog hzero R hρ r s t e d n hf hg
  · intro j a s e b
    exact MomentumPrice.applied (hThree j a s e b) fun {_} hρ r n {_ _} hf hg =>
      cubic_entry (cut := A.cut) hC hK hlog hzero R hρ r j a s e b n hf hg
  · intro s e b t d a
    exact MomentumPrice.applied (hFour s e b t d a) fun {_} hρ r n {_ _} hf hg =>
      quartic_entry (cut := A.cut) hC hK hlog hzero R hρ r s e b t d a n hf hg

end QG.Scalar.Measurements.Laboratory
