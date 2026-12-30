import QG.Scalar.Laboratory.Communication.Probes.InstalledWick
import QG.Scalar.Laboratory.Communication.Probes.WickSymbol
import QG.Scalar.Laboratory.Communication.Probes.PlanePrices

/-! The normal terms suffice before placement. The estimates use
a single supported representative of the shear, including on every
scaled derivative test. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Witness Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {H : Hilbert}

/-- Use the actual cubic with its simultaneous ratio and support
bounds. The required plane estimates are independent of the white
basis and the subsequent clock placement. -/
theorem normalPrices_of_supported (A : Shear c) (S : Sectors H)
    (h : ∀ (C : ℝ) (K : Shell 3 → Spins 3 → ℂ), 0 < C →
      (∀ i, Measurable fun k => K k i) →
      (∀ k i (σ : Equiv.Perm (Fin 3)), K (k ∘ σ) (i ∘ σ) = K k i) →
      (∀ k i, ‖K k i‖ ≤ C * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖)) →
      (∀ k i j, ‖K k i‖ ≤ C * shellMajorant A.cut.first (k j)) →
      (∀ k i, A.cut.weight k = 0 → K k i = 0) →
      ∀ R, PlanePrices c S R (shearPlane c K R)) :
    ∀ R, NormalPrices A S R := by
  obtain ⟨C,K,hC,hK,hSymm,hRatio,hB,hZero,hEval⟩ := rareReturn_supported_shear A
  exact fun R => (h C K hC hK hSymm hRatio hB hZero R).normal
    (represents_shearPlane A hK hB hEval R)

theorem laboratory_of_normalPrices {x : Realized c} {f : Factors x}
    (w : Field x) (A : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S b) (hF : x.F = S.fock c.hbar)
    (orders : QG.Scalar.Integration.RegisteredCutOrders x) (ha : Assigned x f)
    (placement : (announceStages w A S b hx hF orders ha).Placement)
    (prices : ∀ R, NormalPrices A S R) :
    Canonical.Laboratory w :=
  laboratory_of_wickPrice w A S b hx hF orders ha placement (fun R => (prices R).wick b)

/-- Both projections share the experiment on the selected field. -/
theorem ElementaryPlan.Installed.laboratory_of_normalPrices
    {P Q : ℕ → JointPrice} {Y : ElementaryPlan c P Q} {r : Registration c}
    (h : Y.Installed r) (prices : ∀ R, NormalPrices (lateShear c) completedSectors R) :
    Canonical.Laboratory r.field ∧ ∀ rule, h.placement.experiment.access rule →
      Canonical.NativeLab.Laboratory r.field rule :=
  h.laboratory_of_wickPrice (fun R => (prices R).wick whiteBasis)

end QG.Scalar.Measurements.Laboratory
