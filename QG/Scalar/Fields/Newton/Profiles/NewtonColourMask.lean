import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyNormalization
import QG.Scalar.Scattering.Radial.RadialMotionCore
import QG.Scalar.Scattering.RadialRegistration

/-! The two-sided multipliers on the physical splitting rows. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false

/-- The local row uses the identity. On the global row both charge profiles
and the carrier exclusion are real radial contractions. The half-count
commutation keeps the annular estimates at the same price. -/
structure NewtonColourMask (c : Constants) (P : Op completedHilbert) : Prop where
  self : IsSelfAdjoint P
  contract : ∀ v, ‖P v‖ ≤ ‖v‖
  number : ∀ {A : Set ℝ}, MeasurableSet A → Commute P ((base c).F.number.P A)
  energy : ∀ {A : Set ℝ}, MeasurableSet A → Commute P ((base c).F.energy.P A)
  halfCount : ∀ {s ℓ : ℝ}, 0 < s → 0 < ℓ → ∀ D : ℝ,
    Commute P (wickVertexDyadic_clippedCountWeight completedSectors c.hbar s ℓ D)
  motion : ∀ M : RadialMotion, Function.Commute P (M.act (base c))

theorem NewtonColourMask.one (c : Constants) : NewtonColourMask c 1 where
  self := by simp [IsSelfAdjoint]
  contract _ := le_rfl
  number _ := Commute.one_left _
  energy _ := Commute.one_left _
  halfCount _ _ _ := Commute.one_left _
  motion _ _ := rfl

theorem NewtonColourMask.count {c : Constants} {P : Op completedHilbert}
    (hP : NewtonColourMask c P) {n : ℕ} {v : completedHilbert.E}
    (hv : finiteCount (base c) n v) : finiteCount (base c) n (P v) :=
  (DFunLike.congr_fun (hP.number (measurableSet_Iic (a := (n : ℝ)))).eq.symm v).trans
    (congrArg P hv)

end QG.Scalar.Fields
