import QG.Scalar.Laboratory.Communication.Offers.PilotTrajectory

/-! Change the allowed derivative budget while keeping the circle and
trajectory data for the signed pilot comparison. -/

noncomputable section
open Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.Timing
open ScalarModel.Lab (Means Ordinary Step)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A}
  {S ε κ : ℝ} {y : Means ι} {g : List (Step ι)} {slots : List (ℝ × ℝ)}

/-- The circle at another valid allowance has identical operator and
pulse data. -/
def circleWithAllowance (C : Circle D S ε y g slots)
    (hAllowance : ∀ u, 5 * C.Δ * ‖deriv C.B u‖ ≤ κ) : Circle D S κ y g slots :=
  { C with narrow := ⟨C.narrow.1, C.narrow.2.1, hAllowance⟩ }

/-- The original signed evolution solves the unchanged equation at the
new allowance. -/
def trajectoryWithAllowance (C : Circle D S ε y g slots) (T : Trajectory C)
    (hAllowance : ∀ u, 5 * C.Δ * ‖deriv C.B u‖ ≤ κ) :
    Trajectory (circleWithAllowance C hAllowance) where
  U := T.U
  initial := T.initial
  continuous := T.continuous
  derivative := T.derivative

/-- The signed pilot comparison uses the derivative allowance while
retaining the original gates, rates, pulse offsets, and evolution. -/
theorem pilotGate_signed_compare_with_allowance (C : Circle D S ε y g slots) (T : Trajectory C)
    (hAllowance : ∀ u, 5 * C.Δ * ‖deriv C.B u‖ ≤ κ)
    (s : Finset ι) {M R : ℝ} (hM : 0 < M) (hS : 0 < S)
    (hCutoff : C.cutoff = QG.Scalar.Laboratory.labMomentumClip M)
    (hUse : uses C (StageParity.drive D S))
    (hSep : ∀ j : Fin g.length, QG.Scalar.Laboratory.labStepSeparated (g.get j))
    (hSlots : ∀ j : Fin g.length, ∀ i ∈ s, i ∉ gateSlots (g.get j))
    (J : Unitary x.H x.H) (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 4)
    (hY : ∀ u i, u ∈ Icc (-1 : ℝ) 4 → i ∈ s → HasDerivAt (y i) (deriv (y i) u) u)
    (hOff : ∀ u i, u ∈ Icc (-1 : ℝ) 4 → i ∉ s → deriv (y i) u = 0)
    (hRate : ∀ u ∈ Icc (-1 : ℝ) 4, ∑ i ∈ s, |deriv (y i) u| ≤ R) :
    ∃ G : ℝ → Unitary x.H x.H, (∀ z, G a z = z) ∧
      (∀ u z, HasDerivAt (fun t => G t z) ((-Complex.I) • (∑ j, C.rate j u • C.K j) (G u z)) u) ∧
      ∀ b ∈ Icc (-1 : ℝ) 4, ∀ v : x.H.E, (∀ i ∈ s, v ∈ zeroOccupation D.toColumns i) →
        ∀ θ, |θ| ≤ C.Δ →
        ‖pilotShiftAt A s y b (G b v) -
          T.U θ (S * b) ((T.U θ (S * a)).symm (pilotShiftAt A s y a v))‖ ≤
            ((R * (3 / M)) * |b - a| + κ) * ‖v‖ :=
  pilotGate_signed_compare (circleWithAllowance C hAllowance)
    (trajectoryWithAllowance C T hAllowance) s hM hS hCutoff hUse hSep hSlots J hJ ha hY hOff hRate

end QG.Scalar.Measurements.Laboratory
