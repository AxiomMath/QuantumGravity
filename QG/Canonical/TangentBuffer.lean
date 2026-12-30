import QG.Canonical.RegularSlices
import QG.Canonical.SmallBranch

/-! The public size and duration may be attained. The derivative tests use
the same solved flow on an open neighbourhood of the input parameters and
on a time interval strictly larger than the advertised closed interval. -/

noncomputable section
open MeasureTheory
open scoped ContDiff Topology

namespace QG.Canonical.TangentBuffer

open ScalarModel BH.RegularFlow

universe u

variable {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]

def SmoothFamily (z : P → Amp) (O : Set P) : Prop :=
  (∀ p ∈ O, SmoothEnergy (z p)) ∧ ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ z) O

structure Neighbourhood (c : Constants) (radius : ℝ) (grad : Amp → Amp)
    (lift : Amp → Aux) (flow : Amp → ℝ → Amp) (z : P → Amp) (p : P)
    (O : Set P) (δ T : ℝ) where
  domain : Set P
  openDomain : IsOpen domain
  centre : p ∈ domain
  contained : domain ⊆ O
  size : ℝ
  sizeBuffer : δ < size
  horizon : ℝ
  timeBuffer : T < horizon
  equation : ∀ u ∈ domain, SmoothEnergy (z u) ∧ xNorm 6 (z u) ≤ size ∧
    solves radius grad (z u) (flow (z u)) horizon ∧
    RegularSlices.Reconstructs c lift (flow (z u)) horizon
  planes : ∀ m, ContDiffOn ℝ ∞ (fun u : P × ℝ => coordinates m (flow (z u.1) u.2))
    (domain ×ˢ Set.Ioo (-horizon) horizon)

theorem Neighbourhood.publicTime {c : Constants} {radius : ℝ} {grad : Amp → Amp}
    {lift : Amp → Aux} {flow : Amp → ℝ → Amp} {z : P → Amp} {p : P} {O : Set P} {δ T : ℝ}
    (N : Neighbourhood c radius grad lift flow z p O δ T) {t : ℝ} (ht : |t| ≤ T) :
    t ∈ Set.Ioo (-N.horizon) N.horizon := by
  have h := abs_lt.mp (ht.trans_lt N.timeBuffer)
  exact ⟨h.1, h.2⟩

structure Flow (c : Constants) (radius small time : ℝ) (grad : Amp → Amp)
    (lift : Amp → Aux) (flow : Amp → ℝ → Amp) : Prop where
  near : ∀ n (z : (Fin n → ℝ) → Amp) O p δ, IsOpen O → p ∈ O → SmoothFamily z O →
    xNorm 6 (z p) ≤ δ → δ ∈ Set.Ioc 0 small →
    Nonempty (Neighbourhood c radius grad lift flow z p O δ (time/δ))

/-- The data actually presented to the reading or source solve belong to
the common smooth stationary class, with its selected stationary lift. -/
structure OnBranch {c : Constants} {radius : ℝ} {lift : Amp → Aux}
    (B : SmallBranch.StationaryClass c radius lift) (y : Amp) : Prop where
  ball : inBall radius y
  smooth : SmoothEnergy y
  stationary : Energy.Stationary c y 0 (lift y)
  smallAux : SmallBranch.smallAux B.auxRadius (lift y)

end QG.Canonical.TangentBuffer
