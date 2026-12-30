import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOrdering

/-! Compute the symmetry of each actual ordered axis without postulating
a later release placement. The inverse rotation on the opposite cell
uses the complex conjugate of the positive spin matrix. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Canonical.MovingProduct (Cell)
open Canonical.ReserveFibre (spinEntry)
open QG.Scalar.Binding.GlobalTableSpectrum (floor)
open QG.Scalar.Binding.MovingCellInternal (Allowed complement basis)
open QG.Scalar.Binding.MovingDigitSupply (digits)
open QG.Scalar.Binding.MovingAttachmentRotation (restLift signedSpinEntry withMagnetic)
open QG.Scalar.Binding.OccupiedOrdering (ordered positive extracted)
open private reverse_preserving from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedBandActions

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ} (D : QG.Scalar.Binding.OccupiedReserve x p n C τ)
    (μ : Measure Front.Fine) [IsFiniteMeasure μ] (hrev : MeasurePreserving Front.reverse μ μ)
    (hpos : ∀ j, 0 < μ {q | q.1.1 = j}) {N : ℕ → ℕ → ℕ}
    (entries : ∀ j k, Fin (N j k) → Lp x.H.E 2 (μ.prod (volume : Measure ℝ)))

local notation "ν" => μ.prod (volume : Measure ℝ)
local notation "mate" => x.θ.boundary.symmetry.mate
local notation "sign" => x.θ.boundary.symmetry.sign

/-- One basis for both parities, with the quotient digit retained. -/
def orderedRead (a : Cell) (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty) :
    (complement (digits a.scaleIndex)).E →ₗᵢ[ℂ] Lp x.H.E 2 ν :=
  (ordered D μ hrev hpos entries {a with parity := false} rfl ha.1 ha.2).read a.parity

local notation "read" => orderedRead D μ hrev hpos entries

theorem orderedRead_mate (a : Cell) (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty)
    (i : Allowed (digits a.scaleIndex)) :
    ∀ᵐ e ∂ν, read a.mate ha (basis _ i) e = mate (read a ha (basis _ i) e) :=
  QG.Scalar.Binding.OccupiedMateAxes.ordered_read_mate x μ (positive D μ hrev hpos entries) a ha.1 ha.2 a.parity i

theorem orderedRead_sign (a : Cell) (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty)
    (i : Allowed (digits a.scaleIndex)) :
    ∀ᵐ e ∂ν, sign (read a ha (basis _ i) (Front.reverse e.1,e.2)) =
      (-1 : ℂ)^a.hardCount • read a ha (basis _ i) e := by
  rcases a with ⟨j, s, parity, k⟩
  let a : Cell := ⟨j, true, parity, k⟩
  let z := (-1 : ℂ)^a.hardCount
  have hs : ∀ᵐ e ∂ν, sign (read a ha (basis _ i) (Front.reverse e.1,e.2)) =
      z • read a ha (basis _ i) e :=
    QG.Scalar.Binding.OccupiedPhysicalAxes.read_sign D μ hrev ⟨j,true,false,k⟩ (hpos j) ha.2
      (extracted μ hrev ⟨j,true,false,k⟩ (entries j k)) parity i
  cases s
  · have h := orderedRead_mate D μ hrev hpos entries a ha i
    filter_upwards [h, (reverse_preserving hrev).quasiMeasurePreserving.ae h, hs] with e h₁ h₂ h₃
    change sign (read a.mate ha (basis _ i) (Front.reverse e.1,e.2)) =
      z • read a.mate ha (basis _ i) e
    rw [h₁, h₂, ← QG.Scalar.Binding.RowSign.mate_sign x, h₃]
    let M := QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry
    refine (map_smulₛₗ M z (read a ha (basis _ i) e)).trans ?_
    change conj z • mate (read a ha (basis _ i) e) = _
    simp only [z, map_pow, map_neg, map_one]
  · exact hs

theorem orderedRead_rotate (a : Cell) (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (i : Allowed (digits a.scaleIndex)) :
    ∀ᵐ e ∂ν, (x.F.boost A).symm (read a ha (basis _ i) e) =
      ∑ l : Fin (2 * i.1.2.2.1 + 1), signedSpinEntry a (restLift A hA) i.1.2.2.1 i.1.2.2.2 l •
        read a ha (basis _ (withMagnetic i l)) e := by
  rcases a with ⟨j, s, parity, k⟩
  let a : Cell := ⟨j, true, parity, k⟩
  let U := x.F.boost A
  let W (l : Fin (2 * i.1.2.2.1 + 1)) := spinEntry (restLift A hA) i.1.2.2.1 i.1.2.2.2 l
  have hrot : ∀ᵐ e ∂ν, U.symm (read a ha (basis _ i) e) =
      ∑ l, W l • read a ha (basis _ (withMagnetic i l)) e :=
    QG.Scalar.Binding.OccupiedPhysicalAxes.read_rotate D μ hrev ⟨j,true,false,k⟩ (hpos j) ha.2
      (extracted μ hrev ⟨j,true,false,k⟩ (entries j k)) A hA parity i
  cases s
  · have commute (v : x.H.E) : U.symm (mate v) = mate (U.symm v) := by
      apply U.injective
      rw [U.apply_symm_apply, ← QG.Scalar.Binding.BindingSourceMate.rotation x A hA (U.symm v), U.apply_symm_apply]
    have hm := orderedRead_mate D μ hrev hpos entries a ha
    have hmag := ae_all_iff.mpr fun l : Fin (2 * i.1.2.2.1 + 1) => hm (withMagnetic i l)
    filter_upwards [hm i, hmag, hrot] with e he hmag' hrot'
    change U.symm (read a.mate ha (basis _ i) e) =
      ∑ l, conj (W l) • read a.mate ha (basis _ (withMagnetic i l)) e
    rw [he, commute, hrot']
    let M := QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry
    let v (l : Fin (2 * i.1.2.2.1 + 1)) := read a ha (basis _ (withMagnetic i l)) e
    change M (∑ l, W l • v l) = _
    refine (map_sum M _ _).trans (Finset.sum_congr rfl fun l _ => ?_)
    exact (map_smulₛₗ M (W l) (v l)).trans (congrArg (conj (W l) • ·) (hmag' l).symm)
  · exact hrot

end QG.Scalar.Integration.RegisteredClockBlocks
