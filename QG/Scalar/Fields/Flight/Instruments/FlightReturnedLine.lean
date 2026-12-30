import QG.Canonical.Stations
import QG.Scalar.Fields.Operators.Continuity
import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer

/-! Dilation and inverse transport identify the physical and ordinary returned lines. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson
open Canonical.StationFlags (AxisIndex axis)
open Canonical.Stations (returnedGroup)
open _root_.QG.Scalar.Geometry.DifferenceProof (mapValid mapZero)
open private physicalSectors physicalWeyl_eq from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer

set_option autoImplicit false

/-- Dilation commutes with the real Weyl parameter. On the ordinary
side the tangent inverse is real linear modulo null sets. -/
theorem flight_inverse_line {c : Constants} {x : Realized c} (w : Field x)
    (S : Tangent) (l : ℝ) {f : Amp} (hf : Amplitude f) (t : ℝ) :
    w.W (dilate l (t • f)) = w.W (t • dilate l f) ∧
    x.F.D (S.inverse (t • f)) = x.F.D (t • S.inverse f) := by
  constructor
  · apply congrArg w.W
    funext k i
    simp only [dilate, Pi.smul_apply, Complex.real_smul, mul_left_comm]
  · have hA := S.continuous.2
    have hLeft := mapValid hA (line_valid hf t)
    have hRight := line_valid (mapValid hA hf) t
    rw [physicalWeyl_eq x.F hLeft, physicalWeyl_eq x.F hRight]
    apply (physicalSectors x.F).displacement_congr hLeft hRight
    have hLinear := (hA.choose_spec f hf).2.2 0 zero_amplitude t
    simp only [add_zero] at hLinear
    filter_upwards [hLinear, mapZero hA] with k hk hZero
    simpa only [Pi.add_apply, hZero, Pi.zero_apply, add_zero] using hk

theorem flight_returned_line {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] (S : History → Tangent) (z : Label) {l : ℝ}
    (hl : 0 < l) (s u : ℝ) (T : OscFrame w ι) (I : Finset ι)
    (j : AxisIndex ↥I) (t : ℝ) :
    let f := dilate l⁻¹ (axis T (j.1.val,j.2))
    Amplitude f ∧ w.W (dilate l (t • f)) = w.W (t • axis T (j.1.val,j.2)) ∧
      x.F.D ((S [(z,s)]).inverse (t • f)) =
        x.F.D (t • returnedGroup w S z l u T I (s-u) j) := by
  intro f
  have hAxis : Amplitude (axis T (j.1.val,j.2)) := by
    rcases j with ⟨i, _ | _⟩
    · exact (T.skew.1 i.val).1
    · exact (T.skew.1 i.val).2
  have hf : Amplitude f := dilate_valid (inv_pos.mpr hl) hAxis
  have h := flight_inverse_line w (S [(z,s)]) l hf t
  refine ⟨hf, ?_, ?_⟩
  · exact h.1.trans (congrArg w.W (congrArg (t • ·) (dilate_inverse hl _)))
  · have hDate : u + (s - u) = s := by abel
    simp only [returnedGroup, hDate]
    exact h.2

end QG.Scalar.Fields
