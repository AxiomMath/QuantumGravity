import QG.Scalar.Integration.Shapes.RegisteredShapeCopies
import QG.Scalar.Integration.Shapes.RegisteredNativeCopies

/-! The physical raw enclosure on the stopped flights. It uses the
original setting as its key and the stopped price at the selected
partner mesh, with a common choice at every copy depth. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid.Family

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open QG.Scalar.Microscopic.PhysicalOpeningFrames (frameHaar frameHaar_uniform)
open QG.Scalar.Microscopic.PhysicalPolygonResidualSupport (Windows)
open RegisteredClockBlocks (LineFlights)
open RawCopies (initialIndex)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

variable {c : Constants} {x : Realized c} {s : Schedule} {n N : ℕ} {P : LineFlights x s}
    (D : Family P.active n N) (q : Fin n) (floor : ∀ t : P.Live, N ≤ t.val.1)
    (d : ∀ t : P.Live, Mesh t.val) (τ : ℝ) (C : ℕ → ℝ)
    (cost : ∀ t : P.Live, C t.val.1 ≤ r t.val.1 ^ (1/10 : ℝ))

include D floor cost in
private theorem windows (t : P.Live) : Windows t.val (C t.val.1) := by
  have hR : (2 : ℝ)^20 ≤ r t.val.1 :=
    pow_le_pow_right₀ (by norm_num) ((by decide : 20 ≤ 100).trans
      (D.scalarFloor.trans (floor t)))
  have hR₁ : 1 ≤ r t.val.1 := (by norm_num : (1 : ℝ) ≤ (2:ℝ)^20).trans hR
  have h32 : (32 : ℝ) ≤ r t.val.1 ^ (1/4 : ℝ) := by
    have he : ((2 : ℝ)^20)^(1/4 : ℝ) = 32 := by
      rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      rw [show (20 : ℕ) * (1/4:ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [← he]
    exact Real.rpow_le_rpow (by positivity) hR (by norm_num)
  exact ⟨(by norm_num : (2 : ℝ) < 32).trans_le
      (h32.trans (Real.rpow_le_rpow_of_exponent_le hR₁ (by norm_num))),
    (by norm_num : (25 : ℝ) ≤ 32).trans
      (h32.trans (Real.rpow_le_rpow_of_exponent_le hR₁ (by norm_num))), cost t⟩

local notation "supply" => D.exists_copies q floor x d
    (fun t => initialIndex (d t) P.stopped) (fun _ => τ) (fun t => C t.val.1)
    (windows D floor C cost)

def successor : Iso x.H x.H := (supply).choose

/-- The full raw data for the measured construction. The upper bound
at a key uses its own dyad, independently of the earlier reserve cap. -/
def raw (C₀ : ℝ) (small : τ ≤ 1/2048)
    (entry : ∀ t : P.Live, mass t.val (initialIndex (d t) P.stopped) ≤ 2 * t.val.2.1) :
    RawCopies x (D.successor q floor d τ C cost) C₀ N where
  Key := P.Live
  s := Subtype.val
  μ := fun _ => frameHaar
  uniform := fun _ => frameHaar_uniform
  chart := D.chart q floor
  physical := D.physical q floor
  separate := D.separated q floor
  packed := D.packed q floor
  mesh := d
  shapes := D.shapes q floor
  initial := fun t => initialIndex (d t) P.stopped
  τ := fun _ => τ
  C := fun t => C t.val.1
  copies := (supply).choose_spec.some
  floor := floor
  band := P.band
  entry := entry
  price := fun t => (cost t).trans (le_max_right _ _)
  small := fun _ => small

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid.Family
