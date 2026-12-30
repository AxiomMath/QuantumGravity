import QG.Scalar.Laboratory.Resets.PathResetProfile
import QG.Scalar.Laboratory.Resets.ResetNumberRotation

/-! Number graph of the unchanged physical path packet. -/

noncomputable section
open MeasureTheory
namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Oscillator Approximation
open private pathPacketProfile pathPacketProfile_memLp from QG.Scalar.Laboratory.Paths.PathPacket
open private pathPacketProfile_compact pathPacketProfile_smooth from QG.Scalar.Laboratory.Resets.PathResetProfile
open private coordinateId coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber

open private shiftedNumberSchwartz_graph from QG.Scalar.Laboratory.Resets.ResetNumberRotation

variable {c : Constants} {l : Layout} {r : ℝ}

/-- The reset's four installed wave packets form a single Schwartz column. -/
def pathPacketSchwartz (R : Reset l r c) : SchwartzMap (Coord 4) ℂ :=
  HasCompactSupport.toSchwartzMap (pathPacketProfile_compact R) (pathPacketProfile_smooth R)

/-- The Schwartz column represents the actual memory vector on Lebesgue space. -/
theorem pathPacketSchwartz_toLp (R : Reset l r c) :
    coordL2 (pathPacketSchwartz R) = pathPacketVector R := by
  apply Lp.ext
  exact ((pathPacketSchwartz R).coeFn_toLp 2 volume).trans
    (show (⇑(pathPacketVector R) : Coord 4 → ℂ) =ᵐ[volume] pathPacketProfile R by
      exact (pathPacketProfile_memLp R).coeFn_toLp).symm

/-- The same installed packet has a first ordinary number graph vector, which
can be held fixed as the number of field modes increases. -/
theorem pathPacketNumber_graph (R : Reset l r c) :
    ∃ w : Osc 4, Graph (numberOp one_pos (coordinateId 4) 1) (pathPacketVector R) w := by
  rw [← pathPacketSchwartz_toLp]
  exact ⟨_, shiftedNumberSchwartz_graph 1 (pathPacketSchwartz R)⟩

end QG.Scalar.Laboratory
