import QG.Scalar.Dynamics.Einstein.MarkedWords.CutImplementer
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleClockFrame

noncomputable section
open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private flight_add flight_pair from QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait

set_option autoImplicit false

private theorem freeFlight_real_smul (T s : ℝ) (f : Amp) :
    freeFlight T (s • f) = s • freeFlight T f := by
  funext k i
  simp only [freeFlight, Pi.smul_apply, Complex.real_smul]
  ring

private theorem freeFlight_boundedReal (T : ℝ) : BoundedReal (freeFlight T) := by
  refine ⟨1, fun f hf => ⟨freeFlight_valid T hf, ?_, ?_⟩⟩
  · simp only [normAmp, flight_pair, one_mul, le_refl]
  · intro g _ s
    rw [flight_add, freeFlight_real_smul]

/-- Free flight and its time reversal define a symplectic tangent on cut labels. -/
def freeCutTangent (T : ℝ) : ScalarModel.Tangent where
  direct := freeFlight T
  inverse := freeFlight (-T)
  continuous := ⟨freeFlight_boundedReal T, freeFlight_boundedReal (-T)⟩
  onto := by
    intro f _
    constructor
    · rw [← freeFlight_add_time, neg_add_cancel, freeFlight_zero]
    · rw [← freeFlight_add_time, add_neg_cancel, freeFlight_zero]
  symplectic := fun f g _ _ => congrArg Complex.im (flight_pair T f g)

/-- The free clock carries displacements by the inverse cut-label flight. -/
theorem freeCut_implements {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (T : ℝ) :
    ImplementsCut S (responseFree x T) (freeCutTangent T) := by
  intro f hf s v
  change S.displacement (s • f) (x.F.free T v) =
    x.F.free T (S.displacement (s • freeFlight (-T) f) v)
  have he : freeFlight T (s • freeFlight (-T) f) = s • f := by
    rw [freeFlight_real_smul, ← freeFlight_add_time, neg_add_cancel, freeFlight_zero]
  rw [hF, S.free_displacement c.quantum T (line_valid (freeFlight_valid (-T) hf) s), he]

end QG.Scalar.Dynamics.Einstein
