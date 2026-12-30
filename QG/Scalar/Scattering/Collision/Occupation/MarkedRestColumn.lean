import QG.Scalar.Scattering.Collision.Occupation.MarkedRestKernel
import QG.Scalar.Scattering.LateTime.Groups.BoundedKernelColumns

/-! The physical Hilbert-space column and its exact fixed-total pairing. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem markedRestKernel_bdd (A : CollisionData) (c : Constants) {P : Four}
    (hA : A.Rs ≤ 1/2) (hP : P ∈ futureCone) (hz : c.vertex * invariantMass P < 1) :
    ∃ B : ℝ, ∀ uv : AngularIndex × MarkedRestIndex, ‖markedRestKernel A c P uv.1 uv.2‖ ≤ B := by
  obtain ⟨C, _, b, h⟩ := exists_markedRestKernel_bound c
  refine ⟨_, fun uv => h A P hA hP hz uv.1 uv.2⟩

set_option maxHeartbeats 1000000 in
private theorem measurable_markedRestKernel_fixed (A : CollisionData) (c : Constants) (P : Four) :
    Measurable (fun uv : AngularIndex × MarkedRestIndex => markedRestKernel A c P uv.1 uv.2) := by
  let f (Q : Four) (uv : AngularIndex × MarkedRestIndex) := markedRestKernel A c Q uv.1 uv.2
  have h : Measurable (Function.uncurry f) := measurable_markedRestKernel A c
  exact h.of_uncurry_left (x := P)

/-- The physical marked column at each incoming angle and spin. The
outgoing L² measure is the exact unit-rest shape and spin measure. -/
def markedRestColumn (A : CollisionData) (c : Constants) {P : Four}
    (hA : A.Rs ≤ 1/2) (hP : P ∈ futureCone) (hz : c.vertex * invariantMass P < 1)
    (u : AngularIndex) : Lp ℂ 2 markedRestPhase :=
  boundedKernelColumn (measurable_markedRestKernel_fixed A c P)
    (markedRestKernel_bdd A c hA hP hz).choose_spec u

theorem markedRestColumn_ae_eq (A : CollisionData) (c : Constants) {P : Four}
    (hA : A.Rs ≤ 1/2) (hP : P ∈ futureCone) (hz : c.vertex * invariantMass P < 1)
    (u : AngularIndex) :
    ⇑(markedRestColumn A c hA hP hz u) =ᵐ[markedRestPhase] fun v => markedRestKernel A c P u v :=
  boundedKernelColumn_ae_eq _ _ _

/-- The physical marked column is square-integrable with respect to the
incoming angle/spin measure, without discarding any outgoing spin slot. -/
theorem memLp_markedRestColumn (A : CollisionData) (c : Constants) {P : Four}
    (hA : A.Rs ≤ 1/2) (hP : P ∈ futureCone) (hz : c.vertex * invariantMass P < 1) :
    MemLp (markedRestColumn A c hA hP hz) 2 angularPhase := by
  unfold angularPhase
  exact memLp_boundedKernelColumn _ _

/-- The exact squared rest norm of the physical column is the integrated
squared marked coefficient on the outgoing shape and spin measure. -/
theorem norm_markedRestColumn_sq_eq (A : CollisionData) (c : Constants) {P : Four}
    (hA : A.Rs ≤ 1/2) (hP : P ∈ futureCone) (hz : c.vertex * invariantMass P < 1)
    (u : AngularIndex) :
    ‖markedRestColumn A c hA hP hz u‖ ^ 2 =
      ∫ v, ‖markedRestKernel A c P u v‖ ^ 2 ∂markedRestPhase :=
  norm_boundedKernelColumn_sq_eq _ _ _

/-- At a fixed total the physical marked contraction with arbitrary L²
angle and shape labels is the Hilbert pairing with the marked column. -/
theorem markedRestColumn_inner (A : CollisionData) (c : Constants) {P : Four}
    (hA : A.Rs ≤ 1/2) (hP : P ∈ futureCone) (hz : c.vertex * invariantMass P < 1)
    (u : Lp ℂ 2 angularPhase) (v : Lp ℂ 2 markedRestPhase) :
    ⟪v, ∫ x, u x • markedRestColumn A c hA hP hz x ∂angularPhase⟫_ℂ =
      ∫ x, ∫ y, conj (v y) * markedRestKernel A c P x y * u x ∂markedRestPhase ∂angularPhase := by
  let : IsFiniteMeasure angularPhase := by unfold angularPhase; infer_instance
  exact boundedKernelColumn_inner _ _ _ _

end QG.Scalar.Scattering
