import QG.Scalar.Scattering.Collision.Generators.FieldOrdinary
import QG.Scalar.Scattering.Radial.RadialMotionCore
import QG.Scalar.Scattering.RadialRegistration

/-! Transport signed motion and field action through the bounded count extension. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Recognition Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false

variable {c : Constants} {F : ℕ → Op completedHilbert} {L : Op completedHilbert}

/-- Count preservation lets both sides of the signed motion law use the same row. -/
theorem count_extension_motion
    (hL : ∀ n (v : completedHilbert.E), finiteCount (base c) n v → L v = F n v)
    (M : RadialMotion)
    (hF : ∀ n, Function.Commute (Complex.I • F n : Op completedHilbert) (M.act (base c))) :
    Function.Commute (Complex.I • L : Op completedHilbert) (M.act (base c)) := by
  let T : Op completedHilbert := Complex.I • L
  let A := M.act (base c)
  have hA : Continuous A := M.continuous_act (base c)
  have hComm : (fun v => T (A v)) = fun v => A (T v) := by
    refine Continuous.ext_on (dense_collisionCore (base c)) (T.continuous.comp hA)
      (hA.comp T.continuous) ?_
    rintro v ⟨n, _, _, hv⟩
    have hAv := M.count (x := base c) hv
    change Complex.I • L (A v) = A (Complex.I • L v)
    rw [hL n (A v) hAv, hL n v hv]
    exact hF n v
  exact congrFun hComm

/-- A single finite-count row acts on the entire input field family. -/
theorem count_extension_field
    (hL : ∀ n (v : completedHilbert.E), finiteCount (base c) n v → L v = F n v)
    (out : Bool)
    (hF : ∀ n, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (F n)) :
    FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) L := by
  intro u hu
  obtain ⟨n, hn⟩ := fieldFamilies_count (x := base c) hu
  have hEq : (fun t => F n (u t)) = fun t => L (u t) :=
    funext fun t => (hL n (u t) (hn t)).symm
  exact hEq ▸ hF n u hu

end QG.Scalar.Integration.RegisteredSplitting
