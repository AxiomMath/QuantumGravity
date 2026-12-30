import QG.Scalar.Scattering.Delay.FieldDelayMeshClose
import QG.Scalar.Scattering.Delay.FieldPositionClose

/-! Field action of the installed delay masks, mesh flows, and pulse. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical RadialDelay LogMass

variable {c : Constants} {x : Realized c} {M : UpperMesh}
set_option autoImplicit false

/-- The installed close-position compression preserves the field families at each end. -/
theorem fieldDelayB (x : Realized c) (g : Bump) (n : ℕ) (D : ℝ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (B x g n D) :=
  fieldDelayB_of_positionClose x g n D out (fieldPositionClose c g D)

theorem fieldDelayLna (x : Realized c) (d : Design c M) (n : ℕ) (a : ℤ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (Lna x d n a) :=
  fieldDelayLna_of_B x d n a out (fieldDelayB x d.g n (d.D n) out)

theorem fieldDelayLI (x : Realized c) (d : Design c M) (j : ℕ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (LI x d j) :=
  fieldDelayLI_of_B x d j out (fun n => fieldDelayB x d.g n (d.D n) out)

theorem fieldDelayCircleMesh (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (s : ℝ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (delayCircleMesh p A d ϑ s)) :=
  fieldDelayCircleMesh_of_close p A d ϑ s out (fun n a => fieldDelayLna x d n a out)

theorem fieldDelayCanonicalSecond (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (s : ℝ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (unitaryOp ((delayCanonicalPulse p A d ϑ).second.run s)) :=
  fieldDelayCanonicalSecond_of_close p A d ϑ s out (fun n a => fieldDelayLna x d n a out)

private theorem delayFlow_symm (F : Canonical.RadialGroup.Flow x) (s : ℝ) :
    (F.run s).symm = F.run (-s) := by
  ext v
  apply (F.run s).injective
  rw [(F.run s).apply_symm_apply, ← F.group, add_neg_cancel, F.zero]

theorem fieldDelayActiveMesh_symm (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (s : ℝ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (unitaryOp ((delayCanonicalPulse p A d ϑ).first.run s).symm) := by
  rw [delayFlow_symm]
  exact fieldDelayActiveMesh p A d ϑ (-s) out

theorem fieldDelayCanonicalSecond_symm (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (s : ℝ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (unitaryOp ((delayCanonicalPulse p A d ϑ).second.run s).symm) := by
  rw [delayFlow_symm]
  exact fieldDelayCanonicalSecond p A d ϑ (-s) out

theorem fieldDelayPhysicalPulse (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (inverse out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (unitaryOp (if inverse then (delayPhysicalPulse p A d ϑ).symm else delayPhysicalPulse p A d ϑ)) :=
  fieldDelayPhysicalPulse_of_close p A d ϑ inverse out (fun n a => fieldDelayLna x d n a out)

theorem fieldDelayCanonicalPulse (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (inverse out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (unitaryOp (if inverse then (delayCanonicalPulse p A d ϑ).apply.symm else
        (delayCanonicalPulse p A d ϑ).apply)) :=
  fieldDelayCanonicalPulse_of_close p A d ϑ inverse out (fun n a => fieldDelayLna x d n a out)

end QG.Scalar.Scattering
