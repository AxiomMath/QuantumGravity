import QG.Scalar.Scattering.LateTime.Waves.FieldMany
import QG.Scalar.Scattering.LateTime.Groups.LateTangent

/-! The derivative of a grouped phase in active log mass, multiplied by
the total active energy. All coordinates here are Cartesian frequencies. -/

noncomputable section

open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

variable {n : ℕ}

def lateGroupVector (B : Finset (Fin n)) (k : Shell n) : Space3 :=
  ∑ i ∈ B, k i

def lateGroupEnergy (B : Finset (Fin n)) (k : Shell n) : ℝ :=
  ∑ i ∈ B, ‖k i‖

def LateGroupRegular (η : ℝ) (k : Shell n) : Prop :=
  (∀ B : Finset (Fin n), B.Nonempty → η ≤ ‖lateGroupVector B k‖) ∧
  ∀ B C : Finset (Fin n), B.Nonempty → C.Nonempty → Disjoint B C →
    η ≤ ‖unitDirection (lateGroupVector B k) - unitDirection (lateGroupVector C k)‖

def lateGroupDrift (I B : Finset (Fin n)) (k : Shell n) : Space3 :=
  lateGroupEnergy I k • lateGroupVector (B ∩ I) k -
    lateGroupEnergy (B ∩ I) k • lateGroupVector I k

def lateGroupRate (I : Finset (Fin n)) (π : SignedPhasePartition n) (k : Shell n) : ℝ :=
  ∑ a ∈ π, ⟪unitDirection (lateGroupVector a.1 k), lateGroupDrift I a.1 k⟫_ℝ

end QG.Scalar.Scattering
