import QG.Approximation.Symbols.ShapedTag
import QG.Approximation.Symbols.ProbeValue

/-! The central response factors into a nonzero real constant and one directional coordinate to the prescribed power. Changing the signs of individual center vectors has no effect. -/

noncomputable section
open Set Filter NormedSpace
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel

variable {a b g s : ℕ} {p : Space3}

def centralFactor (c : Constants) (A : ℕ) (j : SourceTensor) (p w : Space3) :=
  (-‖p‖^2)^A * (1 / Real.sqrt (‖p‖^3)) * probeValue c j p w

theorem central_nonzero (c : Constants) (A : ℕ) (j : SourceTensor) {p w : Space3}
    (hp : p ≠ 0) (hw : ¬OverLine w p) : centralFactor c A j p w ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (by positivity)))
    (by positivity)) (probe_nonzero c j hp hw)

def reading (D : Direction) (j : SourceTensor) (p : Space3) (θ : Box a b) :=
  directional D.flow (fieldBox a b j) (angle D.flow (normalize p)) (fieldShape j θ)

theorem rayScale_neg (D : Direction) (θ : Shape b) (k : Space3) :
    rayScale D θ (-k) = rayScale D θ k := by
  simp only [rayScale,logShift,normalize_neg,← D.angular_speed,D.angular_neg]

theorem polarization_neg (j : SourceTensor) (k w : Space3) :
    polarizationAt j (-k) w = polarizationAt j k w := by
  simp only [polarizationAt,normalize_neg,screen_even]

theorem polarization_ray (j : SourceTensor) (D : Direction) (θ : Shape b) (k w : Space3) :
    polarizationAt j (rayChange D θ k) w = polarizationAt j k w := by
  simp only [polarizationAt,rayChange,rayScale,normalize_smul_of_pos (Real.exp_pos _)]

theorem ray_center (D : Direction) (hp : p ≠ 0) (d : ℕ) (j : SourceTensor)
    (θ : Box a b) :
    let t := fieldShape j θ
    Real.sqrt (rayScale D t p ^ 3) * (Profile.radial d ‖p‖).valueAt (spans a b) p
      (rayChange D t p) =
       (reading D j p θ)^d / Real.sqrt (‖p‖^3) := by
  dsimp only
  have hi := ray_radius D j θ p
  rw [Profile.valueAt,shell_one (spans_pos a b) hp ⟨hi.2,hi.1⟩,one_mul]
  simp only [Profile.radial,rayChange,rayScale,halfProfile_shift _ _ _ _ hp,reading,
    directional_value _ _ (norm_normalize hp),add_sub_cancel_right]

def baseTag (a b : ℕ) (hp : p ≠ 0) (d : ℕ) (z : Slot g s) (w : Space3) :=
  (Profile.radial d ‖p‖).column (spans_pos a b) hp w z.column

theorem ideal_center (D : Direction) (A : ℕ) (hp : p ≠ 0) (d : ℕ) (z i : Slot g s)
    (θ : Box a b) (w : Space3) :
    ideal D A (baseTag a b hp d z w) z.field i (θ,p) =
      if i = z then ((-‖p‖^2)^A * (reading D z.field p θ ^ d / Real.sqrt (‖p‖^3))) •
        polarizationAt z.field p w else 0 := by
  simp only [ideal,baseTag,Profile.target]
  split
  · rw [polarization_ray,smul_smul,smul_smul,mul_assoc,ray_center D hp]
  simp only [smul_zero]

theorem ideal_neg (D : Direction) (A : ℕ) (hp : p ≠ 0) (d : ℕ) (z i : Slot g s)
    (θ : Box a b) (w : Space3) :
    ideal D A (baseTag a b hp d z w) z.field i (θ,-p) =
    ideal D A (baseTag a b hp d z w) z.field i (θ,p) := by
  simp only [ideal,baseTag,Profile.target,Profile.valueAt,norm_neg,rayChange,rayScale_neg,
    smul_neg,Profile.even,shell_even,polarization_neg]

theorem amplitude_center (D : Direction) (c : Constants) (A : ℕ) (hp : p ≠ 0)
    (d : ℕ) (z i : Slot g s) (θ : Box a b) (w k v : Space3)
    (hk : k = p ∨ k = -p) (hv : v = w ∨ v = -w) :
    amplitude c z.field k v (ideal D A (baseTag a b hp d z w) z.field i (θ,k)) =
    if i = z then ↑(centralFactor c A z.field p w * reading D z.field p θ ^ d) else 0 := by
  have h : amplitude c z.field k v (ideal D A (baseTag a b hp d z w) z.field i (θ,k)) =
      amplitude c z.field p w (ideal D A (baseTag a b hp d z w) z.field i (θ,p)) := by
    rcases hk with rfl|rfl <;> rcases hv with rfl|rfl <;>
      simp only [ideal_neg,(amplitude_neg ..).1,(amplitude_neg ..).2]
  rw [h,ideal_center]
  split
  · rw [amplitude_smul,probe_eval c z.field hp,centralFactor]
    push_cast
    ring
  rw [amplitude_zero]

end QG.Approximation
