import QG.Approximation.Symbols.Polarization
import QG.Approximation.Symbols.Window

/-! Even angular cutoffs. The aperture only has to resolve projective lines once all the diagonal Gram entries have been fixed. -/

noncomputable section
open Set Filter NormedSpace
open scoped Topology ContDiff InnerProductSpace
namespace QG.Approximation
open ScalarModel

def angleError (p k : Space3) := ‖perpendicular (normalize p) (normalize k)‖

def aperture (δ : ℝ) (p k : Space3) :=
  taper δ⁻¹ (perpendicular (normalize p) (normalize k))

theorem normalized_smooth {k : Space3} (hk : k ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : Space3 => NormedSpace.normalize y) k :=
  ((contDiffAt_id.norm ℝ hk).inv (norm_ne_zero_iff.mpr hk)).smul contDiffAt_id

theorem perpendicular_smooth (n : Space3) :
    ContDiff ℝ ∞ (fun w => perpendicular n w) :=
  contDiff_id.sub ((contDiff_const.inner ℝ contDiff_id).smul contDiff_const)

theorem angleError_continuous (p : Space3) {k : Space3} (hk : k ≠ 0) :
    ContinuousAt (angleError p) k :=
  ((perpendicular_smooth _).continuous.continuousAt.comp
    (normalized_smooth hk).continuousAt).norm

theorem aperture_smooth (δ : ℝ) (p : Space3) {k : Space3} (hk : k ≠ 0) :
    ContDiffAt ℝ ∞ (aperture δ p) k :=
  (taper_growth δ⁻¹).1.contDiffAt.comp k
    ((perpendicular_smooth _).contDiffAt.comp k (normalized_smooth hk))

theorem aperture_even (δ : ℝ) (p k : Space3) : aperture δ p (-k) = aperture δ p k := by
  rw [aperture,normalize_neg,show perpendicular (normalize p) (-normalize k) =
    -perpendicular (normalize p) (normalize k) by
      rw [perpendicular,perpendicular,inner_neg_right,neg_smul]; abel,taper_even]
  rfl

theorem aperture_ray (δ : ℝ) (p k : Space3) {r : ℝ} (hr : 0 < r) :
    aperture δ p (r • k) = aperture δ p k := by
  rw [aperture,normalize_smul_of_pos hr]
  rfl

theorem aperture_one (δ : ℝ) {p : Space3} (hp : p ≠ 0) :
    aperture δ p p = 1 := by
  rw [aperture,(perpendicular_zero (norm_normalize hp)).mpr ⟨1,(one_smul _ _).symm⟩,
    taper,smul_zero]
  exact window.one_of_mem_closedBall (by simp [show window.rIn = 1 from rfl])

theorem aperture_support {δ : ℝ} (hδ : 0 < δ) {p k : Space3} (h : aperture δ p k ≠ 0) :
    angleError p k < 2*δ :=
  lt_of_not_ge fun h' => h (taper_outside hδ h')

theorem angleError_line {p k : Space3} (hp : p ≠ 0) (he : angleError p k = 0) :
    OverLine k p := by
  obtain ⟨r,hr⟩ := (perpendicular_zero (norm_normalize hp)).mp (norm_eq_zero.mp he)
  exact ⟨‖k‖*r*‖p‖⁻¹,by
    rw [← smul_smul,← smul_smul]
    change k = ‖k‖ • r • normalize p
    rw [← hr,norm_smul_normalize]⟩

end QG.Approximation
