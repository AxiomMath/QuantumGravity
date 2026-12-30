import QG.Scalar.Laboratory.Communication.Probes.ProbePlane
import QG.Scalar.Fields.Reconstruction.ReadingBasis
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideWeight
import QG.Scalar.Geometry.Normalization.Blocks

/-! Screened amplitudes and their pairing with one reflected coordinate. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory.ProbeTerm

open ScalarModel Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open Boson.TensorTests
open private projected_pair from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private screenCoordinate_norm_le_one from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideWeight
open private screenCoordinate_conj_neg from QG.Scalar.Geometry.Normalization.Blocks

def screened (a : Component) (w : Space3 → ℂ) : Amp := fun k => w (-k) • screenCoordinate a k

theorem screened_real (a : Component) {w : Space3 → ℂ} (hw : MemLp w 2 volume)
    (hreal : ∀ k, conj (w (-k)) = w k) : RealSection (screened a w) := by
  have href : MemLp (fun k : Space3 => w (-k)) 2 volume :=
    hw.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure Space3))
  refine ⟨⟨?_, ae_of_all _ fun k => screen_smul _ (screenCoordinate_screen a k)⟩, ?_⟩
  · intro i
    refine href.norm.mono'
      (href.aestronglyMeasurable.mul (measurable_screenCoordinate a i).aestronglyMeasurable)
      (ae_of_all _ fun k => ?_)
    change ‖w (-k) * screenCoordinate a k i‖ ≤ ‖w (-k)‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (screenCoordinate_norm_le_one a i k)
  · apply ae_of_all
    intro k
    funext i
    have hk : conj (w k) = w (-k) := by simpa only [neg_neg] using hreal (-k)
    simp only [realMate, screened, Pi.smul_apply, smul_eq_mul, neg_neg, map_mul, hk,
      screenCoordinate_conj_neg]

theorem screened_pair (a : Component) {w : Space3 → ℂ} (hreal : ∀ k, conj (w (-k)) = w k)
    {G : Amp} (hG : Amplitude G) :
    pairAmp (screened a w) G = ∫ k, w k * G k a := by
  change pairAmp (fun k => w (-k) • screenCoordinate a k) G = ∫ k, w k * G k a
  simpa only [hreal] using projected_pair hG a (fun k => w (-k))

end QG.Scalar.Measurements.Laboratory.ProbeTerm
