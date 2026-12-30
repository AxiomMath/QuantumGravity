import QG.Scalar.Laboratory.Communication.Probes.PolarSlots
import QG.Scalar.Laboratory.Communication.Probes.ProjectedLeg

/-! The four choices of the two free slots in the screened Wick contraction. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open ProbeTerm Boson.TensorTests
open private realPlane_rows from QG.Scalar.Laboratory.Communication.Probes.PlanePartial
open private screenCoordinate_norm_le_one from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideWeight

theorem partial_slots {L D : MomentumPair → ℂ}
    (hL : MemLp L 2 volume) (hD : MemLp D 2 volume)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (i j a b : Component) :
    (∫ k, partialPlane L (fun x => polarShift f g x i) k *
      partialPlane D (fun x => polarShift f g x j) (-k) * screenCoordinate b k a) =
      ∑ e : Bool, ∑ d : Bool, (legCoefficient e * legCoefficient d) *
        ∫ k, partialPlane L (fun x => slot e f g x i) k *
          partialPlane D (fun x => slot d f g x j) (-k) * screenCoordinate b k a := by
  have hSplit {K : MomentumPair → ℂ} (hK : MemLp K 2 volume) (c : Component) :
      ∀ᵐ k ∂volume, partialPlane K (fun x => polarShift f g x c) k =
        ∑ e : Bool, legCoefficient e * partialPlane K (fun x => slot e f g x c) k := by
    filter_upwards [realPlane_rows hK] with k hk
    have hInt (e : Bool) : Integrable (fun x => realPlane K (x,k) * slot e f g x c) volume :=
      hk.integrable_mul (slot_mem e hf hg c)
    have hExpand (x : Space3) :
        realPlane K (x,k) * polarShift f g x c =
          ∑ e : Bool, legCoefficient e * (realPlane K (x,k) * slot e f g x c) := by
      rw [polar_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun e _ => by ring)
    unfold partialPlane
    simp_rw [hExpand, integral_finsetSum Finset.univ (fun e _ => (hInt e).const_mul (legCoefficient e)),
      integral_const_mul]
  let A (e : Bool) := partialPlane L (fun x => slot e f g x i)
  let B (d : Bool) := partialPlane D (fun x => slot d f g x j)
  let V (e d : Bool) (k : Space3) := A e k * B d (-k) * screenCoordinate b k a
  have hNeg := Measure.measurePreserving_neg (volume : Measure Space3)
  have hInt (e d : Bool) : Integrable (V e d) volume := by
    have hA := partialPlane_mem hL (slot_mem e hf hg i)
    have hB : MemLp (fun k : Space3 => B d (-k)) 2 volume :=
      (partialPlane_mem hD (slot_mem d hf hg j)).comp_measurePreserving hNeg
    have hu : Integrable (fun k => A e k * B d (-k)) volume := hA.integrable_mul hB
    refine hu.norm.mono' (hu.aestronglyMeasurable.mul (measurable_screenCoordinate b a).aestronglyMeasurable)
      (Eventually.of_forall fun k => ?_)
    change ‖A e k * B d (-k) * screenCoordinate b k a‖ ≤ ‖A e k * B d (-k)‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (screenCoordinate_norm_le_one b a k)
  have hSum :
      (fun k => partialPlane L (fun x => polarShift f g x i) k *
        partialPlane D (fun x => polarShift f g x j) (-k) * screenCoordinate b k a) =ᵐ[volume]
        fun k => ∑ e : Bool, ∑ d : Bool, (legCoefficient e * legCoefficient d) * V e d k := by
    filter_upwards [hSplit hL i, hNeg.quasiMeasurePreserving.ae (hSplit hD j)] with k h₁ h₂
    rw [h₁, h₂, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun d _ => by simp only [V, A, B]; ring)
  rw [integral_congr_ae hSum, integral_finsetSum Finset.univ (fun e _ =>
    integrable_finsetSum Finset.univ (fun d _ =>
      (hInt e d).const_mul (legCoefficient e * legCoefficient d)))]
  apply Finset.sum_congr rfl
  intro e _
  rw [integral_finsetSum Finset.univ (fun d _ =>
    (hInt e d).const_mul (legCoefficient e * legCoefficient d))]
  simp only [integral_const_mul, V, A, B]

end QG.Scalar.Measurements.Laboratory
