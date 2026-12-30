import QG.Scalar.Laboratory.Communication.Probes.PlaneDouble

/-! Splitting the single internal Wick leg on its physical screen. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory.ProbeTerm

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open Boson.TensorTests
open private screenCoordinate_norm_le_one from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideWeight

theorem planes_projected {L : Spins 3 → MomentumPair → ℂ} (hL : ∀ i, MemLp (L i) 2 volume)
    {F : Amp} (hF : ∀ i, MemLp (fun k => F k i) 2 volume) :
    planes L F (planeLeg L F) =
      ∑ s : Spins 3, ∑ t : Spins 3, ∫ k,
        partialPlane (L s) (fun x => F x (s 1)) k *
          partialPlane (L t) (fun x => F x (t 1)) (-k) * screenCoordinate (t 2) k (s 2) := by
  let W (s : Spins 3) := partialPlane (L s) (fun k => F k (s 1))
  let G (s t : Spins 3) (k : Space3) := W t (-k) * screenCoordinate (t 2) k (s 2)
  have hW (s : Spins 3) : MemLp (W s) 2 volume := partialPlane_mem (hL s) (hF (s 1))
  have hG (s t : Spins 3) : MemLp (G s t) 2 volume := by
    have href : MemLp (fun k : Space3 => W t (-k)) 2 volume :=
      (hW t).comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure Space3))
    refine href.norm.mono'
      (href.aestronglyMeasurable.mul (measurable_screenCoordinate (t 2) (s 2)).aestronglyMeasurable)
      (Eventually.of_forall fun k => ?_)
    change ‖W t (-k) * screenCoordinate (t 2) k (s 2)‖ ≤ ‖W t (-k)‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (screenCoordinate_norm_le_one (t 2) (s 2) k)
  unfold planes
  apply Finset.sum_congr rfl
  intro s _
  have hLeg (k : Space3) : planeLeg L F k (s 2) = ∑ t : Spins 3, G s t k := by
    simp only [planeLeg, Finset.sum_apply, screened, Pi.smul_apply, smul_eq_mul, G, W]
  have hLegMem : MemLp (fun k => planeLeg L F k (s 2)) 2 volume := by
    simp_rw [hLeg]
    exact memLp_finsetSum Finset.univ (fun t _ => hG s t)
  rw [← partialPlane_pair (hL s) (hF (s 1)) hLegMem]
  change (∫ k, W s k * planeLeg L F k (s 2)) =
    ∑ t : Spins 3, ∫ k, W s k * W t (-k) * screenCoordinate (t 2) k (s 2)
  have hInt (t : Spins 3) : Integrable (fun k => W s k * G s t k) volume :=
    (hW s).integrable_mul (hG s t)
  simp_rw [hLeg, Finset.mul_sum]
  rw [integral_finsetSum _ (fun t _ => hInt t)]
  exact Finset.sum_congr rfl (fun t _ =>
    integral_congr_ae (Eventually.of_forall fun k => (mul_assoc _ _ _).symm))

theorem phase_screen (a b : Component) (k : Space3) :
    legPhase false a * legPhase true b * screenCoordinate b k a =
      screenCoordinate b k a := by
  rcases a with ⟨i,j⟩ | ⟨⟩ <;> rcases b with ⟨p,q⟩ | ⟨⟩ <;>
    simp [legPhase, sc, screenCoordinate, ← pow_two, Complex.I_sq]

end QG.Scalar.Measurements.Laboratory.ProbeTerm
