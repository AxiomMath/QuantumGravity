import QG.Scalar.Fields.Peierls.WaitGaugeMultiplierJets
import QG.Scalar.Fields.Peierls.WaitGaugeRestoredJets
import QG.Scalar.Geometry.Dirichlet.ScalarApprox

/-! Strong realization of the spatial remainders in the lapse and shift. -/

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private smoothCompact_spatialJets from QG.Scalar.Fields.Peierls.WaitGaugeRestoredJets

private theorem spatialRemainder_memLp_six {f : Function3} (h₂ : MemLp f 2 volume)
    (hTop : MemLp f ∞ volume) : MemLp f 6 volume := by
  apply (memLp_norm_rpow_iff (p := 6) (q := 3) h₂.aestronglyMeasurable (by norm_num)
    (by simp)).mp
  have he : (6 : ℝ≥0∞) / 3 = 2 := by
    rw [show (6 : ℝ≥0∞) = 2 * 3 by norm_num, ENNReal.mul_div_cancel_right (by norm_num) (by simp)]
  have hMul : MemLp (fun r => ‖f r‖ * ‖f r‖) 2 volume := hTop.norm.fun_mul h₂.norm
  have hp : MemLp (fun r => ‖f r‖ * (‖f r‖ * ‖f r‖)) 2 volume := hTop.norm.fun_mul hMul
  rw [he, show (3 : ℝ≥0∞).toReal = (3 : ℕ) by norm_num]
  rw [show (fun r => ‖f r‖ ^ ((3 : ℕ) : ℝ)) =
    (fun r => ‖f r‖ * (‖f r‖ * ‖f r‖)) from funext fun r => by
      rw [Real.rpow_natCast]
      ring]
  exact hp

/-- A smooth compact contribution and a bounded spatial remainder with
square-integrable ordered derivatives through order three can be added
to a given strong time derivative in the scalar realization. -/
theorem exists_scalar_multiplierVariation {f k : Function3} (b : ScalarCompletion 2)
    (hf : SpatialLpJets 2 3 f) (hTop : MemLp f ∞ volume)
    (hk : ContDiff ℝ ∞ k) (hK : HasCompactSupport k) :
    ∃ v : ScalarCompletion 2, ∀ r, scalarValue r v = scalarValue r b + f r + k r := by
  have hSum := hf.add (smoothCompact_spatialJets hk hK)
  obtain ⟨a, ha, _⟩ := exists_scalar_of_smooth (fun r => f r + k r) hSum.smooth
    ((spatialRemainder_memLp_six hf.value hTop).add (hk.continuous.memLp_of_hasCompactSupport hK))
    (fun l _ hl => hSum.mem l hl)
  have hv (r : Space3) : scalarValue r a = f r + k r := ha r
  refine ⟨b + a, fun r => ?_⟩
  rw [map_add, hv, add_assoc]

/-- Multiplication and contraction of the spatial terms of the geometric
lapse and shift preserve the same ordered jets on spatial Lebesgue measure. -/
theorem gaugeMultiplier_spatialRemainderJets {N m : Function3} {V Y : Axis → Function3}
    {B : Axis → Axis → Function3} {p : ℝ≥0∞} {s : ℕ}
    (hN : SpatialLpJets ∞ s N) (hm : SpatialLpJets ∞ s m)
    (hV : ∀ i, SpatialLpJets ∞ s (V i)) (hY : ∀ i, SpatialLpJets ∞ s (Y i))
    (hB : ∀ i j, SpatialLpJets ∞ s (B i j))
    (hNd : ∀ j, SpatialLpJets p s (partialD N j))
    (hmd : ∀ j, SpatialLpJets p s (partialD m j))
    (hVd : ∀ i j, SpatialLpJets p s (partialD (V i) j))
    (hYd : ∀ i j, SpatialLpJets p s (partialD (Y i) j)) :
    SpatialLpJets p s (fun r => -(∑ j, V j r * partialD m j r) +
      ∑ j, Y j r * partialD N j r) ∧
    ∀ i, SpatialLpJets p s (fun r => -(∑ j, V j r * partialD (Y i) j r) +
      (∑ j, Y j r * partialD (V i) j r) +
      ∑ j, B i j r * (m r * partialD N j r - N r * partialD m j r)) := by
  have hAdv {f : Function3} (hD : ∀ j, SpatialLpJets p s (partialD f j)) :
      SpatialLpJets p s (fun r => -(∑ j, V j r * partialD f j r)) := by
    simpa only [neg_one_mul] using
      (SpatialLpJets.sum _ fun j _ => (hV j).mulLeft (hD j)).scale (-1)
  refine ⟨(hAdv hmd).add (SpatialLpJets.sum _ fun j _ => (hY j).mulLeft (hNd j)), fun i => ?_⟩
  exact ((hAdv (hYd i)).add (SpatialLpJets.sum _ fun j _ => (hY j).mulLeft (hVd i j))).add
    (SpatialLpJets.sum _ fun j _ => (hB i j).mulLeft ((hm.mulLeft (hNd j)).sub (hN.mulLeft (hmd j))))

end QG.Scalar.Fields
