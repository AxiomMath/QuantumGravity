import QG.Scalar.Measurements.Stations.Ward.StationWardRiesz
import QG.Scalar.Fields.Reconstruction.ReconstructRank
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
import QG.Boson.AmpSpace
import QG.Scalar.Geometry.Flow.ScaleLimit

/-! Representation and continuity of finite-order annular readings. -/

open Filter QG.ScalarModel QG.Boson
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry.Dirichlet (xWeight_sub)
open private xWeight_unweight from QG.Scalar.Geometry.Flow.ScaleLimit
open private annular_xWeight annular_weight_away bracket_pos bracket_contDiff
  from QG.Scalar.Fields.Reconstruction.ReconstructRank

set_option autoImplicit false

/-- A reading bounded by the order-`j` norm is represented on the
weighted amplitude by the physical imaginary pairing. -/
theorem stationWardDistribution {L : Amp → ℝ}
    (lin : ∀ f, Annular f → ∀ g, Annular g → ∀ t : ℝ,
      L (f + t • g) = L f + t * L g)
    {j : ℕ} {K : ℝ} (hK : 0 ≤ K) (bound : ∀ f, Annular f → |L f| ≤ K * xNorm j f) :
    ∃ a, Amplitude a ∧ ∀ f, Annular f → L f = 2 * (pairAmp (xWeight j f) a).im := by
  let undo (f : Amp) := weightedAmp f (fun k => (bracket k ^ j)⁻¹)
  have hAnn {f : Amp} (hf : Annular f) : Annular (undo f) := by
    refine annular_weight_away hf (fun n _ _ => ?_)
    exact (((bracket_contDiff n).pow j).inv fun k => pow_ne_zero j (bracket_pos k).ne').contDiffAt
  have hLin (f : Amp) (hf : Annular f) (g : Amp) (hg : Annular g) (t : ℝ) :
      L (undo (f + t • g)) = L (undo f) + t * L (undo g) := by
    have hEq : undo (f + t • g) = undo f + t • undo g := by
      funext k
      simp only [undo, weightedAmp, Pi.add_apply, Pi.smul_apply, smul_add,
        smul_comm ((bracket k ^ j)⁻¹) t]
    rw [hEq]
    exact lin _ (hAnn hf) _ (hAnn hg) t
  have hCancel (f : Amp) : xWeight j (undo f) = f := xWeight_unweight j f
  have hBound (f : Amp) (hf : Annular f) : |L (undo f)| ≤ K * normAmp f := by
    simpa only [xNorm, hCancel] using bound _ (hAnn hf)
  obtain ⟨a, ha, hRead⟩ := stationWardRiesz (L := fun f => L (undo f)) hLin hK hBound
  refine ⟨a, ha, ?_⟩
  intro f hf
  have hRestore : undo (xWeight j f) = f := by
    funext k
    exact inv_smul_smul₀ (pow_ne_zero j (bracket_pos k).ne') (f k)
  have h := hRead (xWeight j f) (annular_xWeight hf j)
  rwa [hRestore] at h

/-- The weighted pairing is continuous under convergence in the
order-`j` amplitude norm. -/
theorem stationWardDistributionLimit {j : ℕ} {a : Amp} (ha : Amplitude a)
    {v : ℕ → Amp} (hv : ∀ n, X j (v n)) {f : Amp} (hf : X j f)
    (converge : Tendsto (fun n => xNorm j (v n - f)) atTop (𝓝 0)) :
    Tendsto (fun n => 2 * (pairAmp (xWeight j (v n)) a).im) atTop
      (𝓝 (2 * (pairAmp (xWeight j f) a).im)) := by
  have hLp : Tendsto (fun n => ampLp (xWeight j (v n))) atTop (𝓝 (ampLp (xWeight j f))) := by
    apply (ampLp_tendsto hv hf).2
    simpa only [xNorm, xWeight_sub] using converge
  have hPair := pair_tendsto hv (fun _ => ha) hf ha hLp tendsto_const_nhds
  exact (Complex.continuous_im.continuousAt.tendsto.comp hPair).const_mul 2

end QG.Scalar.Measurements.Stations
