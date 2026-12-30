import QG.Scalar.Dynamics.Einstein.Transport.OrbitFreeDirections
import QG.Scalar.Geometry.Flow.AmplitudeCore
import QG.Canonical.CarrierLabels

/-! Free tangent comparison on moving amplitudes of totally bounded range. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Geometry (AmpCore TangentBound tangentBound_comp tangentComp)
open QG.Scalar.Geometry.DifferenceProof (mapValid normCongr)
open private amplitude_dist tangent_direct_dist from QG.Scalar.Dynamics.Einstein.Rotations.RotationDirections
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

/-- A common tangent bound extends the fixed core comparison with free flight
to moving physical amplitudes with totally bounded range. -/
theorem orbit_direct_net {c : Constants} {K : ℝ} {R : ℕ → Tangent} {t : ℕ → ℝ}
    (hR : ∀ n, TangentBound K (R n))
    (hCore : ∀ v, AmpCore c v → Tendsto (fun n => normAmp
      ((R n).direct (toAmp c v) - freeFlight (t n) (toAmp c v))) atTop (𝓝 0))
    {a : ℕ → Amp} (ha : ∀ n, Amplitude (a n))
    (hNet : TotallyBounded (Set.range fun n => ampLp (a n))) :
    Tendsto (fun n => normAmp ((R n).direct (a n) - freeFlight (t n) (a n))) atTop (𝓝 0) := by
  let B (n : ℕ) := tangentComp (R n) (freeCutTangent (-(t n)))
  have hBound (n : ℕ) : TangentBound K (B n) := by
    simpa only [B, mul_one] using tangentBound_comp (hR n) (freeCutTangent_bound (-(t n)))
  have hError (n : ℕ) (u : Amp) : normAmp ((B n).direct u - u) =
      normAmp ((R n).direct u - freeFlight (t n) u) := by
    change normAmp (freeFlight (-(t n)) ((R n).direct u) - u) = _
    have hUndo : freeFlight (-(t n)) (freeFlight (t n) u) = u := by
      rw [← freeFlight_add_time, add_neg_cancel, freeFlight_zero]
    have hSub : freeFlight (-(t n)) ((R n).direct u - freeFlight (t n) u) =
        freeFlight (-(t n)) ((R n).direct u) - freeFlight (-(t n)) (freeFlight (t n) u) := by
      funext k i
      simp only [freeFlight, Pi.sub_apply, mul_sub]
    rw [hUndo] at hSub
    rw [← hSub, normAmp_flight]
  have hRotation : RotationLimit B := by
    refine ⟨⟨K, Eventually.of_forall hBound⟩, ?_⟩
    intro u hu
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := (ε / 2) / (K + 1)
    have hPos : 0 < K + 1 := by linarith only [(hR 0).1]
    obtain ⟨z, hz⟩ := label_dense c.quantum hu (div_pos (half_pos hε) hPos)
    let v := energyData c z
    have hv : AmpCore c v := ⟨QG.Canonical.CarrierLabels.smoothLabels c z, energy_toAmp c z⟩
    have hDist : dist (ampLp u) (ampLp (toAmp c v)) < δ := by
      rw [dist_comm, amplitude_dist hv.2 hu,
        normCongr ((energy_toAmp_ae c z).sub EventuallyEq.rfl)]
      exact hz
    have hWeighted : (K + 1) * dist (ampLp u) (ampLp (toAmp c v)) < ε / 2 := by
      calc
        _ < (K + 1) * δ := mul_lt_mul_of_pos_left hDist hPos
        _ = ε / 2 := by rw [mul_comm]; exact div_mul_cancel₀ _ hPos.ne'
    filter_upwards [(hCore v hv).eventually_lt_const (half_pos hε)] with n hNear
    have hLip := tangent_direct_dist (hBound n) hu hv.2
    have hTriangle := dist_triangle4_right (ampLp ((B n).direct u)) (ampLp u)
      (ampLp ((B n).direct (toAmp c v))) (ampLp (toAmp c v))
    have hCentre : normAmp ((B n).direct (toAmp c v) - toAmp c v) < ε / 2 :=
      (hError n (toAmp c v)).trans_lt hNear
    have hNonneg : 0 ≤ normAmp ((B n).direct u - u) := Real.sqrt_nonneg _
    rw [amplitude_dist (mapValid (B n).continuous.1 hv.2) hv.2] at hTriangle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hNonneg,
      ← amplitude_dist (mapValid (B n).continuous.1 hu) hu]
    linarith only [hTriangle, hLip, hCentre, hWeighted]
  exact (hRotation.moving ha hNet).congr (fun n => hError n (a n))

end QG.Scalar.Dynamics.Einstein
