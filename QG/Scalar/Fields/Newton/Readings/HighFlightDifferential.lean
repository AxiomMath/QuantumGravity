import QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveFree
import QG.Scalar.Dynamics.Radiation.SoftModes.BroadTangentBound
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadCompactFlight
import QG.Scalar.Dynamics.Radiation.Counting.LargeBroadWaitTangent

/-! Conjugation of the physical differential by the exact free flight. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Radiation
open QG.Scalar.Geometry (amplitudePoint)
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private flight_pair from QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait
open private response_weight_flight from QG.Scalar.Dynamics.Einstein.Response.ResponseCurveFree
open private compactFlight_continuous from QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadCompactFlight
open private broadFlightMap_point broadFlightEquiv
  from QG.Scalar.Dynamics.Radiation.Counting.LargeBroadWaitTangent

set_option autoImplicit false

/-- Pull the direction at a freely flown input back by inverse flight. -/
def highFlightDirection (p : ℝ) (R : ValidAmp → Amp) (x : ValidAmp) : Amp :=
  freeFlight (-p) (R ⟨freeFlight p x.val, freeFlight_valid p x.property⟩)

private theorem high_flight_dist (t : ℝ) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    dist (ampLp (freeFlight t f)) (ampLp (freeFlight t g)) = dist (ampLp f) (ampLp g) := by
  change dist (amplitudePoint (freeFlight_valid t hf)) (amplitudePoint (freeFlight_valid t hg)) =
    dist (amplitudePoint hf) (amplitudePoint hg)
  rw [← broadFlightMap_point t hf, ← broadFlightMap_point t hg]
  exact (broadFlightEquiv t).dist_map (amplitudePoint hf) (amplitudePoint hg)

private theorem high_flight_curve {I : Set ℝ} {p : ℝ → ℝ} {f : ℝ → Amp}
    (hp : ContinuousOn p I) (hv : ∀ s ∈ I, Amplitude (f s))
    (hf : ContinuousOn (fun s => ampLp (f s)) I) :
    ContinuousOn (fun s => ampLp (freeFlight (p s) (f s))) I := by
  refine Metric.continuousOn_iff.mpr fun s hs ε hε => ?_
  obtain ⟨δ, hδ, hNear⟩ := Metric.continuousOn_iff.mp hf s hs (ε / 2) (half_pos hε)
  have hOrbit : ContinuousOn (fun t => ampLp (freeFlight (p t) (f s))) I :=
    (compactFlight_continuous (hv s hs)).comp_continuousOn hp
  obtain ⟨ρ, hρ, hTime⟩ := Metric.continuousOn_iff.mp hOrbit s hs (ε / 2) (half_pos hε)
  refine ⟨min δ ρ, lt_min hδ hρ, fun t ht hst => ?_⟩
  have hInput := hNear t ht (hst.trans_le (min_le_left _ _))
  have hDate := hTime t ht (hst.trans_le (min_le_right _ _))
  calc
    _ ≤ dist (ampLp (freeFlight (p t) (f t))) (ampLp (freeFlight (p t) (f s))) +
        dist (ampLp (freeFlight (p t) (f s))) (ampLp (freeFlight (p s) (f s))) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
      rw [high_flight_dist (p t) (hv t ht) (hv s hs)]
      exact add_lt_add hInput hDate
    _ = ε := add_halves ε

private theorem high_flight_pair (p : ℝ) (f g : Amp) :
    pairAmp f (freeFlight (-p) g) = pairAmp (freeFlight p f) g := by
  rw [← flight_pair p f (freeFlight (-p) g), ← freeFlight_add_time, neg_add_cancel,
    freeFlight_zero]

/-- Free conjugation preserves all the label continuities and the
symmetry of the imaginary pairing. -/
theorem high_flight_differential {I : Set ℝ} {p : ℝ → ℝ} {R : ℝ → ValidAmp → Amp}
    (hR : BroadDifferential I R) (hp : ContinuousOn p I) :
    BroadDifferential I (fun s => highFlightDirection (p s) (R s)) := by
  constructor
  · intro x hx
    let y (s : ℝ) : ValidAmp := ⟨freeFlight (p s) (x s).1, freeFlight_valid _ (x s).2⟩
    have hy : ContinuousOn (fun s => ampLp (y s).1) I :=
      high_flight_curve hp (fun s _ => (x s).2) hx
    have hCurve := hR.curve y hy
    refine ⟨fun s hs => freeFlight_valid _ (hCurve.valid s hs), ?_,
      high_flight_curve hp.neg hCurve.valid hCurve.continuous, ?_⟩
    · intro s hs m
      change Amplitude (weightAmp (labelWeight m) (freeFlight (-(p s)) (R s (y s))))
      rw [response_weight_flight]
      exact freeFlight_valid _ (hCurve.weighted s hs m)
    · intro m
      simpa only [highFlightDirection, y, response_weight_flight, Pi.neg_apply] using
        high_flight_curve hp.neg (fun s hs => hCurve.weighted s hs m) (hCurve.continuousWeighted m)
  · intro s hs x z
    let y (v : ValidAmp) : ValidAmp := ⟨freeFlight (p s) v.1, freeFlight_valid _ v.2⟩
    change (pairAmp z.1 (freeFlight (-(p s)) (R s (y x)))).im =
      (pairAmp x.1 (freeFlight (-(p s)) (R s (y z)))).im
    rw [high_flight_pair, high_flight_pair]
    exact hR.symmetry s hs (y x) (y z)

/-- The radial and weighted tangent bounds keep their original constant. -/
theorem high_flight_bound (p : ℝ) {R : ValidAmp → Amp} {M : ℝ}
    (hR : BroadTangentBound R M) : BroadTangentBound (highFlightDirection p R) M := by
  let y (x : ValidAmp) : ValidAmp := ⟨freeFlight p x.1, freeFlight_valid p x.2⟩
  refine ⟨fun x => freeFlight_valid (-p) (hR.valid (y x)), ?_, ?_⟩
  · intro x
    have hRadial := hR.radial (y x)
    change |(pairAmp (freeFlight p x.1) (R (y x))).re| ≤ M * normAmp (freeFlight p x.1) ^ 2 at hRadial
    rw [normAmp_flight] at hRadial
    change |(pairAmp x.1 (freeFlight (-p) (R (y x)))).re| ≤ M * normAmp x.1 ^ 2
    rwa [high_flight_pair]
  · intro x hx
    have hy : Amplitude (weightAmp (labelWeight 2) (y x).1) := by
      change Amplitude (weightAmp (labelWeight 2) (freeFlight p x.1))
      rw [response_weight_flight]
      exact freeFlight_valid p hx
    simpa only [highFlightDirection, y, response_weight_flight, normAmp_flight] using hR.smooth (y x) hy

end QG.Scalar.Fields
