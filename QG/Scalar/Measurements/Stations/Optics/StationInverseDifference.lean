import QG.Scalar.Measurements.Stations.Variation.StationVaryDated
import QG.Scalar.Measurements.Stations.Pulses.StationPortNorm
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations QG.Canonical.StationFlags
open Set Metric

set_option autoImplicit false

open Filter MeasureTheory
open scoped Classical
open QG.Scalar.Geometry (boundedReal_congr)
open Geometry.DifferenceProof (mapRealSum mapValid normCongr)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Compare the two inverse returns of a fixed installed synthesis by
transporting the predicted inverse along the original prior interval. -/
theorem stationInverseDifference {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {b τ : ℝ} {χ : Test} {hχ : Completion χ} {p : Param}
    {S : History → Tangent} {Φ : Geometry.EinsteinFlow c}
    (hΦ : QG.Scalar.Integration.PilotBounds Φ e S) (hS : Canonical.Linearizes e S) (hτ : 0 < τ)
    (B : SeedBox e hχ b τ p)
    (hSize : ∀ θ ∈ closedBall p B.r, xNorm 6 (energyData c (B.z θ)) < stationVaryCap hΦ hS hτ) :
    ∃ K ≥ (1:ℝ), ∀ {C₀ : ℝ} {H : Harmonics} (V : ∀ θ ∈ closedBall p B.r,
      Canonical.Null.Inverse H (B.D θ) true C₀) (I : Band) (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    ∀ (β θ : P.box) (t : ℝ), t ∈ Icc 0 P.time →
    ∀ {ι : Type} [Fintype ι] (g : AxisIndex ι → Amp), (∀ j, Amplitude (g j)) →
    let f (u : P.box) (j : AxisIndex ι) := (S [(P.z u.val,t)]).inverse (g j)
    ∀ {R : ℝ}, 0 ≤ R →
    (∀ a : AxisIndex ι → ℝ,
      let z := (S [(P.z θ.val,t)]).inverse (∑ j, a j • g j)
      let y := weightedAmp z (fun p => 1+b*‖p‖)
      Amplitude y ∧ normAmp y ≤ R*Real.sqrt (∑ j, (a j)^2)) →
    stationSynthesisBound (f β - f θ) (K*R*‖θ.val-β.val‖) := by
  classical
  obtain ⟨D, hD, hVary⟩ := (stationVary_transport hΦ hS hτ).choose_spec.2 B hSize
  let K := max 1 (D*(τ/2))
  refine ⟨K, le_max_left _ _, ?_⟩
  intro C₀ H V I hI P β θ t ht ι _ g hg f R hR hGraph a
  let T (u : P.box) := S [(P.z u.val,t)]
  let q := ∑ j, a j • g j
  let z := (T θ).inverse q
  let y := weightedAmp z (fun p => 1+b*‖p‖)
  let Δ := ‖θ.val-β.val‖
  let Q := Real.sqrt (∑ j, (a j)^2)
  let U := stationVaryReturn S (P.z θ.val) (P.z β.val)
  have hq : Amplitude q := (stationAxis_sum g hg a).1
  have hz : Amplitude z := mapValid (T θ).continuous.2 hq
  have hy : Amplitude y ∧ normAmp y ≤ R*Q := hGraph a
  have hU (s : ℝ) : Amplitude (U s z) :=
    mapValid (stationVaryReturn.bounded S _ _ s) hz
  have hPath := hVary θ.val θ.property β.val β.property
  have hInitial : ampLp (U 0 z) = ampLp z :=
    ampLp_congr (hU 0) hz (hPath.1 z hz)
  have hVelocity (s : ℝ) (hs : s ∈ Icc 0 (τ/2)) :
      HasDerivAt (fun r => ampLp (U r z)) (deriv (fun r => ampLp (U r z)) s) s ∧
        ‖deriv (fun r => ampLp (U r z)) s‖ ≤ D*Δ*normAmp y := by
    obtain ⟨v, hv, hBound⟩ := hPath.2 z hz hy.1 s hs
    have hv' : HasDerivAt (fun r => ampLp (U r z)) v s := hv
    rw [hv'.deriv]
    exact ⟨hv', hBound⟩
  have hTime : t ∈ Icc 0 (τ/2) := ht
  have hRelative : normAmp (U t z-z) ≤ (D*(τ/2))*(normAmp y*Δ) := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs => (hVelocity s hs).1.hasDerivWithinAt)
      (fun s hs => (hVelocity s (Ico_subset_Icc_self hs)).2) t hTime
    rw [sub_zero, hInitial, ← ampLp_sub (hU t) hz, ampLp_norm (amplitude_sub (hU t) hz)] at h
    calc
      _ ≤ D*Δ*normAmp y*t := h
      _ ≤ D*Δ*normAmp y*(τ/2) := mul_le_mul_of_nonneg_left hTime.2
        (mul_nonneg (mul_nonneg hD.le (norm_nonneg _)) (Real.sqrt_nonneg _))
      _ = _ := by ring
  have hAt : U t z =ᵐ[volume] (T β).inverse q :=
    boundedReal_congr (T β).continuous.2 (mapValid (T θ).continuous.1 hz) hq
      ((T θ).onto q hq).1
  have hMap (u : P.box) : (T u).inverse q =ᵐ[volume] ∑ j, a j • f u j :=
    mapRealSum (T u).continuous.2 Finset.univ a (fun j _ => hg j)
  have hCompare : U t z-z =ᵐ[volume] ∑ j, a j • ((f β-f θ) j) := by
    simpa only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib] using
      (hAt.trans (hMap β)).sub (hMap θ)
  rw [← normCongr hCompare]
  calc
    _ ≤ (D*(τ/2))*(normAmp y*Δ) := hRelative
    _ ≤ (D*(τ/2))*((R*Q)*Δ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy.2 (norm_nonneg _))
        (mul_nonneg hD.le (by positivity))
    _ ≤ K*((R*Q)*Δ) := mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (mul_nonneg hR (Real.sqrt_nonneg _)) (norm_nonneg _))
    _ = _ := by dsimp only [Q, Δ]; ring

end QG.Scalar.Measurements.Stations
