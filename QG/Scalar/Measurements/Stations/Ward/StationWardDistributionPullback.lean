import QG.Scalar.Measurements.Stations.Ward.StationWardDistribution
import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Scalar.Fields.Reconstruction.ReconstructRank
import QG.Boson.AmpSpace
import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit

/-! Transport a finite-order reading through the inverse of a physical screen. -/

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Fields (annular_approx_amp)
open QG.Scalar.Geometry (xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order xWeight_sub x_sub)
open QG.Scalar.Geometry.DifferenceProof (mapSub mapValid normCongr)
open private xWeight_unweight from QG.Scalar.Geometry.Flow.ScaleLimit
open private annular_xWeight annular_weight_away bracket_pos bracket_contDiff
  from QG.Scalar.Fields.Reconstruction.ReconstructRank

set_option autoImplicit false

/-- Weighted density and the symplectic law transfer the screened
pairing to the inverse image of the representative. -/
theorem stationWardDistributionPullback {T : Tangent} {j : ℕ}
    (direct : ∀ {f : Amp}, Annular f → X j (T.direct f))
    {D : ℝ} (hD : 0 ≤ D)
    (inverse : ∀ {f : Amp}, X j f → X j (T.inverse f) ∧ xNorm j (T.inverse f) ≤ D * xNorm j f)
    {a v : Amp} (ha : Amplitude a) (hv : Amplitude v)
    (pair : ∀ f : Amp, Annular f →
      2 * (pairAmp (xWeight j (T.inverse f)) a).im = 2 * (pairAmp f v).im) :
    ∀ f : Amp, Annular f →
      2 * (pairAmp (xWeight j f) a).im = 2 * (pairAmp f (T.inverse v)).im := by
  intro f hf
  let u := T.direct f
  have hu : X j u := direct hf
  have huAmp := (amplitude_norm_of_order hu).1
  let ε (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  choose w hw hNear using fun n => annular_approx_amp hu (ε := ε n) (by dsimp [ε]; positivity)
  let z (n : ℕ) := weightedAmp (w n) (fun k => (bracket k ^ j)⁻¹)
  have hz (n : ℕ) : Annular (z n) := by
    refine annular_weight_away (hw n) (fun m _ _ => ?_)
    exact (((bracket_contDiff m).pow j).inv fun k => pow_ne_zero j (bracket_pos k).ne').contDiffAt
  have hzWeight (n : ℕ) : xWeight j (z n) = w n := xWeight_unweight j (w n)
  have hzX (n : ℕ) : X j (z n) := (annular_xWeight (hz n) j).1
  have hSub (n : ℕ) : X j (z n - u) := x_sub (hzX n) hu
  have hCost (n : ℕ) : xNorm j (z n - u) ≤ ε n := by
    rw [xNorm, xWeight_sub, hzWeight, ← ampLp_norm (amplitude_sub (hw n).1 hu),
      ampLp_sub (hw n).1 hu, norm_sub_rev, ← ampLp_sub hu (hw n).1,
      ampLp_norm (amplitude_sub hu (hw n).1)]
    exact (hNear n).le
  have hInvConv : Tendsto (fun n => xNorm j (T.inverse (z n) - f)) atTop (𝓝 0) := by
    have hUpper : Tendsto (fun n => D * ε n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hε.const_mul D
    refine squeeze_zero (fun _ => xNorm_nonneg _ _) (fun n => ?_) hUpper
    have hEq : T.inverse (z n - u) =ᵐ[volume] T.inverse (z n) - f :=
      (mapSub T.continuous.2 (hz n).1 huAmp).trans
        (EventuallyEq.rfl.sub (T.onto f hf.1).2)
    have hWeightEq : xWeight j (T.inverse (z n - u)) =ᵐ[volume]
        xWeight j (T.inverse (z n) - f) :=
      hEq.mono fun k hk => congrArg (fun b => (bracket k ^ j) • b) hk
    rw [xNorm, ← normCongr hWeightEq]
    exact (inverse (hSub n)).2.trans (mul_le_mul_of_nonneg_left (hCost n) hD)
  have hLeft := stationWardDistributionLimit ha (fun n => (inverse (hzX n)).1)
    (annular_xWeight hf j).1 hInvConv
  have hLp : Tendsto (fun n => ampLp (z n)) atTop (𝓝 (ampLp u)) := by
    apply (ampLp_tendsto (fun n => (hz n).1) huAmp).2
    exact squeeze_zero (fun _ => Real.sqrt_nonneg _)
      (fun n => (amplitude_norm_of_order (hSub n)).2.trans (hCost n)) hε
  have hPair := pair_tendsto (fun n => (hz n).1) (fun _ => hv) huAmp hv hLp tendsto_const_nhds
  have hRight := (Complex.continuous_im.continuousAt.tendsto.comp hPair).const_mul (2 : ℝ)
  have hSymp : (pairAmp u v).im = (pairAmp f (T.inverse v)).im := by
    have h := T.symplectic f (T.inverse v) hf.1 (mapValid T.continuous.2 hv)
    rwa [realFrame_pair_congr EventuallyEq.rfl (T.onto v hv).1] at h
  have hEq := tendsto_nhds_unique (hLeft.congr fun n => pair (z n) (hz n)) hRight
  rwa [hSymp] at hEq

end QG.Scalar.Measurements.Stations
