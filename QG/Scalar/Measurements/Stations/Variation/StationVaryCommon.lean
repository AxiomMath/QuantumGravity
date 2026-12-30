import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Scalar.Geometry.Normalization.EpochProjection
import QG.Scalar.Measurements.Stations.Variation.StationVaryDates

/-! An amplitude bound at separate dates from derivative bounds on subsets. -/

noncomputable section

open Set QG.ScalarModel QG.Boson

namespace QG.Scalar.Measurements.Stations

open Geometry.DifferenceProof (amplitudeReal amplitudeSum mapRealSum mapValid)
open private ampLp_sum from QG.Scalar.Geometry.Normalization.EpochProjection

set_option autoImplicit false

theorem stationVary_common {ι : Type} [Fintype ι] (U : ℝ → Amp → Amp)
    (hU : ∀ s, BoundedReal (U s)) {R T : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T)
    (t : ι → ℝ) (ht : ∀ i, t i ∈ Icc 0 T)
    (f : ι → Amp) (hf : ∀ i, Amplitude (f i)) (z : ι → ℝ)
    (hb : ∀ S : Finset ι, ∀ s ∈ Icc 0 T, ∃ v : RealFrameAmbient,
      HasDerivAt (fun x => ampLp (U x (∑ i ∈ S, z i • f i))) v s ∧ ‖v‖ ≤ R) :
    normAmp ((∑ i, z i • U (t i) (f i)) - ∑ i, z i • U 0 (f i)) ≤ R*T := by
  classical
  let F (i : ι) (s : ℝ) := ampLp (z i • U s (f i))
  have hValid (i : ι) (s : ℝ) : Amplitude (z i • U s (f i)) :=
    amplitudeReal _ (mapValid (hU s) (hf i))
  have hSubset (S : Finset ι) :
      (fun x => ampLp (U x (∑ i ∈ S, z i • f i))) = fun x => ∑ i ∈ S, F i x := by
    funext x
    calc
      _ = ampLp (∑ i ∈ S, z i • U x (f i)) :=
        ampLp_congr (mapValid (hU x) (amplitudeSum S (fun i _ => amplitudeReal _ (hf i))))
          (amplitudeSum S (fun i _ => hValid i x)) (mapRealSum (hU x) S z (fun i _ => hf i))
      _ = _ := ampLp_sum S _ (fun i => hValid i x)
  have hDeriv (i : ι) (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt (F i) (deriv (F i) s) s := by
    obtain ⟨v, hv, _⟩ := hb {i} s hs
    rw [hSubset {i}] at hv
    simp only [Finset.sum_singleton] at hv
    rw [hv.deriv]
    exact hv
  have hBound (S : Finset ι) (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖∑ i ∈ S, deriv (F i) s‖ ≤ R := by
    obtain ⟨v, hv, hvBound⟩ := hb S s hs
    rw [hSubset S] at hv
    have hSum : HasDerivAt (fun x => ∑ i ∈ S, F i x) (∑ i ∈ S, deriv (F i) s) s :=
      HasDerivAt.fun_sum (fun i _ => hDeriv i s hs)
    rwa [hSum.unique hv]
  have hDates := stationVary_dates hR hT t ht F (fun i => deriv (F i)) hDeriv hBound
  have hLeft := amplitudeSum Finset.univ (fun i _ => hValid i (t i))
  have hRight := amplitudeSum Finset.univ (fun i _ => hValid i 0)
  rw [← ampLp_norm (amplitude_sub hLeft hRight), ampLp_sub hLeft hRight,
    ampLp_sum _ _ (fun i => hValid i (t i)), ampLp_sum _ _ (fun i => hValid i 0)]
  simpa only [Finset.sum_sub_distrib, F] using hDates

end QG.Scalar.Measurements.Stations
