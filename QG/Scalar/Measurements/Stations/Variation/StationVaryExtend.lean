import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Scalar.Measurements.Stations.Variation.StationVaryDense
import QG.Scalar.Measurements.Stations.Variation.StationVaryLimit

/-! Extension of derivative estimates from the smooth core to the first amplitude graph. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Boson
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (AmpCore boundedReal_limit)
open QG.Scalar.Geometry.DifferenceProof (mapSub mapValid)

set_option autoImplicit false

theorem stationVary_extend (c : Constants) {b R : ℝ} (hb : 0 ≤ b) (hR : 0 ≤ R)
    {V : Set ℝ} (hV : IsOpen V) (U : ℝ → Amp → Amp) (hU : ∀ s, BoundedReal (U s))
    (hd : ∀ v, Geometry.AmpCore c v →
      Amplitude (weightedAmp (toAmp c v) (fun p => 1+b*‖p‖)) →
      ∀ s ∈ V, ∃ w : RealFrameAmbient,
        HasDerivAt (fun t => ampLp (U t (toAmp c v))) w s ∧
        ‖w‖ ≤ R * normAmp (weightedAmp (toAmp c v) (fun p => 1+b*‖p‖))) :
    ∀ a, Amplitude a → Amplitude (weightedAmp a (fun p => 1+b*‖p‖)) →
      ∀ s ∈ V, ∃ w : RealFrameAmbient,
        HasDerivAt (fun t => ampLp (U t a)) w s ∧
        ‖w‖ ≤ R * normAmp (weightedAmp a (fun p => 1+b*‖p‖)) := by
  intro a ha hWeight
  obtain ⟨v, hv, hw, haLimit, hwLimit⟩ := stationVary_dense c hb ha hWeight
  let weight (p : Space3) := 1 + b * ‖p‖
  let aSeq (n : ℕ) := toAmp c (v n)
  let wSeq (n : ℕ) := weightedAmp (aSeq n) weight
  let F (n : ℕ) (s : ℝ) := ampLp (U s (aSeq n))
  have hValid (n : ℕ) : Amplitude (aSeq n) := (hv n).2
  have hLimit (s : ℝ) (_ : s ∈ V) :
      Tendsto (fun n => F n s) atTop (𝓝 (ampLp (U s a))) := by
    have hInput : L2Limit atTop aSeq a :=
      ⟨ha, .of_forall hValid, (ampLp_tendsto hValid ha).mp haLimit⟩
    have hImage := boundedReal_limit (hU s) hInput
    exact (ampLp_tendsto (fun n => mapValid (hU s) (hValid n)) hImage.1).mpr hImage.2.2
  have hDeriv (n : ℕ) (s : ℝ) (hs : s ∈ V) :
      HasDerivAt (F n) (deriv (F n) s) s ∧ ‖deriv (F n) s‖ ≤ R * ‖ampLp (wSeq n)‖ := by
    obtain ⟨w, hD, hB⟩ := hd (v n) (hv n) (hw n) s hs
    change HasDerivAt (F n) w s at hD
    rw [hD.deriv, ampLp_norm (hw n)]
    exact ⟨hD, hB⟩
  have weightedSub (f g : Amp) (q : Space3 → ℝ) :
      weightedAmp (f - g) q = weightedAmp f q - weightedAmp g q := by
    funext p
    exact smul_sub _ _ _
  have hDiff (m n : ℕ) (s : ℝ) (hs : s ∈ V) :
      ‖deriv (F m) s - deriv (F n) s‖ ≤ R * ‖ampLp (wSeq m) - ampLp (wSeq n)‖ := by
    have hASub : toAmp c (v m - v n) = aSeq m - aSeq n := weightedSub _ _ _
    have hWSub : weightedAmp (toAmp c (v m - v n)) weight = wSeq m - wSeq n :=
      hASub ▸ weightedSub (aSeq m) (aSeq n) weight
    have hCore : AmpCore c (v m - v n) := by
      refine ⟨fun j => ?_, ?_⟩
      · change Amplitude (weightedAmp (v m - v n) (fun p => ScalarModel.bracket p ^ j))
        rw [weightedSub]
        exact amplitude_sub ((hv m).1 j) ((hv n).1 j)
      · rw [hASub]
        exact amplitude_sub (hValid m) (hValid n)
    have hGraph : Amplitude (weightedAmp (toAmp c (v m - v n)) weight) := by
      rw [hWSub]
      exact amplitude_sub (hw m) (hw n)
    obtain ⟨w, hD, hB⟩ := hd (v m - v n) hCore hGraph s hs
    have hEq : (fun t => ampLp (U t (toAmp c (v m - v n)))) = fun t => F m t - F n t := by
      funext t
      have hm := mapValid (hU t) (hValid m)
      have hn := mapValid (hU t) (hValid n)
      rw [hASub]
      calc
        _ = ampLp (U t (aSeq m) - U t (aSeq n)) :=
          ampLp_congr (mapValid (hU t) (amplitude_sub (hValid m) (hValid n)))
            (amplitude_sub hm hn) (mapSub (hU t) (hValid m) (hValid n))
        _ = _ := ampLp_sub hm hn
    rw [hEq] at hD
    rw [((hDeriv m s hs).1.sub (hDeriv n s hs).1).unique hD,
      ← ampLp_sub (hw m) (hw n), ampLp_norm (amplitude_sub (hw m) (hw n))]
    change ‖w‖ ≤ R * normAmp (weightedAmp (toAmp c (v m - v n)) weight) at hB
    simpa only [hWSub] using hB
  have h := stationVary_limit hV F (fun n => deriv (F n)) (fun s => ampLp (U s a))
    (fun n => ampLp (wSeq n)) (ampLp (weightedAmp a weight)) hR hwLimit hLimit
    (fun n s hs => (hDeriv n s hs).1) (fun n s hs => (hDeriv n s hs).2) hDiff
  simpa only [ampLp_norm (show Amplitude (weightedAmp a weight) from hWeight)] using h

end QG.Scalar.Measurements.Stations
