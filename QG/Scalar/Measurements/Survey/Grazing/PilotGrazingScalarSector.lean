import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingRotation

/-! The scalar coordinate of an odd amplitude vanishes after a rotationally covariant map. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Barriers Filter MeasureTheory
open Geometry.DifferenceProof (amplitudeSum mapRealSum mapValid mapZero)
open scoped Classical Topology

set_option autoImplicit false

open private rotation_ampLp_sum from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingRotation

/-- A bounded rotationally covariant map sends a purely odd amplitude to the tensor sector. -/
theorem StationRotationMap.grazingScalar {T : Amp → Amp} (hT : StationRotationMap T)
    {f : Amp} (hf : Amplitude f)
    (h : ∀ j : ModeIndex, j.type ≠ .odd → ∀ v : ℝ → ℂ, MemLp v 2 volume →
      pairAmp (BH.mode modes j v) f = 0) :
    ∀ᵐ k ∂volume, T f k sc = 0 := by
  obtain ⟨v, hv, hZero, hsum⟩ := pilotGrazingOddSum hf h
  let u (j : ModeIndex) := BH.mode modes j (v j)
  let F (s : Finset ModeIndex) := ∑ j ∈ s, u j
  have hu (j : ModeIndex) : Amplitude (u j) := aperture_mode_valid modes j (hv j)
  have hF (s : Finset ModeIndex) : Amplitude (F s) := amplitudeSum s (fun j _ => hu j)
  have hLim : L2Limit atTop F f := by
    refine ⟨hf, Eventually.of_forall hF, (ampLp_tendsto hF hf).mp ?_⟩
    simpa only [HasSum, SummationFilter.unconditional_filter, F, u,
      rotation_ampLp_sum _ hu] using hsum
  have hMapLim := Geometry.boundedReal_limit hT.1 hLim
  have hMap (s : Finset ModeIndex) : Amplitude (T (F s)) := mapValid hT.1 (hF s)
  have hMapLp := (ampLp_tendsto hMap hMapLim.1).mpr hMapLim.2.2
  have hTerm (j : ModeIndex) : ∀ᵐ k ∂volume, T (u j) k sc = 0 := by
    by_cases hj : j.type = .odd
    · obtain ⟨r, hr⟩ := stationSpherical_map_mode hT.1 hT.2 j hj (hv j)
      filter_upwards [hr] with k hk
      simpa [BH.angularFiber, hj, sc] using congrFun hk sc
    · have hU : u j = 0 := by funext k a; simp [u, hZero j hj, BH.mode]
      rw [hU]
      filter_upwards [mapZero hT.1] with k hk
      exact congrFun hk sc
  have hFin (s : Finset ModeIndex) : ∀ᵐ k ∂volume, T (F s) k sc = 0 := by
    have hAe : T (F s) =ᵐ[volume] ∑ j ∈ s, T (u j) := by
      simpa only [F, one_smul] using mapRealSum hT.1 s (fun _ => (1 : ℝ))
        (u := u) (fun j _ => hu j)
    have hEach : ∀ᵐ k ∂volume, ∀ j ∈ s, T (u j) k sc = 0 :=
      s.eventually_all.mpr (fun j _ => hTerm j)
    filter_upwards [hAe, hEach] with k hk hZeroEach
    rw [hk]
    simp only [Finset.sum_apply]
    exact Finset.sum_eq_zero hZeroEach
  let P : RealFrameAmbient →L[ℂ] Lp ℂ 2 (volume : Measure Space3) :=
    (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) sc).compLpL 2 volume
  have hRep {g : Amp} (hg : Amplitude g) :
      ∀ᵐ k ∂volume, P (ampLp g) k = g k sc := by
    filter_upwards [(PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) sc).coeFn_compLpL
      (ampLp g), frameRep_ampLp hg] with k hP hFrame
    exact hP.trans (congrFun hFrame sc)
  have hProj (s : Finset ModeIndex) : P (ampLp (T (F s))) = 0 := by
    apply Lp.ext
    filter_upwards [hRep (hMap s), hFin s, Lp.coeFn_zero ℂ 2 (volume : Measure Space3)]
      with k hEval hScalar hLp
    exact hEval.trans (hScalar.trans hLp.symm)
  have hLimit : P (ampLp (T f)) = 0 :=
    tendsto_nhds_unique (P.continuous.tendsto _ |>.comp hMapLp)
      (tendsto_const_nhds.congr fun s => (hProj s).symm)
  have hEval := hRep hMapLim.1
  rw [hLimit] at hEval
  filter_upwards [hEval, Lp.coeFn_zero ℂ 2 (volume : Measure Space3)] with k hk hz
  exact hk.symm.trans hz

end QG.Scalar.Measurements.Stations
