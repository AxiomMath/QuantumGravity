import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingModePair
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingOddHessian
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingOddSum
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingWeakOdd
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthSpace
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalMapMode

/-! Rotationally covariant maps preserve the weak radial constraint on odd modes. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Barriers QG.Scalar.Laboratory Filter MeasureTheory
open Geometry.DifferenceProof (amplitudeSum mapRealSum mapValid mapZero)
open scoped Classical InnerProductSpace SchwartzMap Topology

set_option autoImplicit false

open private radialTest_inner radialTest_memLp from
  QG.Scalar.Measurements.Survey.Grazing.PilotGrazingWeakOdd

private theorem rotation_ampLp_sum (s : Finset ModeIndex) {u : ModeIndex → Amp}
    (hu : ∀ j, Amplitude (u j)) :
    ampLp (∑ j ∈ s, u j) = ∑ j ∈ s, ampLp (u j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      ampLp_add (hu j) (amplitudeSum s (fun i _ => hu i)), ih]

private theorem rotation_odd_pair {T : Amp → Amp} (hT : StationRotationMap T)
    (j : ModeIndex) (hj : j.type = .odd) {v : ℝ → ℂ} (hv : MemLp v 2 volume)
    (φ : 𝓢(Space3, ℂ)) :
    pairAmp (T (BH.mode modes j v)) (pilotGrazingRadialTest φ) = 0 := by
  obtain ⟨w, hw⟩ := stationSpherical_map_mode hT.1 hT.2 j hj hv
  apply pilotGrazingFiberPair_zero j w (mapValid hT.1 (aperture_mode_valid modes j hv))
    hw (radialTest_memLp φ)
  intro r hr
  have hs : j.type ≠ .scalar := by simp [hj]
  simpa only [Fintype.sum_sum_type, Fintype.sum_prod_type, BH.angularFiber, ite_eq_right hs,
    pilotGrazingRadialTest, Sum.elim_inl, Sum.elim_inr, Complex.ofReal_zero, zero_mul,
    Finset.sum_const_zero, add_zero] using pilotGrazingOddHessian j hj φ hr

theorem StationRotationMap.grazingWeakOdd {T : Amp → Amp} (hT : StationRotationMap T)
    {f : Amp} (hf : Amplitude f)
    (h : ∀ j : ModeIndex, j.type ≠ .odd → ∀ v : ℝ → ℂ, MemLp v 2 volume →
      pairAmp (BH.mode modes j v) f = 0) : PilotGrazingWeakOdd (T f) := by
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
  have hTu (j : ModeIndex) : Amplitude (T (u j)) := mapValid hT.1 (hu j)
  have hMapLp := (ampLp_tendsto hMap hMapLim.1).mpr hMapLim.2.2
  intro φ
  obtain ⟨g, _, hPair⟩ := radialTest_inner φ
  have hTerm (j : ModeIndex) : ⟪ampLp (T (u j)), g⟫_ℂ = 0 := by
    rw [← hPair _ (hTu j)]
    by_cases hj : j.type = .odd
    · exact rotation_odd_pair hT j hj (hv j) φ
    · have hU : u j = 0 := by funext k d; simp [u, hZero j hj, BH.mode]
      rw [hU, realFrame_pair_congr (mapZero hT.1) EventuallyEq.rfl]
      simp [pairAmp]
  have hFin (s : Finset ModeIndex) : ⟪ampLp (T (F s)), g⟫_ℂ = 0 := by
    have hAe : T (F s) =ᵐ[volume] ∑ j ∈ s, T (u j) := by
      simpa only [F, one_smul] using mapRealSum hT.1 s (fun _ => (1 : ℝ))
        (u := u) (fun j _ => hu j)
    rw [ampLp_congr (hMap s) (amplitudeSum s (fun j _ => hTu j)) hAe,
      rotation_ampLp_sum s hTu, sum_inner]
    simp only [hTerm, Finset.sum_const_zero]
  rw [hPair _ hMapLim.1]
  exact tendsto_nhds_unique (hMapLp.inner (𝕜 := ℂ) (tendsto_const_nhds (x := g)))
    (tendsto_const_nhds.congr (fun s => (hFin s).symm))

end QG.Scalar.Measurements.Stations
