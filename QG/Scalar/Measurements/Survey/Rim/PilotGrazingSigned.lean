import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFlightInsertions

/-! The signed flight graph bounds on a jet ball chosen before the tangent window. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set Filter QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory.PilotGrazingFlightInsertions
open scoped Classical Topology ContDiff

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2048

variable {c : Constants}

/-- Use the signed restart and weighted commutator estimates of
`energyFlight_bounds` with the jet radius fixed beforehand. -/
theorem pilotGrazingSigned (F : EinsteinFlow c) :
    ∃ r > (0:ℝ), ∀ {d A δ T J : ℝ}
      (_W : F.TangentWindow d A), δ ∈ Ioc 0 d → 0 < J → 4 * T < F.time / δ →
    ∃ A₁ ≥ 0, δ < r → ∀ {x : Amp} {S : Set ℝ},
      SmoothEnergy x → xNorm 6 x ≤ δ →
      (∀ q, |q| ≤ T → xNorm 6 (F.flow x q) ≤ δ) →
      (∀ s ∈ S, |s| + J ≤ T) →
      (∀ s ∈ S, ∀ t ∈ S, |t - s| < J) →
      ∀ s ∈ S, ∀ t ∈ S, ∀ a, SmoothEnergy a →
        SmoothEnergy (energyFlight F x s t a) ∧
        normAmp (energyFlight F x s t a) ≤ A * normAmp a ∧
        xNorm 1 (energyFlight F x s t a) ≤ A₁ * xNorm 1 a := by
  obtain ⟨r, hr, hrG, hUniform⟩ := F.gradient.jet_uniform
  obtain ⟨B, hB, hU⟩ := hUniform 3
  refine ⟨r, hr, ?_⟩
  intro d A δ T J W hδ hJ hT
  obtain ⟨C, hC, hComm⟩ := F.gradient.linearizedVelocityCommutator_bound 2 hδ.1.le hB.le
  refine ⟨EinsteinFlow.TangentWindow.weightedGrowth 1 A C J, ?_, ?_⟩
  · unfold EinsteinFlow.TangentWindow.weightedGrowth
    have := zero_le_one.trans W.bound
    positivity
  intro hδr x S hx hb hg hroom hdist s hs t ht a ha
  let H := W.interval hδ hx hb
  have hsT : |s| ≤ T := by linarith [hroom s hs]
  have htime : T < F.time / δ := by linarith [abs_nonneg s]
  have hJT : 4 * J < F.time / δ := by linarith [hroom s hs, abs_nonneg s]
  have hJtime : J < F.time / δ := by linarith
  have hS := W.at_date hδ hx hb hT hg hsT
  have hxs := (H.solved.2 s (abs_le.mp (hsT.trans htime.le))).2.1
  have hgs (q : ℝ) (hq : |q| ≤ J) : xNorm 6 (F.flow (F.flow x s) q) ≤ δ := by
    have hsq : |s + q| ≤ T := (abs_add_le s q).trans ((add_le_add le_rfl hq).trans (hroom s hs))
    have he := F.solves_autonomy H.solved hS.solved (hsT.trans htime.le) hS.solved.1.symm
      (hsq.trans htime.le) (hq.trans hJtime.le)
    rw [← xNorm_eq_of_ae 6 he]
    exact hg (s + q) hsq
  have hdt := (hdist s hs t ht).trans hJtime
  refine ⟨(hS.equation a ha _ hdt.le).1, hS.bound a ha _ hdt.le, ?_⟩
  apply W.weighted_bound_of_commutator hδ hxs (hg s hsT) hJT hgs hC _ ha _ (hdist s hs t ht)
  intro q hq u hu n hn word
  let y := F.flow (F.flow x s) q
  have hy := (hS.solved.2 q (abs_le.mp (hq.trans hJtime).le)).2.1
  have hy4 := (lower_X (by decide : 4 ≤ 6) (hy 6)).2.trans (hgs q hq.le)
  have hyR : inBall r y := ⟨hy 2, ((lower_X (by decide : 2 ≤ 4) (hy 4)).2.trans hy4).trans_lt hδr⟩
  exact hComm ⟨hyR.1, hyR.2.trans_le hrG⟩ hy hu hy4 (hU y hyR) (by omega) word

end QG.Scalar.Measurements.Stations
