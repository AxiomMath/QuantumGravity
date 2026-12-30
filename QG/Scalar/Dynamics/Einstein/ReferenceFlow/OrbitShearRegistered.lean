import QG.Scalar.Geometry.Flow.AmplitudeEvolution
import QG.Scalar.Geometry.Flow.EinsteinTransport
import QG.Scalar.Integration.Experiments.RegisteredSlab
import QG.Scalar.Dynamics.Einstein.Transport.OrbitExactProbe

/-! Smooth flow and annular tangents on a signed interval extending a
small registered observation. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- The registered size and horizon leave a strict common time margin for
the exact flow and its annular variations. -/
theorem orbit_shear_registered (c : Constants) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ τ > (0 : ℝ),
      ∀ {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon),
        cap ≤ δ → horizon ≤ τ → ∀ {u : Amp} {T : ℝ},
        AmpCore c u → 0 < xNorm 6 u → xNorm 6 u ≤ D.e.small →
        0 < T → T * xNorm 6 u ≤ 2 * D.e.time →
        let F := solveEinsteinFlow c
        let y := F.flow u
        ∃ R > T, solves F.radius F.gradient.grad u y R ∧
          (∀ s, |s| ≤ T → AmpCore c (y s) ∧ xNorm 6 (y s) < ε) ∧
          ∀ g, Annular g →
            let v := F.tangent u (toEnergy c g)
            F.gradient.Tangent y v R ∧ v 0 =ᵐ[volume] toEnergy c g ∧
              ∀ s, |s| ≤ T → AmpCore c (v s) := by
  let F := solveEinsteinFlow c
  have hGrowth : 0 < F.growth := zero_lt_one.trans_le (F.bound_ge_one.trans F.sizes.2.2.1)
  have hTime : 0 < F.time := F.sizes.2.1
  refine ⟨ε / 2 / F.growth, div_pos (half_pos hε) hGrowth, F.time / 4,
    div_pos hTime (by norm_num), ?_⟩
  intro r₀ cap horizon D hcap hhorizon u T hu huPos huSize _ hWait
  let a := xNorm 6 u
  let R := F.time / a
  have hClock : D.e.time ≤ F.time / 4 := D.time_le.trans hhorizon
  have hWait' : T * a < F.time := by
    change T * a ≤ 2 * D.e.time at hWait
    linarith only [hWait, hClock, hTime]
  have hR : T < R := (lt_div_iff₀ huPos).mpr hWait'
  have ha : a ∈ Ioc (0 : ℝ) D.e.small := ⟨huPos, huSize⟩
  obtain ⟨_, _, hIntervals⟩ := D.pilot.intervals
  have hInterval := hIntervals ha hu.1 le_rfl
  have haF : a ∈ Ioc (0 : ℝ) F.size := ⟨huPos, huSize.trans D.pilot.size⟩
  have hOrder := (F.solved u hu.1 a le_rfl (F.public_size haF)).2
  have hLong : R ≤ 4 * F.time / a :=
    div_le_div_of_nonneg_right (by linarith only [hTime]) huPos.le
  have hPrice : F.growth * a < ε := by
    have haCap : a ≤ ε / 2 / F.growth := huSize.trans (D.size_le.trans hcap)
    have hs := mul_le_mul_of_nonneg_left haCap hGrowth.le
    rw [mul_comm F.growth (ε / 2 / F.growth), div_mul_cancel₀ _ hGrowth.ne'] at hs
    exact hs.trans_lt (half_lt_self hε)
  have hAmplitude := (F.amplitude_continuousOn hInterval.solved hu.2).1
  refine ⟨R, hR, hInterval.solved, ?_, ?_⟩
  · intro s hs
    have hsR : |s| ≤ R := hs.trans hR.le
    exact ⟨⟨(hInterval.solved.2 s (abs_le.mp hsR)).2.1, hAmplitude s hsR⟩,
      (hOrder s (hsR.trans hLong)).trans_lt hPrice⟩
  · intro g hg
    have hCore := orbit_annular_core c hg
    exact ⟨hInterval.equation _ hCore.1, hInterval.initial _ hCore.1,
      fun s hs => ((hInterval.physical hCore).1 s (hs.trans hR.le)).1⟩

end QG.Scalar.Dynamics.Einstein
