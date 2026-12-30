import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeMultiplier
import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeScreenLimit
import QG.Scalar.Laboratory.Newton.Densities.NewtonWaveLimit

/-! The wave derivative of the lower-edge mass in physical L². -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Fields Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open Geometry.Dirichlet
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private edgeTaper_measurable edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private edge_parameters from QG.Scalar.Fields.Newton.Angular.NewtonEdgeLimit

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- For every physical pullback, convergence of the incident strong
phases suffices to remove the tapers from the wave gradient. -/
theorem newton_edge_wave_gradient (c : Constants) :
    ∃ r > (0 : ℝ), ∀ (F : Profiles) (a : ℝ) {q : ℝ} (hq : 1 ≤ q)
      (j : ℕ → ℕ) (hj : ∀ n, 3 ≤ j n) (A : ℕ → ℝ) (hA : ∀ n, 1 ≤ A n),
      Tendsto j atTop atTop → Tendsto A atTop atTop →
      ∀ {u : ℕ → ↥freeSpace} {x : ↥freeSpace}, ‖x‖ < r → Tendsto u atTop (𝓝 x) →
      let L n := newtonEdgeOperators c F (j n) (hj n) hq (A n) (zero_lt_one.trans_le (hA n))
      ∀ (P : ∀ n, TrialEinsteinCenterPullback (L n)),
      let d n b := trialEinsteinDensity c (j n ^ 4 - 2) (trialOrderedStageBeta a (j n))
        ((L n).localize b (u n))
      Tendsto (fun n => weakNorm ((P n).wavePullback (d n) (u n) -
        (strongFree x * trialEinsteinPhysicalRemainder c x) • x)) atTop (𝓝 0) := by
  obtain ⟨s,hs,density⟩ := newton_density_limit c
  obtain ⟨r,C,hr,_,price⟩ := newton_edge_multiplier c
  refine ⟨min s r,lt_min hs hr,?_⟩
  intro F a q hq j hj A hA hjt hAt u x hx hu L P d
  obtain ⟨⟨w,w₀,hw,hIso,hWave⟩,hLoc⟩ :=
    newton_edge_screen_limit c F hq j hj A hA hjt hAt hu
  obtain ⟨hN,hβ⟩ := edge_parameters a hjt
  have hd : ∀ᶠ n in atTop, trialEinsteinMultiplierBound (d n) (C * r ^ 5) := by
    filter_upwards [hu.norm.eventually_lt_const (lt_min_iff.mp hx).2,
      hβ.eventually_lt_const hr] with n hn hb
    exact price F _ (hj n) hq _ (zero_lt_one.trans_le (hA n)) (hA n) (j n ^ 4 - 2) (u n)
      (by unfold trialOrderedStageBeta; positivity) hb.le le_rfl hn.le
  refine newton_wave_limit (d := d) (C := C * r ^ 5) hu hw hIso
    (hd.mono fun _ h => h.1.continuous.aestronglyMeasurable)
    (hd.mono fun _ h => ae_of_all _ fun b => (h.2.2 b).1)
    (ae_of_all _ fun b => density _ _ _ (lt_min_iff.mp hx).1 (hLoc b) hN hβ) ?_
  filter_upwards [hd] with n hn
  have hθ := edgeTaper_measurable c F (j n) (q := q)
  have hθ₁ := fun k => trialThetaAtLowerEdge_range F (j n) q (omega c 1 k)
  have h := newton_wave_estimate (P n) hθ (taper_abs hθ₁)
    (edgeTaper_zero c F _ (hj n) hq) hn (u n)
  refine ⟨h.1.trans_eq (integral_congr_ae ?_),h.2.trans
    (congrArg ((2:ℝ) * ·) (integral_congr_ae ?_))⟩
  · filter_upwards [hWave n] with b hb
    exact congrArg (fun v => ‖v‖ ^ 2 * d n b ^ 2) hb.symm
  · filter_upwards [hWave n] with b hb
    exact congrArg (fun v => ‖v‖ ^ 2 * d n b) hb.symm

end QG.Scalar.Laboratory
