import QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingRegistered
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedBranch
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimGeneralShell

/-! The analytic central value and the physical radial Green formula for the signed seed. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.Optical

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.FractionSymbol QG.Geometry
open Canonical.SmallBranch Canonical.BH.RegularFlow
open Dirichlet QG.Scalar.Laboratory.PilotGrazingNewtonMargin QG.Scalar.Laboratory.PilotGrazingAmbient
open private rimSignedSeedLabel from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private radialSquared from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAmbient
open private rimSeed_energy_scalar from QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedBranch

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096

private abbrev seedEnergy (c : Constants) (χ : Test) (p : Param) : Amp :=
  energyData c (rimSignedSeedLabel χ p)

private theorem seedEnergy_analytic (c : Constants) (χ : Test) (m : ℕ) :
    AnalyticAt ℝ (fun p : Param => coordinates m (seedEnergy c χ p)) 0 := by
  let z₀ := momentumPulse χ
  let z₁ := momentumPulse (radialSquared χ)
  let u₀ := energyData c z₀
  let u₁ := energyData c z₁
  have hu₀ := CarrierLabels.smoothLabels c z₀
  have hu₁ := CarrierLabels.smoothLabels c z₁
  have h : AnalyticAt ℝ (fun p : Param =>
      p.1 • coordinates m u₀ + (-p.2 * p.1) • coordinates m u₁) 0 :=
    (analyticAt_fst.smul analyticAt_const).add
      ((analyticAt_snd.neg.mul analyticAt_fst).smul analyticAt_const)
  apply h.congr (Eventually.of_forall fun p => ?_)
  have hp : seedEnergy c χ p = p.1 • u₀ + (-p.2 * p.1) • u₁ := by
    funext k
    simp only [seedEnergy, rimSignedSeedLabel, energyData, toEnergy, weightedAmp,
      amplitude_add_label, amplitude_smul_label, Pi.add_apply, Pi.smul_apply, smul_add,
      z₀, z₁, u₀, u₁]
    exact congrArg₂ (· + ·) (smul_comm _ _ _) (smul_comm _ _ _)
  rw [hp, coordinates_add (x_smul _ (hu₀ m)) (x_smul _ (hu₁ m)),
    coordinates_smul _ (hu₀ m), coordinates_smul _ (hu₁ m)]

private theorem seedEnergy_zero (c : Constants) (χ : Test) : seedEnergy c χ 0 = 0 := by
  simp [seedEnergy, rimSignedSeedLabel]

private theorem seedRoot_analytic {f : Param → ℝ} (hf : AnalyticAt ℝ f 0) (h₀ : 0 < f 0) :
    AnalyticAt ℝ (fun p => Real.sqrt (f p)) 0 := by
  have h : AnalyticAt ℝ (fun p => Real.exp (Real.log (f p) * (1 / 2 : ℝ))) 0 :=
    analyticAt_rexp.comp (((analyticAt_id.log h₀).comp hf).fun_mul analyticAt_const)
  refine h.congr ((hf.continuousAt.eventually (Ioi_mem_nhds h₀)).mono fun p hp => ?_)
  change Real.exp (Real.log (f p) * (1 / 2 : ℝ)) = Real.sqrt (f p)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp]

/-- The center is read directly from the analytic stationary graph in the signed seed plane.
On nearby nonnegative amplitudes the same lift supplies the physical shell equation. -/
theorem equatorPsi_seed {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} (hχ : Completion χ) (G : EinsteinFlow c) (hFlow : e.flow = G.flow)
    (hLift : e.lift = G.base.lift) :
    ∃ center : Param → ℝ, AnalyticAt ℝ center 0 ∧ center 0 = 1 ∧
    ∀ᶠ p in 𝓝 (0 : Param), 0 ≤ p.1 →
      ∃ u : ℝ → ℝ, Continuous u ∧ (∀ r, 0 < u r) ∧ u 0 = center p ∧
        (∀ r, seedIncoming_signedPsi e χ (p,0,r) = u |r|) ∧
        ∀ r ≥ 0, u r = 1 + ∫ s in Ioi (0 : ℝ), rimShellKernel r s *
          ((Real.pi * c.G * p.1 ^ 2) * radialSource χ p.2 s / u s ^ 7) := by
  let center (p : Param) := rimSeedConformalAt (G.base.lift (seedEnergy c χ p)) 0
  let ev := (scalarValue 0).comp (slot (false,none))
  let f (p : Param) := 1 + ev (G.base.w (coordinates 2 (seedEnergy c χ p)))
  have hcoord₀ : coordinates 2 (seedEnergy c χ 0) = 0 := by rw [seedEnergy_zero, coordinates_zero]
  have hGraph := G.base.graph_analytic 0 (Metric.mem_ball_self G.base.positive)
  have hf : AnalyticAt ℝ f 0 := analyticAt_const.add
    ((ev.analyticAt _).comp (hGraph.comp_of_eq (seedEnergy_analytic c χ 2) hcoord₀))
  have hf₀ : f 0 = 1 := by simp [f, hcoord₀, G.base.graph_zero]
  have hcenter (p : Param) : center p = Real.sqrt (Real.sqrt (f p)) := by
    simp only [center, rimSeedConformalAt, StationaryEnergy.lift, f, ev, zero_smul, radialPoint]
    rfl
  have hcenter₀ : center 0 = 1 := by simp [hcenter, hf₀]
  have hHalf₀ : 0 < Real.sqrt (f 0) := by rw [hf₀, Real.sqrt_one]; exact zero_lt_one
  have hPos₀ : 0 < f 0 := by rw [hf₀]; exact zero_lt_one
  refine ⟨center, (seedRoot_analytic (seedRoot_analytic hf hPos₀) hHalf₀).congr
    (Eventually.of_forall fun p => (hcenter p).symm), hcenter₀, ?_⟩
  have hNorm : ContinuousAt (fun p : Param =>
      Real.sqrt (Fintype.card Component) * ‖coordinates 6 (seedEnergy c χ p)‖) 0 :=
    continuousAt_const.mul (seedEnergy_analytic c χ 6).continuousAt.norm
  have hNorm₀ : Real.sqrt (Fintype.card Component) * ‖coordinates 6 (seedEnergy c χ 0)‖ < G.size := by
    simpa [seedEnergy_zero, coordinates_zero] using G.sizes.1
  filter_upwards [hNorm.eventually (Iio_mem_nhds hNorm₀)] with p hp hp₀
  let z := rimSignedSeedLabel χ p
  let y := seedEnergy c χ p
  have hy : SmoothEnergy y := CarrierLabels.smoothLabels c z
  have hySize : xNorm 6 y ≤ G.size := (xNorm_le_coordinates (hy 6)).trans hp.le
  have hδ : G.size ∈ Ioc (0 : ℝ) (2 * G.size) := ⟨G.sizes.1, by linarith [G.sizes.1]⟩
  have hSol := (G.solved y hy G.size hySize hδ).1
  have hTime : 0 ≤ 4 * G.time / G.size :=
    div_nonneg (mul_nonneg (by norm_num) G.sizes.2.1.le) G.sizes.1.le
  obtain ⟨hBall, hSmooth, _⟩ := hSol.2 0 ⟨by linarith, hTime⟩
  have hBase : inBall G.base.radius (G.flow y 0) :=
    ⟨hBall.1, hBall.2.trans_le (G.subset.trans G.gradient.subset)⟩
  have hyBase : inBall G.base.radius y := (RegularSlices.inBall_congr hSol.1).mp hBase
  have hInitial := G.base.liftDescends _ _ hBase hyBase hSmooth hy hSol.1
  let a := G.base.lift y
  let u := rimSeedConformalAt a
  let θ : Param := (Real.pi * c.G * p.1 ^ 2, p.2)
  have hθ : 0 ≤ θ.1 := mul_nonneg (mul_nonneg Real.pi_pos.le c.gravity.le) (sq_nonneg _)
  have hzEq : seedLabel c χ θ = z := by
    have hm : Real.pi * c.G ≠ 0 := mul_ne_zero Real.pi_ne_zero c.gravity.ne'
    have hAmp : Real.sqrt (θ.1 / (Real.pi * c.G)) = p.1 := by
      change Real.sqrt ((Real.pi * c.G * p.1 ^ 2) / (Real.pi * c.G)) = p.1
      rw [mul_comm (Real.pi * c.G), mul_div_cancel_right₀ _ hm, Real.sqrt_sq hp₀]
    simp only [seedLabel, hAmp, θ, z, rimSignedSeedLabel]
  have hz : Seed c χ θ z := hzEq ▸ seedLabel_spec c χ θ
  have hStat : Energy.Stationary c y 0 a := (G.base.constrained y hyBase hy).1
  obtain ⟨hRad, hNonneg, hMomentum, _⟩ :=
    rimSeed_stationary_radial G.base.stationaryBranch hχ hz hyBase hStat
  change ∀ s : Space3, a.1.1 s = u ‖s‖ ^ 4 - 1 at hRad
  change ∀ s : Space3, 0 ≤ u ‖s‖ at hNonneg
  have hScalar : ScalarOnly y := rimSeed_energy_scalar hz
  obtain ⟨_,hPositive,hSmoothRad,_⟩ := conformal_stationary_geometry hStat hScalar hRad hNonneg
  have hEven (r : ℝ) : u r = u |r| := by
    have hNorm : ‖radialPoint r‖ = |r| := by
      simp [radialPoint, norm_smul, Real.norm_eq_abs, axis]
    have hn : 0 ≤ u |r| := hNorm ▸ hNonneg (radialPoint r)
    have hpow : 1 + a.1.1 (radialPoint r) = u |r| ^ 4 := by
      rw [hRad, hNorm]
      ring
    change Real.sqrt (Real.sqrt (1 + a.1.1 (radialPoint r))) = u |r|
    rw [hpow, show ∀ v : ℝ, v ^ 4 = (v ^ 2) ^ 2 from fun v => by ring,
      Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq hn]
  have hU (r : ℝ) : u r = u ‖radialPoint r‖ := by
    rw [hEven r]
    congr 1
    simp [radialPoint, norm_smul, Real.norm_eq_abs, axis]
  have hPos (r : ℝ) : 0 < u r := by rw [hU r]; exact hPositive (radialPoint r)
  have hCont : Continuous u := by
    have h := (hSmoothRad 2).continuous.comp (continuous_id.smul continuous_const : Continuous radialPoint)
    exact h.congr fun r => (hU r).symm
  have hPhysical (r : ℝ) : seedIncoming_signedAux e χ (p,0,r) = a := by
    simp only [seedIncoming_signedAux, Canonical.segment, Canonical.restart, Canonical.follow,
      List.take_zero, List.foldl_nil, List.getElem?_cons_zero, Option.getD_some, zero_add, hFlow, hLift]
    exact hInitial
  have hShell := (rimStationary_seed_shells hχ hz hθ hStat hRad hNonneg hMomentum).2.2.2.2
  refine ⟨u,hCont,hPos,rfl,fun r => ?_,fun r hr => (hShell r hr).1⟩
  rw [seedIncoming_signedPsi, seedIncoming_signedConformal, hPhysical, ← hEven r]
  have hconf : 0 ≤ 1 + a.1.1 (radialPoint r) := by
    rw [hRad]
    linarith [pow_nonneg (hNonneg (radialPoint r)) 4]
  unfold u rimSeedConformalAt
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hconf]
  norm_num

end QG.Scalar.Geometry.Optical
