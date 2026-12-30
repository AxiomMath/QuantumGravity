import QG.Canonical.Evolution
import QG.Scalar.Geometry.Flow.CommutatorBound
import QG.Scalar.Geometry.Dirichlet.FreeProjection
import QG.Scalar.Geometry.Dirichlet.PhaseGradient

/-! The evolution and physical phase gradient agree on their common ball. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Canonical Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false

private theorem newton_energy_match {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    {B : StationaryEnergy c} (G : PhaseGradient B) {y : Amp}
    (hy : inBall e.radius y) (hy' : inBall G.radius y) : e.E y = B.E y := by
  have hSmooth {z : Amp} (hz : inBall e.radius z) (hz' : inBall G.radius z)
      (hs : SmoothEnergy z) : e.E z = B.E z := by
    have hzB : inBall B.radius z := ⟨hz'.1, hz'.2.trans_le G.subset⟩
    have he := e.constrained z hz hs
    have hB := B.constrained z hzB hs
    have heSmall := e.stationaryBranch.chosen z hz hs
    have hBSmall := B.stationaryBranch.chosen z hzB hs
    have hLift : e.lift z = B.lift z := by
      rcases le_total e.stationaryBranch.auxRadius B.stationaryBranch.auxRadius with h | h
      · exact B.stationaryBranch.unique z hzB hs (e.lift z) he.1
          ⟨heSmall.1, heSmall.2.trans_le h⟩
      · exact (e.stationaryBranch.unique z hz hs (B.lift z) hB.1
          ⟨hBSmall.1, hBSmall.2.trans_le h⟩).symm
    exact he.2.2.1.trans ((congrArg (Energy.action c z 0) hLift).trans hB.2.2.1.symm)
  obtain ⟨F, hFAnalytic, hF⟩ := e.strongAnalytic.energy
  have hCut (n : ℕ) := cutoff_order_bound n hy.1
  have heCut (n : ℕ) : inBall e.radius (energyCutoff n y) :=
    ⟨(hCut n).1, (hCut n).2.trans_lt hy.2⟩
  have hGCut (n : ℕ) : inBall G.radius (energyCutoff n y) :=
    ⟨(hCut n).1, (hCut n).2.trans_lt hy'.2⟩
  let S := coordinates 2 '' {z : Amp | inBall e.radius z}
  let q (n : ℕ) := coordinates 2 (energyCutoff n y)
  have hq : Tendsto q atTop (𝓝 (coordinates 2 y)) := coordinates_cutoff_tendsto hy.1
  have hqWithin : Tendsto q atTop (𝓝[S] (coordinates 2 y)) :=
    tendsto_inf.mpr ⟨hq, tendsto_principal.mpr
      (Eventually.of_forall fun n => ⟨energyCutoff n y, heCut n, rfl⟩)⟩
  have hlimF := (hFAnalytic _ ⟨y, hy, rfl⟩).continuousWithinAt.tendsto.comp hqWithin
  have hlimB := (G.energy_analytic hy').continuousAt.tendsto.comp hq
  rw [← hF y hy]
  refine tendsto_nhds_unique hlimF (hlimB.congr fun n => ?_)
  change B.E (energyCutoff n y) = F (coordinates 2 (energyCutoff n y))
  rw [hF _ (heCut n), hSmooth (heCut n) (hGCut n) (energyCutoff_smooth hy.1 n)]

/-- The stationary branch fixes the energy on the common order-two ball,
so its physical gradient agrees with the evolution gradient almost everywhere. -/
theorem newton_gradient_match {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    {B : StationaryEnergy c} (G : PhaseGradient B) {y : Amp}
    (hy : inBall e.radius y) (hy' : inBall G.radius y) : e.grad y =ᵐ[volume] G.grad y := by
  have he := (e.analytic y hy).1
  have hg := G.grad_X y
  have heAmp := (amplitude_norm_of_X he).1
  have hgAmp := (amplitude_norm_of_X hg).1
  let v := e.grad y - G.grad y
  have hv : X 2 v := x_sub he hg
  have hvAmp := (amplitude_norm_of_X hv).1
  have hLocal : (fun t : ℝ => e.E (y + t • v)) =ᶠ[𝓝 0] (fun t : ℝ => B.E (y + t • v)) := by
    filter_upwards [energy_ray_ball hy hv, energy_ray_ball hy' hv] with t ht ht'
    exact newton_energy_match e G ht ht'
  have hSlope := ((e.slope y hy v hv).1.congr_of_eventuallyEq hLocal.symm).unique (G.slope hy' hv)
  have hPair : (pairAmp v v).re = 0 := by
    change (pairAmp (e.grad y - G.grad y) v).re = 0
    rw [pair_sub_left heAmp hgAmp hvAmp, Complex.sub_re]
    linarith only [hSlope]
  rw [pair_norm_sq hvAmp, ← Complex.ofReal_pow, Complex.ofReal_re] at hPair
  have hNorm : normAmp v = 0 := sq_eq_zero_iff.mp hPair
  rw [← ampLp_norm hvAmp, norm_eq_zero] at hNorm
  change ampLp (e.grad y - G.grad y) = 0 at hNorm
  rw [ampLp_sub heAmp hgAmp, sub_eq_zero] at hNorm
  exact (frameRep_ampLp heAmp).symm.trans (by rw [hNorm]; exact frameRep_ampLp hgAmp)

end QG.Scalar.Laboratory
