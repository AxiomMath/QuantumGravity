import QG.Scalar.Fields.Newton.Spin.NewtonScaleBall
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseDilation
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

/-! Passing stationary scaling from smooth cutoffs to the strong free phase. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Fields Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_norm_le_xNorm xNorm_le_coordinates)
open QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private weakHilbert weakNorm weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private def stationaryScaleRegion (c : Constants) (a s : ℝ) : Set ↥freeSpace :=
  {z | Real.sqrt (Fintype.card Component) * ‖z‖ < Real.sqrt (c.mass * a) / 4 ∧
    s * weakNorm z ^ 2 < 2 * (c.mass * a)}

private theorem stationaryScaleRegion_isOpen (c : Constants) (a s : ℝ) :
    IsOpen (stationaryScaleRegion c a s) :=
  (isOpen_lt (continuous_const.mul continuous_norm) continuous_const).inter
    (isOpen_lt (continuous_const.mul (weakHilbert.continuous.norm.pow 2)) continuous_const)

private theorem stationaryScaleRegion_amplitude {c : Constants} {a s : ℝ} {y : Amp} (hy : X 2 y)
    (h : trialStrongPoint hy ∈ stationaryScaleRegion c a s) :
    xNorm 2 y ≤ Real.sqrt (c.mass * a) / 4 ∧ s * normAmp y ^ 2 ≤ 2 * (c.mass * a) := by
  refine ⟨(xNorm_le_coordinates hy).trans h.1.le, ?_⟩
  rw [← weakNorm_physical hy]
  exact h.2.le

/-- The stationary scaling identity holds at every strong point with the strict
input and scaled free-energy bounds. Smooth Fourier cutoffs converge in the strong phase. -/
theorem newton_stationary_scale_strong {c : Constants} (E : StationaryEnergy c)
    {a s : ℝ} (ha : 0 < a) (hs : 1 ≤ s) (hr : 3 * Real.sqrt (c.mass * a) < E.radius)
    {x : ↥freeSpace}
    (hx : Real.sqrt (Fintype.card Component) * ‖x‖ < Real.sqrt (c.mass * a) / 4)
    (hu : s * weakNorm x ^ 2 < 2 * (c.mass * a)) :
    E.e (newtonPhaseDilation (zero_lt_one.trans_le hs) x : Phase) = s * E.e (x : Phase) := by
  let hs₀ : 0 < s := zero_lt_one.trans_le hs
  let D := newtonPhaseDilation hs₀
  have hxRegion : x ∈ stationaryScaleRegion c a s := ⟨hx, hu⟩
  obtain ⟨y, hy, hyx⟩ := freeSpace_realize x.property
  have hPoint : trialStrongPoint hy = x := Subtype.ext hyx
  have hyRegion : trialStrongPoint hy ∈ stationaryScaleRegion c a s := hPoint.symm ▸ hxRegion
  obtain ⟨hySmall, hyFree⟩ := stationaryScaleRegion_amplitude hy hyRegion
  have hxBall : (x : Phase) ∈ Metric.ball 0 E.radius := by
    rw [Metric.mem_ball, dist_zero_right, ← hyx]
    exact (coordinates_norm_le_xNorm hy).trans_lt
      (hySmall.trans_lt (by linarith only [hr, Real.sqrt_nonneg (c.mass * a)]))
  have hDxBall : (D x : Phase) ∈ Metric.ball 0 E.radius := by
    change (newtonPhaseDilation hs₀ x : Phase) ∈ Metric.ball 0 E.radius
    rw [← hPoint, newtonPhaseDilation_apply, Metric.mem_ball, dist_zero_right]
    exact (coordinates_norm_le_xNorm (dilatedEnergy_X_of_pos hs₀ hy).1).trans_lt
      ((newton_scale_ball ha hy hySmall hs hyFree s ⟨hs, le_rfl⟩).trans_lt hr)
  let z (n : ℕ) : ↥freeSpace := trialStrongPoint (energyCutoff_smooth hy n 2)
  have hz : Tendsto z atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => coordinates 2 (energyCutoff n y)) atTop (𝓝 (x : Phase))
    rw [← hyx]
    exact coordinates_cutoff_tendsto hy
  have hL : Tendsto (fun n => E.e (D (z n) : Phase)) atTop (𝓝 (E.e (D x : Phase))) :=
    (E.energy_analytic _ hDxBall).continuousAt.tendsto.comp
      ((continuous_subtype_val.tendsto (D x)).comp ((D.continuous.tendsto x).comp hz))
  have hR : Tendsto (fun n => E.e (z n : Phase)) atTop (𝓝 (E.e (x : Phase))) :=
    (E.energy_analytic _ hxBall).continuousAt.tendsto.comp ((continuous_subtype_val.tendsto x).comp hz)
  refine tendsto_nhds_unique_of_eventuallyEq hL (hR.const_mul s) ?_
  filter_upwards [hz.eventually ((stationaryScaleRegion_isOpen c a s).mem_nhds hxRegion)] with n hn
  obtain ⟨hnSmall, hnFree⟩ := stationaryScaleRegion_amplitude (energyCutoff_smooth hy n 2) hn
  change E.e (newtonPhaseDilation hs₀ (trialStrongPoint (energyCutoff_smooth hy n 2)) : Phase) =
    s * E.e (coordinates 2 (energyCutoff n y))
  rw [newtonPhaseDilation_apply]
  exact newton_stationary_scale_of_bounds E ha (energyCutoff_smooth hy n) hnSmall hs hnFree hr

end QG.Scalar.Laboratory
