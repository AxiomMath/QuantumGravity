import QG.Scalar.Fields.Newton.Cubic.NewtonPositiveLoads
import QG.Scalar.Geometry.Flow.Composition
import QG.Scalar.Geometry.Flow.EinsteinFlow
import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckRays

/-! The compact nonzero zero-flux amplitude curve for each calibrated Newton trial. -/

noncomputable section

open Set

namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry (norm_eq_zero_ae xNorm_eq_of_ae xNorm_zero)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order ampLp_tendsto_of_coordinates
  solves_coordinates_hasDerivAt)

theorem trialPlanckCurve {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {p q f : Test} {E : TT} {z h : Label}
    (hz : Fields.NewtonTrial p q f E z h) {a δ T : ℝ}
    (hs : Geometry.ShortSignedEntrance e S (a • z) δ T)
    (hCal : calibrationData p q f E) (ha : 0 < a)
    (hchart : smallData x.Q.cutoff.chart.radius (a • z)) :
    let Q := e.flow (energyData c (a • z)) '' Icc (-T) T
    (∀ w ∈ Q, Amplitude w ∧ 0 < normAmp w) ∧
      IsCompact (Boson.ampLp '' Q) ∧ (∀ w ∈ Q, flux w = 0) := by
  let u := e.flow (energyData c (a • z))
  change (∀ w ∈ u '' Icc (-T) T, Amplitude w ∧ 0 < normAmp w) ∧
    IsCompact (ampLp '' (u '' Icc (-T) T)) ∧ (∀ w ∈ u '' Icc (-T) T, flux w = 0)
  have hTime {t : ℝ} (ht : t ∈ Icc (-T) T) : t ∈ Icc (-(e.time / δ)) (e.time / δ) :=
    abs_le.mp ((abs_le.mpr ht).trans hs.horizon.2.le)
  have hSmooth (t : ℝ) (ht : t ∈ Icc (-T) T) : SmoothEnergy (u t) :=
    (hs.solves.2 t (hTime ht)).2.1
  have hC : ContinuousOn (ampLp ∘ u) (Icc (-T) T) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    intro t
    have hc := (solves_coordinates_hasDerivAt hs.solves 0 t (hTime t.property)).continuousAt
    exact ampLp_tendsto_of_coordinates (hSmooth t t.property 0)
      (fun s : Icc (-T) T => hSmooth s s.property 0)
      (hc.tendsto.comp continuous_subtype_val.continuousAt.tendsto)
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have hAmp := (amplitude_norm_of_order (hSmooth t ht 0)).1
    refine ⟨hAmp, lt_of_le_of_ne (Real.sqrt_nonneg _) ?_⟩
    intro hZero
    have hNorm : xNorm 2 (u t) = 0 :=
      (xNorm_eq_of_ae 2 (norm_eq_zero_ae hAmp hZero.symm)).trans (xNorm_zero 2)
    have hEnergy : |e.E (u t)| ≤ 0 := by
      have hAnalytic := (e.analytic (u t) (hs.solves.2 t (hTime ht)).1).2.1
      rw [hNorm, mul_zero] at hAnalytic
      exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hAnalytic
    have hChartEnergy : x.Q.cutoff.chart.energy (a • z) = 0 :=
      ((hs.charges t (abs_le.mpr ht)).2.1).symm.trans
        (abs_eq_zero.mp (le_antisymm hEnergy (abs_nonneg _)))
    exact smul_ne_zero ha.ne' (hz.ne_zero hCal)
      ((x.Q.cutoff.chart.positive (a • z) hchart).2 hChartEnergy)
  · rw [image_image]
    exact isCompact_Icc.image_of_continuousOn hC
  · rintro _ ⟨t, ht, rfl⟩
    exact trialPlanckFlux_path hz hs t (abs_le.mpr ht)

end QG.Scalar.Scattering
