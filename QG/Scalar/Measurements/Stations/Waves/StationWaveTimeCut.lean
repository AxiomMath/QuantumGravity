import QG.Scalar.Measurements.Stations.Waves.StationWaveConj

/-! Restriction of conjugate radial data to the physical interval. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

local notation "Radial" => Lp ℂ 2 (volume : Measure ℝ)

theorem stationWaveTimeCut (b : ℝ) :
    ∃ Z : Radial →L[ℝ] Radial, ‖Z‖ ≤ 1 ∧
      ∀ f : Radial, ⇑(Z f) =ᵐ[volume] (Ioc (0:ℝ) b).indicator (fun r => conj (f r)) := by
  let S := Ioc (0:ℝ) b
  have hS : MeasurableSet S := measurableSet_Ioc
  let cut (f : Radial) : Radial :=
    ((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator f)
  have hCut (f : Radial) : ⇑(cut f) =ᵐ[volume] S.indicator f :=
    ((Lp.memLp f).indicator hS.nullMeasurableSet).coeFn_toLp
  let L : Radial →ₗ[ℝ] Radial :=
    { toFun := cut
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hCut (f + g), hCut f, hCut g, Lp.coeFn_add f g,
          Lp.coeFn_add (cut f) (cut g)] with r hfg hf hg hSum hOut
        change cut (f + g) r = (cut f + cut g) r
        rw [hfg, hOut, Pi.add_apply, hf, hg]
        by_cases hr : r ∈ S
        · simpa only [indicator_of_mem hr, Pi.add_apply] using hSum
        · simp only [indicator_of_notMem hr, add_zero]
      map_smul' := by
        intro a f
        apply Lp.ext
        filter_upwards [hCut (a • f), hCut f, Lp.coeFn_smul a f,
          Lp.coeFn_smul a (cut f)] with r haf hf hSmul hOut
        change cut (a • f) r = (a • cut f) r
        rw [haf, hOut, Pi.smul_apply, hf]
        by_cases hr : r ∈ S
        · simpa only [indicator_of_mem hr, Pi.smul_apply] using hSmul
        · simp only [indicator_of_notMem hr, smul_zero] }
  have hBound (f : Radial) : ‖L f‖ ≤ 1 * ‖f‖ := by
    change ‖cut f‖ ≤ 1 * ‖f‖
    dsimp only [cut]
    rw [Lp.norm_toLp, Lp.norm_def, one_mul]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_indicator_le f hS.nullMeasurableSet)
  let Z := (L.mkContinuous 1 hBound).comp stationWaveConj.toContinuousLinearMap
  refine ⟨Z, ContinuousLinearMap.opNorm_le_bound Z zero_le_one ?_, ?_⟩
  · intro f
    change ‖L (stationWaveConj f)‖ ≤ 1 * ‖f‖
    simpa only [LinearIsometry.norm_map] using hBound (stationWaveConj f)
  · intro f
    change ⇑(cut (stationWaveConj f)) =ᵐ[volume] S.indicator (fun r => conj (f r))
    filter_upwards [hCut (stationWaveConj f), stationWaveConj_apply f] with r hr hConj
    rw [hr]
    by_cases hMem : r ∈ S
    · simpa only [indicator_of_mem hMem] using hConj
    · simp only [indicator_of_notMem hMem]

end QG.Scalar.Measurements.Stations
