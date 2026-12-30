import QG.Scalar.Measurements.Stations.Waves.StationWaveFinite
import QG.Scalar.Measurements.NullFaces.Flux.FaceWardDensity

/-! A single Dirichlet edge has half norm bounded by its radial derivative energy. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal Interval Topology

namespace QG.Scalar.Fields

open ScalarModel.Null QG.Scalar.Measurements.Stations
open private halfEnergyConstant_lt_top from QG.Scalar.Measurements.NullFaces.Flux.FaceWardDensity

set_option autoImplicit false

theorem flight_edge_half {B : ℝ} (hB : 0 < B) (m : ModeIndex)
    {f : ℝ → ℝ} (hf : StationWaveEdge B f) :
    halfNorm (stationWaveSingle m B f)^2 ≤
      (QG.Scalar.Laboratory.halfEnergyConstant B).toReal * ∫ s in (0:ℝ)..B, (deriv f s)^2 := by
  let g := (Ioo 0 B).indicator f
  have hMode : stationWaveSingle m B f m = g := by simp [stationWaveSingle, g]
  have hDom := hf.single hB m
  have hData := hDom.1.1 m
  have hAC := hDom.2.1 m
  rw [hMode] at hData hAC
  have hCont : ContinuousOn (deriv f) (Icc 0 B) := fun s hs =>
    ((hf.regular s hs).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hInt : IntegrableOn (fun s => (deriv f s)^2) (Ioo 0 B) :=
    (hCont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hDeriv (s : ℝ) (hs : s ∈ Ioo 0 B) : deriv g s = deriv f s := by
    have hLocal : g =ᶠ[𝓝 s] f :=
      (isOpen_Ioo.eventually_mem hs).mono fun t ht => indicator_of_mem ht f
    exact hLocal.deriv_eq
  have hEnergy : (∫⁻ s in Ioo (0:ℝ) B, ENNReal.ofReal ((deriv g s)^2)) =
      ENNReal.ofReal (∫ s in (0:ℝ)..B, (deriv f s)^2) := by
    rw [intervalIntegral.integral_of_le hB.le, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => sq_nonneg _)]
    exact lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
      congrArg (fun a : ℝ => ENNReal.ofReal (a^2)) (hDeriv s hs))
  have hRadial :=
    QG.Scalar.Laboratory.radialHalf_le_dirichlet hB hData.1 hAC hData.2 (hEnergy.trans_lt ENNReal.ofReal_lt_top)
  have hSingle :
      halfSq (stationWaveSingle m B f) = ENNReal.ofReal (1/(2*Real.pi)) *
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (((g p.1 - g p.2)/(p.1-p.2))^2) := by
    unfold halfSq
    congr 1
    rw [tsum_eq_single m]
    · rw [hMode]
    · intro j hj
      simp [stationWaveSingle, hj]
  have hBound : halfSq (stationWaveSingle m B f) ≤
      QG.Scalar.Laboratory.halfEnergyConstant B * ENNReal.ofReal (∫ s in (0:ℝ)..B, (deriv f s)^2) := by
    rw [hSingle, QG.Scalar.Laboratory.halfEnergyConstant, mul_assoc, ← hEnergy]
    exact mul_le_mul_of_nonneg_left hRadial bot_le
  have hIntegralNonneg : 0 ≤ ∫ s in (0:ℝ)..B, (deriv f s)^2 :=
    intervalIntegral.integral_nonneg hB.le fun _ _ => sq_nonneg _
  rw [halfNorm, Real.sq_sqrt ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono
    (ENNReal.mul_ne_top (halfEnergyConstant_lt_top B).ne ENNReal.ofReal_ne_top) hBound).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hIntegralNonneg])

end QG.Scalar.Fields
