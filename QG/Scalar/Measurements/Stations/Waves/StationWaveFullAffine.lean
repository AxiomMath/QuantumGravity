import QG.Scalar.Measurements.Stations.Waves.StationWaveAffine
import QG.Scalar.Measurements.Stations.Waves.StationWaveAdvancedFlux

/-! Transport of the Wronskian on the full characteristic side. -/

open Filter MeasureTheory Set QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open private wave_trace_deriv from QG.Scalar.Measurements.Stations.Waves.StationWaveAffine

set_option autoImplicit false

/-- The base Wronskian equals the Wronskian in a coordinate covering the
entire characteristic side of the cone. -/
theorem stationWaveFullAffine {X : ℝ → ℝ} {b t B : ℝ} (ht : t < b) (hB : 0 < B)
    (hX : StrictMonoOn X (Icc 0 B)) (hd : ∀ s ∈ Icc 0 B, DifferentiableAt ℝ X s)
    (h₀ : X 0 = 0) (h₁ : X B = b-t)
    {u v Y Z : ℝ × ℝ → ℝ} {m : ModeIndex} {f k : ℕ → ℝ → ℝ}
    (hY : StationWaveField b t 0 (stationWavePotential id u v m) Y f)
    (hZ : StationWaveField b t 0 (stationWavePotential id u v m) Z k)
    {F G : ℝ → ℝ}
    (hF : ∀ s ∈ Icc 0 B, f 0 (X s) = F s)
    (hG : ∀ s ∈ Icc 0 B, k 0 (X s) = G s) :
    stationWaveAdvancedForm t b Y Z =
      ∫ s in (0:ℝ)..B, F s * deriv G s - deriv F s * G s := by
  rw [stationWaveAdvancedForm, stationWaveWronskian ⟨le_rfl, ht⟩ hY hZ]
  let W (x : ℝ) := f 0 x * deriv (k 0) x - deriv (f 0) x * k 0 x
  change (∫ x in (0:ℝ)..(b-t), W x) = _
  have hC : ContinuousOn X (Icc 0 B) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hImage : X '' Ioo 0 B = Ioo 0 (b-t) := by
    simpa only [h₀, h₁] using hC.image_Ioo_of_strictMonoOn hB.le hX
  have hD (s : ℝ) (hs : s ∈ Ioo 0 B) :
      HasDerivWithinAt X (deriv X s) (Ioo 0 B) s :=
    (hd s (Ioo_subset_Icc_self hs)).hasDerivAt.hasDerivWithinAt
  rw [intervalIntegral.integral_of_le (sub_nonneg.mpr ht.le), integral_Ioc_eq_integral_Ioo,
    ← hImage, integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo hD
      (hX.monotoneOn.mono Ioo_subset_Icc_self) W,
    intervalIntegral.integral_of_le hB.le, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hs' := Ioo_subset_Icc_self hs
  have hxs : X s ∈ Ioo 0 (b-t) := hImage ▸ mem_image_of_mem X hs
  have hChain {q Q : ℝ → ℝ} (hq : DifferentiableAt ℝ q (X s))
      (hEq : ∀ z ∈ Icc 0 B, q (X z) = Q z) :
      deriv Q s = deriv q (X s) * deriv X s := by
    have he : Q =ᶠ[𝓝 s] q ∘ X := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with z hz
      exact (hEq z (Ioo_subset_Icc_self hz)).symm
    exact he.deriv_eq.trans (hq.hasDerivAt.comp s (hd s hs').hasDerivAt).deriv
  change deriv X s * W (X s) = F s * deriv G s - deriv F s * G s
  rw [hChain (wave_trace_deriv hY hxs) hF, hChain (wave_trace_deriv hZ hxs) hG,
    ← hF s hs', ← hG s hs']
  unfold W
  ring

end QG.Scalar.Measurements.Stations
