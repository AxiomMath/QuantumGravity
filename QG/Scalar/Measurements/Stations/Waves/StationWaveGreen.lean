import QG.Scalar.Measurements.Stations.Waves.StationWavePaths
import QG.Scalar.Measurements.Stations.Waves.StationWaveLast
import QG.Scalar.Measurements.Stations.Waves.StationWaveSwitchPair
import QG.Scalar.Measurements.Stations.Waves.StationWaveWronskian

/-! The Green identity for the switched radial source and a locally matching probe. -/

open Filter MeasureTheory Set QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Pairing the switched source with a probe that agrees on the physical
cone gives the characteristic Wronskian on the support of the source trace. -/
theorem StationWavePaths.green {a l b t r : ℝ} (ha : a < l) (hr : 0 ≤ r)
    (ht : Icc a l ⊆ Ioo t (b-r)) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ Ioo a l) (hOne : (∫ s in a..l, g s) = 1)
    {u v : ℝ × ℝ → ℝ} {m : ModeIndex} {Y Z : ℝ × ℝ → ℝ}
    {d e : ℕ} {f k : ℕ → ℝ → ℝ} {U : ℕ → ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hY : StationWavePaths b t r d u v m Y f U) (hf : tsupport (f 0) ⊆ Ioo 0 r)
    (hZ : StationWaveField b t e (stationWavePotential id u v m) Z k)
    {P V : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hP : ContinuousOn P (Icc a l)) (hV : ContinuousOn V (Icc a l))
    (hd : ∀ s ∈ Icc a l, HasDerivAt P (V s) s)
    (hRep : ∀ s ∈ tsupport g, ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → s+x < b →
      P s x = Z (s,x) ∧ V s x = stationWaveTime Z 1 (s,x)) :
    (∫ s in a..l, ⟪P s, stationWaveSwitch g U s⟫_ℝ) =
      ∫ x in (0:ℝ)..r, f 0 x * deriv (k 0) x - deriv (f 0) x * k 0 x := by
  refine stationWaveSwitchPair ha hg hs hOne
    (fun j hj => (hY.continuous j (hj.trans (by omega))).mono ht) hP hV
    (fun s hsI => hY.derivative 0 (by omega) s (ht hsI)) hd ?_
  intro s hsG
  have hsStrip := ht (Ioo_subset_Icc_self (hs hsG))
  have hsCone : s ∈ Ioo t b := ⟨hsStrip.1, hsStrip.2.trans_le (sub_le_self b hr)⟩
  have hLast := (hY.field.last s hsCone).1
  have hCut (j : ℕ) (hj : j ≤ 1) :
      ⇑(U j s) =ᵐ[volume] fun x =>
        if 0 < x ∧ s+x < b then stationWaveTime Y j (s,x) else 0 :=
    (hY.representative j (hj.trans (by omega)) s hsStrip).trans (hLast j).symm
  let E (x : ℝ) := Z (s,x) * stationWaveTime Y 1 (s,x) -
    stationWaveTime Z 1 (s,x) * Y (s,x)
  have hPair : (fun x => ⟪P s x, U 1 s x⟫_ℝ - ⟪V s x, U 0 s x⟫_ℝ) =ᵐ[volume]
      (Ioo 0 (b-s)).indicator E := by
    filter_upwards [hCut 1 le_rfl, hCut 0 zero_le_one, hRep s hsG] with x h₁ h₀ hPV
    have hx : x ∈ Ioo 0 (b-s) ↔ 0 < x ∧ s+x < b := by
      rw [mem_Ioo, lt_sub_iff_add_lt, add_comm x s]
    by_cases h : x ∈ Ioo 0 (b-s)
    · obtain ⟨hx₀, hxb⟩ := hx.mp h
      obtain ⟨hPZ, hVZ⟩ := hPV hx₀ hxb
      simp only [h₁, h₀, hx₀, hxb, and_self, ite_true, hPZ, hVZ, indicator_of_mem h, E,
        Real.inner_apply, stationWaveTime, iteratedDeriv_zero]
    · have hnot := mt hx.mpr h
      simp only [h₁, h₀, hnot, ite_false, inner_zero_right, sub_self, indicator_of_notMem h]
  have hCutPair : ⟪P s, U 1 s⟫_ℝ - ⟪V s, U 0 s⟫_ℝ = ∫ x in (0:ℝ)..(b-s), E x := by
    rw [L2.inner_def, L2.inner_def,
      ← integral_sub (L2.integrable_inner (𝕜 := ℝ) (P s) (U 1 s))
        (L2.integrable_inner (𝕜 := ℝ) (V s) (U 0 s)),
      integral_congr_ae hPair, integral_indicator measurableSet_Ioo,
      intervalIntegral.integral_of_le (sub_nonneg.mpr hsCone.2.le), integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ x in (0:ℝ)..(b-s), E x := hCutPair
    _ = ∫ x in (0:ℝ)..(b-s), f 0 x * deriv (k 0) x - deriv (f 0) x * k 0 x :=
      stationWaveWronskian (Ioo_subset_Ico_self hsCone) hY.field hZ
    _ = _ := by
      rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hsCone.2.le),
        intervalIntegral.integral_of_le hr]
      have hR : r ≤ b-s := by
        have h := hsStrip.2
        linarith
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
        (Ioc_subset_Ioc_right hR)
      intro x hx
      have hOff : x ∉ tsupport (f 0) := fun hm => hx.2 (Ioo_subset_Ioc_self (hf hm))
      rw [image_eq_zero_of_notMem_tsupport hOff, (HasDerivAt.of_notMem_tsupport hOff).deriv,
        zero_mul, zero_mul, sub_self]

end QG.Scalar.Measurements.Stations
