import QG.Scalar.Measurements.Stations.Waves.StationWaveConj
import QG.Scalar.Measurements.Stations.Waves.StationWaveAnnular
import QG.Scalar.Measurements.Stations.Waves.StationWaveMoments
import QG.Boson.RealFrame.Space

/-! Reflection of the time frequency preserves the annular synthesis cost. -/

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ComplexConjugate ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem StationWaveAnnular.conj {x : Lp ℂ 2 (volume : Measure ℝ)}
    (h : StationWaveAnnular x) : StationWaveAnnular (stationWaveConj x) := by
  obtain ⟨f, hfSmooth, hfCompact, hfAnnular, hf⟩ := h
  let fConj (r : ℝ) := conj (f r)
  have hSupport : Function.support fConj = Function.support f := by
    ext r
    simp [fConj, Function.mem_support]
  refine ⟨fConj, Complex.conjCLE.toContinuousLinearMap.contDiff.comp hfSmooth,
    hfCompact.mono hSupport.le, ?_, ?_⟩
  · simpa only [tsupport, hSupport] using hfAnnular
  · exact (stationWaveConj_apply x).trans (hf.mono fun r hr => congrArg conj hr)

theorem stationWardReflect {D : ℝ} (hD : 0 ≤ D) (w : ℤ → ℝ)
    (hw : ∀ k, w (-k) = w k)
    (U : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ) → RealFrameAmbient)
    (bound : ∀ (S : Finset (ModeIndex × ℤ))
      (x : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ)),
      (∀ i, StationWaveAnnular (x i)) →
      ‖∑ i ∈ S, U i (x i)‖^2 ≤ D * ∑ i ∈ S, (‖x i‖ / w i.2)^2)
    (g : RealFrameAmbient) (S : Finset (ModeIndex × ℤ))
    (x : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ)) (hx : ∀ i, StationWaveAnnular (x i)) :
    (∑ i ∈ S, ((⟪g,U i (x i)⟫_ℂ).im +
      (⟪g,U (i.1,-i.2) (stationWaveConj (x i))⟫_ℂ).im))^2 ≤
      4*D*‖g‖^2 * ∑ i ∈ S, (‖x i‖ / w i.2)^2 := by
  let reflect (i : ModeIndex × ℤ) : ModeIndex × ℤ := (i.1, -i.2)
  have hReflect (i : ModeIndex × ℤ) : reflect (reflect i) = i := by
    simp [reflect]
  let embedding : ModeIndex × ℤ ↪ ModeIndex × ℤ :=
    ⟨reflect, Function.Involutive.injective hReflect⟩
  let reflectedInput (i : ModeIndex × ℤ) := stationWaveConj (x (reflect i))
  let cost := ∑ i ∈ S, (‖x i‖ / w i.2)^2
  let direct := ∑ i ∈ S, U i (x i)
  let reflected := ∑ i ∈ S, U (reflect i) (stationWaveConj (x i))
  have hDirect : ‖direct‖^2 ≤ D * cost := bound S x hx
  have hReflected : ‖reflected‖^2 ≤ D * cost := by
    have hWeight (i : ModeIndex × ℤ) : w (reflect i).2 = w i.2 := hw i.2
    have h := bound (S.map embedding) reflectedInput (fun i => (hx (reflect i)).conj)
    simpa only [Finset.sum_map, embedding, Function.Embedding.coeFn_mk, reflectedInput,
      hReflect, LinearIsometry.norm_map, hWeight, reflected, cost] using h
  have hCost : 0 ≤ cost := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hPrice : 0 ≤ D * cost := mul_nonneg hD hCost
  have hImag (v : RealFrameAmbient) (hv : ‖v‖^2 ≤ D * cost) :
      |(⟪g,v⟫_ℂ).im| ≤ ‖g‖ * Real.sqrt (D * cost) := by
    have hNorm : ‖v‖ ≤ Real.sqrt (D * cost) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rwa [Real.sq_sqrt hPrice]
    exact (Complex.abs_im_le_norm _).trans
      ((norm_inner_le_norm g v).trans (mul_le_mul_of_nonneg_left hNorm (norm_nonneg g)))
  change _ ≤ 4 * D * ‖g‖^2 * cost
  rw [Finset.sum_add_distrib]
  change ((∑ i ∈ S, (⟪g,U i (x i)⟫_ℂ).im) +
    (∑ i ∈ S, (⟪g,U (reflect i) (stationWaveConj (x i))⟫_ℂ).im))^2 ≤ _
  rw [← Complex.im_sum, ← Complex.im_sum, ← inner_sum, ← inner_sum]
  change ((⟪g,direct⟫_ℂ).im + (⟪g,reflected⟫_ℂ).im)^2 ≤ _
  calc
    _ ≤ (2 * (‖g‖ * Real.sqrt (D * cost)))^2 := by
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * (‖g‖ * Real.sqrt (D * cost)))]
      exact (abs_add_le _ _).trans
        ((add_le_add (hImag direct hDirect) (hImag reflected hReflected)).trans_eq (by ring))
    _ = _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hPrice]
      ring

end QG.Scalar.Measurements.Stations
