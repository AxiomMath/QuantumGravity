import QG.Spectral.Powers
import QG.Spectral.Comparison

/-! Resolvent bounds and power graph estimates from gaps in spectral vector laws. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert}

private def gapShift (z : ℂ) (e : ℝ) : ℂ := (e : ℂ) - z

private theorem gapShift_measurable (z : ℂ) : Measurable (gapShift z) :=
  freqMeas.sub measurable_const

private def gapSet (z : ℂ) (δ : ℝ) : Set ℝ := {e | δ ≤ ‖gapShift z e‖}

private theorem gapSet_measurable (z : ℂ) (δ : ℝ) : MeasurableSet (gapSet z δ) :=
  measurableSet_le measurable_const (gapShift_measurable z).norm

private def gapReciprocal (z : ℂ) (δ : ℝ) : ℝ → ℂ :=
  (gapSet z δ).indicator (fun e => (gapShift z e)⁻¹)

private theorem gapReciprocal_bound (z : ℂ) {δ : ℝ} (hδ : 0 < δ) (e : ℝ) :
    ‖gapReciprocal z δ e‖ ≤ δ⁻¹ := by
  by_cases he : e ∈ gapSet z δ
  · rw [gapReciprocal, Set.indicator_of_mem he, norm_inv]
    exact (inv_le_inv₀ (hδ.trans_le he) hδ).mpr he
  · rw [gapReciprocal, Set.indicator_of_notMem he, norm_zero]
    exact inv_nonneg.mpr hδ.le

private theorem gapReciprocal_bb (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    IsBoundedBorel (gapReciprocal z δ) :=
  ⟨(gapShift_measurable z).inv.indicator (gapSet_measurable z δ), δ⁻¹, gapReciprocal_bound z hδ⟩

private theorem gapShift_mul_reciprocal (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    gapShift z * gapReciprocal z δ = ind (gapSet z δ) := by
  ext e
  by_cases he : e ∈ gapSet z δ
  · have hn : gapShift z e ≠ 0 := norm_pos_iff.mp (hδ.trans_le he)
    simp [gapReciprocal, ind, he, hn]
  · simp [gapReciprocal, ind, he]

private theorem shiftedOperatorGraph (S : Spectrum H) (z : ℂ) (v w : H.E) :
    Graph (S.mult (gapShift z)) v (w - z • v) ↔ Graph S.operator v w := by
  have hc : Graph (S.mult (fun _ : ℝ => -z)) v (-(z • v)) := by
    simpa only [neg_smul] using graphConst S v (-z)
  have hf : gapShift z = freq + (fun _ : ℝ => -z) := by
    ext e
    simp [gapShift, freq, sub_eq_add_neg]
  rw [hf, sub_eq_add_neg]
  exact graphAddIff (f := freq) (w := w) freqMeas measurable_const hc

/-- A uniform gap in the vector laws supplies an inverse on the full Hilbert space,
with the reciprocal gap as its norm bound. The inverse preserves every maximal power graph. -/
theorem inverseAtOfSpectralGap (S : Spectrum H) (z : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ v, ∀ᵐ (e : ℝ) ∂S.law v, δ ≤ ‖(e : ℂ) - z‖) :
    ∃ R : Op H, InverseAt S.operator z R ∧ ‖R‖ ≤ δ⁻¹ ∧
      ∀ (p : ℝ) v w, Graph (S.power p) v w → Graph (S.power p) (R v) (R w) := by
  let g := gapReciprocal z δ
  have hg := gapReciprocal_bb z hδ
  have hp : IsBoundedBorel (gapShift z * g) := by
    rw [gapShift_mul_reciprocal z hδ]
    exact indBB (gapSet_measurable z δ)
  have hprod (v : H.E) : S.bounded (gapShift z * g) v = v := by
    rw [gapShift_mul_reciprocal z hδ]
    exact (boundedCongr S (indBB (gapSet_measurable z δ)) bbOne
      ((hgap v).mono fun e he => Set.indicator_of_mem (s := gapSet z δ) he (1 : ℝ → ℂ))).trans (boundedOne S v)
  refine ⟨S.bounded g, ?_, boundedNorm S hg (inv_nonneg.mpr hδ.le) (gapReciprocal_bound z hδ), ?_⟩
  · intro v w
    rw [← shiftedOperatorGraph S z v w]
    constructor
    · intro h
      have hleft := boundedAfterGraph (gapShift_measurable z) hg h
      rw [mul_comm] at hleft
      exact (graphUnique hleft (graphBounded S hp v)).trans (hprod v)
    · intro h
      have hright := multOnBounded S (gapShift_measurable z) hg hp (w - z • v)
      rwa [hprod, h] at hright
  · intro p v w h
    exact boundedPreserves (powerMeas p) hg h

/-- A nonreal shift is separated from the real spectra by its absolute imaginary part. -/
theorem inverseAtNonreal (S : Spectrum H) {z : ℂ} (hz : z.im ≠ 0) :
    ∃ R : Op H, InverseAt S.operator z R ∧ ‖R‖ ≤ |z.im|⁻¹ ∧
      ∀ (p : ℝ) v w, Graph (S.power p) v w → Graph (S.power p) (R v) (R w) :=
  inverseAtOfSpectralGap S z (abs_pos.mpr hz) fun _ => ae_of_all _ fun e => by
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using
      Complex.abs_im_le_norm ((e : ℂ) - z)

/-- An inverse under the same gap controls a graph-level error by the graph-level residual. -/
theorem inverseAtGraphResidual {S : Spectrum H} {z : ℂ} {R : Op H} (hR : InverseAt S.operator z R)
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ v, ∀ᵐ (e : ℝ) ∂S.law v, δ ≤ ‖(e : ℂ) - z‖)
    {p : ℝ} {x v w y : H.E} (hv : Graph S.operator v w)
    (hy : Graph (S.power p) (x - (w - z • v)) y) :
    S.graphBound p (R x - v) (δ⁻¹ * ‖y‖) := by
  obtain ⟨Q, hQ, hn, hGraph⟩ := inverseAtOfSpectralGap S z hδ hgap
  rw [← hR.unique hQ] at hn hGraph
  have he := hGraph p _ _ hy
  rw [map_sub, (hR v w).mp hv] at he
  exact ⟨R y, he, R.le_of_opNorm_le hn y⟩

/-- If zero is isolated in the vector laws, the component away from its spectral
projection is controlled in every power graph by the operator output in that graph. -/
theorem zeroGapPowerGraphBound (S : Spectrum H) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ v, ∀ᵐ e ∂S.law v, e = 0 ∨ δ ≤ |e|)
    {p : ℝ} {v w y : H.E} (hv : Graph S.operator v w) (hy : Graph (S.power p) w y) :
    S.graphBound p (v - S.P {0} v) (δ⁻¹ * ‖y‖) := by
  let g := gapReciprocal 0 δ
  let R := S.bounded g
  have hg := gapReciprocal_bb 0 hδ
  have hmeas : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton _
  have hprod : g * freq = ind (gapSet 0 δ) := by
    rw [mul_comm]
    exact (show freq = gapShift 0 by ext e; simp [freq, gapShift]) ▸ gapShift_mul_reciprocal 0 hδ
  have hp : IsBoundedBorel (g * freq) := by
    rw [hprod]
    exact indBB (gapSet_measurable 0 δ)
  have hs : (g * freq + ind {0}) =ᵐ[S.law v] 1 := by
    rw [hprod]
    filter_upwards [hgap v] with e he
    rcases he with rfl | he
    · have hn : (0 : ℝ) ∉ gapSet 0 δ := by
        simp [gapSet, gapShift, not_le.mpr hδ]
      simp [ind, hn]
    · have ht : e ∈ gapSet 0 δ := by simpa [gapSet, gapShift, Complex.norm_real, Real.norm_eq_abs] using he
      have hne : e ≠ 0 := by
        intro hzero
        simp [hzero, not_le.mpr hδ] at he
      simp [ind, ht, hne]
  have hc := graphAdd hp.1 (indBB hmeas).1 (boundedAfterGraph freqMeas hg hv)
    (graphBounded S (indBB hmeas) v)
  rw [boundedInd S hmeas] at hc
  have he : R w = v - S.P {0} v := by
    apply eq_sub_of_add_eq
    exact graphUnique ((graphCongr S (bbAdd hp (indBB hmeas)).1 bbOne.1 hs).mp hc)
      (graphOne S v)
  have hy' : Graph (S.power p) (R w) (R y) := boundedPreserves (powerMeas p) hg hy
  rw [he] at hy'
  have hn : ‖R‖ ≤ δ⁻¹ := boundedNorm S hg (inv_nonneg.mpr hδ.le) (gapReciprocal_bound 0 hδ)
  exact ⟨R y, hy', R.le_of_opNorm_le hn y⟩

end QG.Spectral
