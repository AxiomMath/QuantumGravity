import QG.Scalar.Laboratory.Communication.WorkingSpace.RowOrders

/-! Passing spectral graph prices through vector integrals. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Recognition Spectral

/-- The sharp spectral cuts pass an integrable graph budget to the
integrated vector, as in the one-date Weyl integral estimate. -/
theorem graphBound_integral_of_integrable {H : Hilbert} {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} (E : Spectrum H) (p : ℝ) {f : Y → H.E} (hf : Integrable f μ)
    {b : Y → ℝ} (hb : Integrable b μ) (h : ∀ᵐ t ∂μ, E.graphBound p (f t) (b t)) :
    E.graphBound p (∫ t, f t ∂μ) (∫ t, b t ∂μ) := by
  apply (sharpCutBound E (powerMeas p) _ _).mpr
  intro n
  let L := E.bounded (cut (powerSymbol p) n)
  change ‖L (∫ t, f t ∂μ)‖ ≤ _
  rw [← L.integral_comp_comm hf]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae ((L.integrable_comp hf).norm) hb ?_)
  exact h.mono fun t ht => (sharpCutBound E (powerMeas p) _ _).mp ht n

variable {H : Hilbert} {E : Spectrum H} {n m : ℕ}

theorem RowPrice.mono_const {C D : ℝ} {T : Op H} (h : RowPrice E n m C T) (hCD : C ≤ D) :
    RowPrice E n m D T := by
  intro v b hv
  obtain ⟨y, hy, hb⟩ := h hv
  obtain ⟨w, _, hw⟩ := hv
  exact ⟨y, hy, hb.trans (mul_le_mul_of_nonneg_right hCD ((norm_nonneg w).trans hw))⟩

/-- Pointwise row prices integrate against the absolute scalar coefficient.
The integration measure can be a restriction to any measurable domain. -/
theorem RowPrice.integral {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (k : Y → ℂ) (R : Y → Op H) (T : Op H) (w : Y → ℝ)
    (hT : ∀ v, T v = ∫ t, k t • R t v ∂μ)
    (hI : ∀ v, Integrable (fun t => k t • R t v) μ)
    (hMoment : Integrable (fun t => ‖k t‖ * w t) μ)
    (hR : ∀ᵐ t ∂μ, RowPrice E n m (w t) (R t)) :
    RowPrice E n m (∫ t, ‖k t‖ * w t ∂μ) T := by
  intro v b hv
  rw [hT, ← integral_mul_const]
  apply graphBound_integral_of_integrable E m (hI v) (hMoment.mul_const b)
  filter_upwards [hR] with t ht
  obtain ⟨y, hy, hY⟩ := ht hv
  refine ⟨k t • y, graphMem.mpr ((E.power m).graph.smul_mem _ (graphMem.mp hy)), ?_⟩
  rw [norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hY (norm_nonneg _)

end QG.Scalar.Measurements.Laboratory
