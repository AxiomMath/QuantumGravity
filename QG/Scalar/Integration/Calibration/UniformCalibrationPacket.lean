import QG.Scalar.Geometry.Normalization.CalibrationStaticPacket
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform dilation derivatives at the original calibration packet. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Canonical.BH.Calibration

private theorem packet_slope_uniform {K : Set ℝ} (hK : IsCompact K)
    {η : ℝ} (hη : 0 < η) (p : ℝ → ℝ → ℝ) (rate : ℝ × ℝ → ℝ)
    (hDer : ∀ a ∈ K, ∀ t ∈ Icc 0 η, HasDerivAt (p a) (rate (a, t)) t)
    (hRate : ContinuousOn rate (K ×ˢ Icc 0 η)) :
    ∀ ε > (0 : ℝ), ∃ d > (0 : ℝ), ∀ a ∈ K, ∀ t ∈ Ioc 0 d,
      |t⁻¹ * (p a t - p a 0) - rate (a, 0)| ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hCont⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hRate) ε hε
  refine ⟨min η (δ / 2), lt_min hη (by positivity), fun a ha t ht => ?_⟩
  have hτη : t ≤ η := ht.2.trans (min_le_left _ _)
  have hτδ : t < δ := (ht.2.trans (min_le_right _ _)).trans_lt (by linarith)
  let q := fun u => p a u - u * rate (a, 0)
  have hq (u : ℝ) (hu : u ∈ Icc 0 t) :
      HasDerivAt q (rate (a, u) - rate (a, 0)) u :=
    (hDer a ha u ⟨hu.1, hu.2.trans hτη⟩).sub (by
      simpa only [id_eq, one_mul] using (hasDerivAt_id u).mul_const (rate (a, 0)))
  have hBound (u : ℝ) (hu : u ∈ Ico 0 t) :
      ‖rate (a, u) - rate (a, 0)‖ ≤ ε := by
    have hdist : dist (a, u) (a, 0) < δ := by
      simpa [Prod.dist_eq, Real.dist_eq, abs_of_nonneg hu.1] using And.intro hδ (hu.2.trans hτδ)
    have h := hCont (a, u) ⟨ha, hu.1, hu.2.le.trans hτη⟩ (a, 0) ⟨ha, le_rfl, hη.le⟩ hdist
    simpa only [Real.dist_eq, Real.norm_eq_abs] using h.le
  have hMean := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u hu => (hq u hu).hasDerivWithinAt) hBound t ⟨ht.1.le, le_rfl⟩
  have hMul : t * (t⁻¹ * (p a t - p a 0) - rate (a, 0)) = q t - q 0 := by
    dsimp [q]
    field_simp [ht.1.ne']
    ring
  rw [← hMul, Real.norm_eq_abs, abs_mul, abs_of_pos ht.1, sub_zero, mul_comm ε] at hMean
  exact le_of_mul_le_mul_left hMean ht.1

/-- On a fixed compact set of receiver dates, joint continuity of the
actual packet derivative gives one radius threshold. The packet uses
the original dilation direction and the physical parameter R⁻². -/
theorem calibration_packet_classical_uniform {K : Set ℝ} (hK : IsCompact K)
    {y : ℝ → Amp} {z : ℝ → Aux} (M : ∀ a, Branch (y a) (z a))
    (v : ℝ → Amp) (m : ℝ → ℝ) {η : ℝ} (hη : 0 < η) (rate : ℝ × ℝ → ℝ)
    (hDer : ∀ a ∈ K, ∀ t ∈ Icc 0 η,
      HasDerivAt ((M a).energy ∘ packet (y a) (m a • v a)) (rate (a, t)) t)
    (hRate : ContinuousOn rate (K ×ˢ Icc 0 η))
    (hZero : ∀ a ∈ K, rate (a, 0) = m a * (M a).energy (y a)) :
    ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ a ∈ K,
      |R ^ 2 * ((M a).energy (packet (y a) (m a • v a) ((R⁻¹)^2)) -
        (M a).energy (y a)) - m a * (M a).energy (y a)| ≤ ε := by
  intro ε hε
  obtain ⟨d, hd, hSlope⟩ := packet_slope_uniform hK hη
    (fun a => (M a).energy ∘ packet (y a) (m a • v a)) rate hDer hRate ε hε
  have hLim : Tendsto (fun R : ℝ => (R⁻¹)^2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  filter_upwards [eventually_gt_atTop (0 : ℝ), hLim.eventually (gt_mem_nhds hd)] with R hR hRd
  intro a ha
  have ht : (R⁻¹)^2 ∈ Ioc 0 d := ⟨pow_pos (inv_pos.mpr hR) 2, hRd.le⟩
  simpa only [Function.comp_apply, inv_pow, inv_inv, packet, zero_smul, add_zero, hZero a ha]
    using hSlope a ha _ ht

end QG.Scalar.Integration
