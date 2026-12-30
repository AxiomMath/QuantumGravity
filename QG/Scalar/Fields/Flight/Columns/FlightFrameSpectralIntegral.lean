import QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorPhysical

/-! Young's estimate in the angular convention, retaining a kernel
dominated by the input at k−q and a moment of the coefficient at q. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open private cartesianIntegral_bound from QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorL2

theorem flight_frame_spectral_integral {u : Space3 → ℂ} (hu : Measurable u)
    (hu₂ : MemLp u 2 volume) {h : Space3 → ℝ} (hh : Measurable h) (hi : Integrable h)
    {K : Space3 → Space3 → ℂ} (hK : Measurable (fun p : Space3 × Space3 => K p.1 p.2))
    {C : ℝ} (hC : 0 ≤ C) (he : ∀ k q, ‖K k q‖ ≤ C * h q * ‖u (k-q)‖) :
    let R := fun k => (radialAngularFactor : ℂ) * ∫ q, K k q
    (∀ᵐ k ∂volume, Integrable (K k)) ∧ MemLp R 2 volume ∧
      lpNorm R 2 volume ≤ ‖radialAngularFactor‖ * C * lpNorm h 1 volume * lpNorm u 2 volume := by
  let f := C • h
  have hf : Measurable f := measurable_const.smul hh
  have h₁ : MemLp f 1 volume := (memLp_one_iff_integrable.mpr hi).const_smul C
  have hF := eLpNorm_enorm (p := 1) f (μ := volume) hf.aestronglyMeasurable
  have hG := eLpNorm_enorm (p := 2) u (μ := volume) hu.aestronglyMeasurable
  have hdom (k q) : ‖K k q‖ₑ ≤ ‖f q‖ₑ * ‖u (k-q)‖ₑ := by
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      ((he k q).trans (mul_le_mul_of_nonneg_right (Real.le_norm_self (f q)) (norm_nonneg _)))
  have hYoung := cartesianIntegral_bound hf.enorm hu.enorm (hF.trans_lt h₁.eLpNorm_lt_top)
    (hG.trans_lt hu₂.eLpNorm_lt_top) hK hdom
  rw [hF,hG] at hYoung
  let J := fun k => ∫ q, K k q
  have hReal : lpNorm J 2 volume ≤ lpNorm f 1 volume * lpNorm u 2 volume := by
    have hle := ENNReal.toReal_mono (ENNReal.mul_lt_top h₁.eLpNorm_lt_top hu₂.eLpNorm_lt_top).ne
      hYoung.2.2
    simpa only [J,ENNReal.toReal_mul,toReal_eLpNorm] using hle
  intro R
  refine ⟨hYoung.1,hYoung.2.1.const_smul (radialAngularFactor:ℂ),?_⟩
  change lpNorm ((radialAngularFactor:ℂ) • J) 2 volume ≤ _
  rw [lpNorm_const_smul,coe_nnnorm,Complex.norm_real]
  refine (mul_le_mul_of_nonneg_left hReal (norm_nonneg _)).trans_eq ?_
  rw [show f = C • h from rfl,lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hC]
  ring

end QG.Scalar.Fields
