import QG.Scalar.Geometry.Dirichlet.Plancherel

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

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open scoped InnerProductSpace

open private localInvNorm localInvNorm_memLp from QG.Scalar.Geometry.Dirichlet.Fourier
open private toLp_norm_sq from QG.Scalar.Geometry.Dirichlet.Plancherel

private theorem local_inv_norm_dilation {L : ℝ} (hL : 0 < L) :
    let g (k : Space3) := L⁻¹ * localInvNorm (L⁻¹ • k)
    MemLp g 2 volume ∧ lpNorm g 2 volume ^ 2 = L * lpNorm localInvNorm 2 volume ^ 2 := by
  intro g
  have hCompose : MemLp (fun k : Space3 => localInvNorm (L⁻¹ • k)) 2 volume := by
    have hNonzero := inv_ne_zero hL.ne'
    let e := Homeomorph.smulOfNeZero (α := Space3) L⁻¹ hNonzero
    have hMap : MemLp localInvNorm 2 (Measure.map e volume) := by
      change MemLp localInvNorm 2 (Measure.map (fun k : Space3 => L⁻¹ • k) volume)
      rw [Measure.map_addHaar_smul volume hNonzero]
      exact localInvNorm_memLp.smul_measure ENNReal.ofReal_ne_top
    exact e.measurableEmbedding.memLp_map_measure_iff.mp hMap
  have hg : MemLp g 2 volume := hCompose.const_mul L⁻¹
  refine ⟨hg, ?_⟩
  have hIntegral (f : Space3 → ℝ) (hf : MemLp f 2 volume) :
      lpNorm f 2 volume ^ 2 = ∫ k, f k ^ 2 := by
    simpa only [Lp.norm_toLp, toReal_eLpNorm, Real.norm_eq_abs, sq_abs] using toLp_norm_sq hf
  rw [hIntegral g hg, hIntegral localInvNorm localInvNorm_memLp]
  simp only [g, mul_pow, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun k => localInvNorm k ^ 2) hL.le,
    finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  field_simp

theorem flight_frame_infra_price :
    ∃ C ≥ (1:ℝ), ∀ {δ A : ℝ}, 0 < δ → 0 ≤ A →
      ∀ (u : FourierLp), (∀ᵐ k ∂volume, ‖k‖ < δ^2 → ‖u k‖ ≤ A) →
      ∃ v : FourierLp, (⇑v =ᵐ[volume] fun k => ‖k‖⁻¹ • u k) ∧
        ‖v‖ ≤ C*A*δ + (δ^2)⁻¹*‖u‖ := by
  let C := max 1 (lpNorm localInvNorm 2 volume)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro δ A hδ hA u hu
  let L := δ^2
  have hL : 0 < L := pow_pos hδ _
  let g (k : Space3) := L⁻¹ * localInvNorm (L⁻¹ • k)
  obtain ⟨hg, hSq⟩ := local_inv_norm_dilation hL
  have hScale : lpNorm g 2 volume = δ * lpNorm localInvNorm 2 volume := by
    apply (sq_eq_sq₀ lpNorm_nonneg (mul_nonneg hδ.le lpNorm_nonneg)).mp
    change lpNorm g 2 volume ^ 2 = (δ * lpNorm localInvNorm 2 volume) ^ 2
    rw [show lpNorm g 2 volume ^ 2 = L * lpNorm localInvNorm 2 volume ^ 2 from hSq, mul_pow]
  have hgFormula (k : Space3) : g k = if ‖k‖ < L then ‖k‖⁻¹ else 0 := by
    change L⁻¹ * (if ‖L⁻¹ • k‖ < 1 then ‖L⁻¹ • k‖⁻¹ else 0) = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
    have hlt : L⁻¹ * ‖k‖ < 1 ↔ ‖k‖ < L := by rw [inv_mul_lt_iff₀ hL, mul_one]
    by_cases hk : ‖k‖ < L
    · rw [ite_eq_left (hlt.mpr hk), ite_eq_left hk, mul_inv_rev, inv_inv, mul_left_comm,
        inv_mul_cancel₀ hL.ne', mul_one]
    · simp only [ite_eq_right (fun h => hk (hlt.mp h)), ite_eq_right hk, mul_zero]
  let gLow : Space3 → ℝ := A • g
  let gHigh : Space3 → ℝ := L⁻¹ • (fun k => ‖u k‖)
  let f (k : Space3) := ‖k‖⁻¹ • u k
  have hLow : MemLp gLow 2 volume := hg.const_smul A
  have hHigh : MemLp gHigh 2 volume := (Lp.memLp u).norm.const_smul L⁻¹
  have hMeas : AEStronglyMeasurable f volume :=
    (measurable_norm.inv : Measurable (fun k : Space3 => ‖k‖⁻¹)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable u)
  have hBound : ∀ᵐ k ∂volume, ‖f k‖ ≤ (gLow + gHigh) k := by
    filter_upwards [hu] with k hk
    change ‖‖k‖⁻¹ • u k‖ ≤ A * g k + L⁻¹ * ‖u k‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg k)), hgFormula k]
    by_cases hInside : ‖k‖ < L
    · rw [ite_eq_left hInside]
      calc
        ‖k‖⁻¹ * ‖u k‖ ≤ ‖k‖⁻¹ * A :=
          mul_le_mul_of_nonneg_left (hk hInside) (inv_nonneg.mpr (norm_nonneg k))
        _ = A * ‖k‖⁻¹ := mul_comm _ _
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hL.le) (norm_nonneg _))
    · rw [ite_eq_right hInside, mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hL (le_of_not_gt hInside)) (norm_nonneg _)
  have hv : MemLp f 2 volume := (hLow.add hHigh).mono' hMeas hBound
  refine ⟨hv.toLp f, hv.coeFn_toLp, ?_⟩
  have hDomLp : lpNorm f 2 volume ≤ lpNorm (gLow + gHigh) 2 volume := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono (hLow.add hHigh).eLpNorm_ne_top (eLpNorm_mono_ae_real hMeas hBound)
  have hUNorm : lpNorm (fun k => ‖u k‖) 2 volume = ‖u‖ := by
    rw [lpNorm_norm (Lp.aestronglyMeasurable u), Lp.norm_def]
    rfl
  calc
    ‖hv.toLp f‖ = lpNorm f 2 volume := Lp.norm_toLp f hv
    _ ≤ lpNorm (gLow + gHigh) 2 volume := hDomLp
    _ ≤ lpNorm gLow 2 volume + lpNorm gHigh 2 volume := lpNorm_add_le hLow (by norm_num)
    _ = A * (δ * lpNorm localInvNorm 2 volume) + L⁻¹ * ‖u‖ := by
      simp only [gLow, gHigh, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hA,
        Real.norm_of_nonneg (inv_nonneg.mpr hL.le), hScale, hUNorm]
    _ ≤ C * A * δ + (δ^2)⁻¹ * ‖u‖ := by
      apply add_le_add _ (le_refl _)
      calc
        A * (δ * lpNorm localInvNorm 2 volume) = lpNorm localInvNorm 2 volume * (A * δ) := by ring
        _ ≤ C * (A * δ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hA hδ.le)
        _ = C * A * δ := (mul_assoc _ _ _).symm

end QG.Scalar.Fields
