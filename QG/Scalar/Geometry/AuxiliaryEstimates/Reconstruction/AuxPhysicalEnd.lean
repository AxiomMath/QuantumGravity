import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhaseRegularity
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Group.Tannery

/-! The reconstructed periodic fields and their controlled derivatives
vanish at the fixed physical spatial end. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

private theorem cis_add' (a b : ℝ) : cis (a+b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem tendsto_inverseMode (b : Space3 → ℂ) :
    Tendsto (fun x => ∫ k, cis ⟪k,x⟫_ℝ * b k) (Bornology.cobounded Space3) (𝓝 0) := by
  let d : ℝ := 2 * Real.pi
  have hd : d ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  let A : Space3 ≃ₜ Space3 := Homeomorph.smulOfNeZero (-d⁻¹) (neg_ne_zero.mpr (inv_ne_zero hd))
  have hA : Tendsto A (cocompact Space3) (cocompact Space3) := A.map_cocompact.le
  rw [Metric.cobounded_eq_cocompact]
  refine ((tendsto_integral_exp_inner_smul_cocompact b).comp hA).congr ?_
  intro x
  apply integral_congr_ae
  refine .of_forall fun k => ?_
  change (Real.fourierChar (-⟪k,A x⟫_ℝ) : Circle) • b k = cis ⟪k,x⟫_ℝ * b k
  rw [Circle.smul_def]
  congr 1
  rw [Real.fourierChar_apply, cis]
  change Complex.exp (↑(2 * Real.pi * (-⟪k, (-d⁻¹) • x⟫_ℝ)) * Complex.I) = _
  rw [real_inner_smul_right]
  congr 1
  push_cast
  simp only [d, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem auxFourierMode_eq_phase_mul (Q t : ℝ) (b : ModeDensity) (l : ℤ) (x : Space3) :
    auxFourierMode Q b t x l = cis ((l : ℝ) * (t + Q * x 2)) *
      ∫ k, cis ⟪k,x⟫_ℝ * b l k := by
  unfold auxFourierMode
  simp_rw [cis_add', mul_assoc, integral_const_mul]

theorem norm_auxFourierMode_spatialIntegral (Q t : ℝ) (b : ModeDensity) (l : ℤ) (x : Space3) :
    ‖auxFourierMode Q b t x l‖ = ‖∫ k, cis ⟪k,x⟫_ℝ * b l k‖ := by
  rw [auxFourierMode_eq_phase_mul, norm_mul]
  simp only [cis, Complex.norm_exp_I_mul_ofReal, one_mul]

/-- The decay for a fixed phase uses only the absolute mode mass. -/
theorem tendsto_evalMode_spatial_end {s : ℕ} (Q t : ℝ) {b : ModeDensity}
    (hb : ∀ l, Measurable (b l)) (h : modeSourceNorm s 1 b < ∞) :
    Tendsto (evalMode Q b t) (Bornology.cobounded Space3) (𝓝 0) := by
  obtain ⟨_, hSum⟩ := modeSourceNorm_L1_integrable (fun l => (hb l).aestronglyMeasurable) h
  have hModes (l : ℤ) :
      Tendsto (fun x => auxFourierMode Q b t x l) (Bornology.cobounded Space3) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_auxFourierMode_spatialIntegral]
    simpa only [norm_zero] using (tendsto_inverseMode (b l)).norm
  have hBound (x : Space3) (l : ℤ) : ‖auxFourierMode Q b t x l‖ ≤ ∫ k, ‖b l k‖ := by
    rw [norm_auxFourierMode_spatialIntegral]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul, le_refl]
  have hSum' := tendsto_tsum_of_dominated_convergence hSum hModes (.of_forall hBound)
  have hSum'' : Tendsto (fun x => ∑' l, auxFourierMode Q b t x l)
      (Bornology.cobounded Space3) (𝓝 0) := by
    simpa only [tsum_zero] using hSum'
  change Tendsto (fun x => (auxFourierNormalization : ℂ) * ∑' l, auxFourierMode Q b t x l) _ _
  simpa only [mul_zero] using hSum''.const_mul (auxFourierNormalization : ℂ)

theorem reconstructedAux_graph_slot_end {s : ℕ} (Q t : ℝ)
    (z : AuxiliaryModeGraph Q) (j : AuxiliarySlot) :
    Tendsto (auxiliarySlot (reconstructedAux Q (fun j => graphDensity s (z j)) t) j)
      (Bornology.cobounded Space3) (𝓝 0) := by
  have hm : modeSourceNorm s 1 (graphDensity s (z j)) < ∞ :=
    (affineAuxJetMode_norm_le s z (.inl j)).trans_lt (ENNReal.mul_lt_top (by norm_num) enorm_lt_top)
  have he : auxiliarySlot (reconstructedAux Q (fun j => graphDensity s (z j)) t) j =
      Complex.re ∘ evalMode Q (graphDensity s (z j)) t :=
    funext fun x => reconstructedAux_slot_evalMode Q t _ j x
  rw [he]
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_evalMode_spatial_end Q t (graphDensity_measurable s (z j)) hm)

theorem reconstructedAux_graph_slot_partialD_end {s : ℕ} (hs : 1 ≤ s) (Q t : ℝ)
    (z : AuxiliaryModeGraph Q) (j : AuxiliarySlot) (i : Axis) :
    Tendsto (partialD (auxiliarySlot (reconstructedAux Q (fun j => graphDensity s (z j)) t) j) i)
      (Bornology.cobounded Space3) (𝓝 0) := by
  have hm : modeSourceNorm s 1 (affineAuxJetMode s z (.inr (j,i))) < ∞ :=
    (affineAuxJetMode_norm_le s z (.inr (j,i))).trans_lt (ENNReal.mul_lt_top (by norm_num) enorm_lt_top)
  have he : partialD (auxiliarySlot (reconstructedAux Q (fun j => graphDensity s (z j)) t) j) i =
      Complex.re ∘ evalMode Q (affineAuxJetMode s z (.inr (j,i))) t :=
    funext fun x => reconstructedAux_graph_slot_partialD Q t hs z j i x
  rw [he]
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_evalMode_spatial_end Q t (affineAuxJetMode_measurable s z (.inr (j,i))) hm)

end QG.Scalar.Geometry.AuxiliaryPrice
