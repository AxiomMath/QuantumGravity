import QG.Scalar.Laboratory.Newton.Shear.NewtonShearContraction
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearPlateau
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear

/-! The physical cutoff shear as a uniformly bounded real bilinear map. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Boson.WhiteSymbol Scattering
open private trialEinsteinCubicBound trialEinsteinCubicBound_pos trialEinsteinCubicCoefficient_measurable
  trialEinsteinCubicCoefficient_bound trialEinsteinStrongSymbol trialStrongRieszBilinear
  trialStrongRieszBilinear_inner from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private trialShearSpin_integrable_bound from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearForm

set_option autoImplicit false

private def shearScale : ℝ := 3 / (2 * Real.sqrt 2)

private theorem shear_scale_pos : 0 < shearScale := by unfold shearScale; positivity

private def shearMajorant (c : Constants) (k : Space3) : ℝ :=
  (16 * trialEinsteinCubicBound c) * trialShearLegWeight k

private theorem shear_majorant_memLp (c : Constants) : MemLp (shearMajorant c) 2 volume :=
  trialShearLegWeight_memLp.const_mul _

private theorem shear_majorant_nonneg (c : Constants) (k : Space3) : 0 ≤ shearMajorant c k :=
  mul_nonneg (mul_nonneg (by norm_num) (trialEinsteinCubicBound_pos c).le) (trialShearLegWeight_nonneg k)

private theorem shear_symbol_measurable (c : Constants) (a : Spins 3) :
    Measurable (fun k => trialEinsteinStrongSymbol c k a) :=
  trialStrongShearSymbol_measurable (trialEinsteinCubicCoefficient_measurable c) a

private theorem shear_symbol_bound (c : Constants) (k : Shell 3) (a : Spins 3) :
    ‖trialEinsteinStrongSymbol c k a‖ ≤
      if ‖k 0‖ ≤ ‖k 1‖ then shearMajorant c (k 0) else shearMajorant c (k 1) := by
  simpa only [trialEinsteinStrongSymbol, shearMajorant, mul_ite] using trialStrongShearSymbol_bound
    (trialEinsteinCubicBound_pos c).le (trialEinsteinCubicCoefficient_bound c) k a

private theorem shear_cut_measurable (cut : ShearCut) (L : ℝ) :
    Measurable (fun k : Shell 3 => cut.weight (L⁻¹ • k)) := by
  have hScale : Measurable (fun k : Shell 3 => L⁻¹ • k) := by fun_prop
  exact (measurable_weight cut).comp hScale

private def shearMaskedSymbol (c : Constants) (cut : ShearCut) (L : ℝ)
    (k : Shell 3) (a : Spins 3) : ℂ :=
  (cut.weight (L⁻¹ • k) : ℂ) * trialEinsteinStrongSymbol c k a

private theorem shear_masked_symbol_measurable (c : Constants) (cut : ShearCut)
    (L : ℝ) (a : Spins 3) : Measurable (fun k => shearMaskedSymbol c cut L k a) :=
  (shear_cut_measurable cut L).complex_ofReal.mul (shear_symbol_measurable c a)

private theorem shear_masked_symbol_bound (c : Constants) (cut : ShearCut) (L : ℝ)
    (k : Shell 3) (a : Spins 3) :
    ‖shearMaskedSymbol c cut L k a‖ ≤
      if ‖k 0‖ ≤ ‖k 1‖ then shearMajorant c (k 0) else shearMajorant c (k 1) := by
  have h := weight_bounds cut (L⁻¹ • k)
  rw [shearMaskedSymbol, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) h.2).trans (shear_symbol_bound c k a)

private def shearMaskedForm (c : Constants) (cut : ShearCut) (L : ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 => ↥realFrameSpace) ℝ :=
  trialShearStrongForm (shear_masked_symbol_measurable c cut L)
    (shear_majorant_memLp c) (shear_majorant_nonneg c) (shear_masked_symbol_bound c cut L)

/-- The Riesz representative of the strong shear with the physical cutoff at inverse scale. -/
def newtonShearRiesz (c : Constants) (cut : ShearCut) (L : ℝ) :
    ↥realFrameSpace →L[ℝ] ↥realFrameSpace →L[ℝ] ↥realFrameSpace :=
  shearScale • trialStrongRieszBilinear (shearMaskedForm c cut L)

theorem newton_shear_riesz_inner (c : Constants) (cut : ShearCut) (L : ℝ)
    (u v w : realFrameSpace) :
    ⟪newtonShearRiesz c cut L u v, w⟫_ℝ =
      (3 / (2 * Real.sqrt 2)) * (∑ a : Spins 3, ∫ p,
        spinTriple (a 0) (a 1) (a 2)
          (fun k => (cut.weight (L⁻¹ • k) : ℂ) * trialEinsteinStrongSymbol c k a)
          (frameRep u) (frameRep v) (frameRep w) p).re := by
  change ⟪shearScale • trialStrongRieszBilinear (shearMaskedForm c cut L) u v, w⟫_ℝ = _
  refine (real_inner_smul_left (trialStrongRieszBilinear (shearMaskedForm c cut L) u v) w
    shearScale).trans ?_
  erw [trialStrongRieszBilinear_inner]
  unfold shearMaskedForm
  erw [trialShearStrongForm_apply]
  rfl

private theorem shear_frame_norm (u : realFrameSpace) : normAmp (frameRep u) = ‖u‖ := by
  rw [normAmp, realFrame_pair_rep, Complex.ofReal_re, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

private theorem shear_norm_le {x : realFrameSpace} {B : ℝ} (hB : 0 ≤ B)
    (h : ⟪x, x⟫_ℝ ≤ B * ‖x‖) : ‖x‖ ≤ B := by
  rcases (norm_nonneg x).eq_or_lt with hZero | hPos
  · rw [← hZero]
    exact hB
  · rw [real_inner_self_eq_norm_sq, pow_two] at h
    exact le_of_mul_le_mul_right h hPos

/-- A single bound holds for all cutoff choices and all inverse scales. -/
theorem newton_shear_riesz_bound (c : Constants) :
    ∃ C > (0 : ℝ), ∀ (cut : ShearCut) (L : ℝ) (u v : realFrameSpace),
      ‖newtonShearRiesz c cut L u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  let A := 2 * Real.sqrt (∫ k, shearMajorant c k ^ 2)
  let N : ℝ := Fintype.card (Spins 3)
  let C := 1 + shearScale * (N * A)
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hC : 0 < C := add_pos_of_pos_of_nonneg (by norm_num)
    (mul_nonneg shear_scale_pos.le (mul_nonneg hN hA))
  refine ⟨C, hC, fun cut L u v => ?_⟩
  let x := newtonShearRiesz c cut L u v
  let I (a : Spins 3) := ∫ p, spinTriple (a 0) (a 1) (a 2)
    (fun k => shearMaskedSymbol c cut L k a) (frameRep u) (frameRep v) (frameRep x) p
  have hSpin (a : Spins 3) : ‖I a‖ ≤ A * ‖u‖ * ‖v‖ * ‖x‖ := by
    simpa only [I, A, shear_frame_norm] using (trialShearSpin_integrable_bound
      (shear_masked_symbol_measurable c cut L a) (shear_majorant_memLp c) (shear_majorant_nonneg c)
      (fun k => shear_masked_symbol_bound c cut L k a) (a 0) (a 1) (a 2)
      (frameRep_real u).1 (frameRep_real v).1 (frameRep_real x).1).2
  apply shear_norm_le (mul_nonneg (mul_nonneg hC.le (norm_nonneg _)) (norm_nonneg _))
  change ⟪newtonShearRiesz c cut L u v, x⟫_ℝ ≤ _
  rw [newton_shear_riesz_inner]
  change shearScale * (∑ a, I a).re ≤ C * ‖u‖ * ‖v‖ * ‖x‖
  have hSum : (∑ a, I a).re ≤ N * (A * ‖u‖ * ‖v‖ * ‖x‖) := by
    calc
      _ ≤ ‖∑ a, I a‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ ∑ a, ‖I a‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Spins 3, A * ‖u‖ * ‖v‖ * ‖x‖ := Finset.sum_le_sum fun a _ => hSpin a
      _ = _ := by simp only [N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    _ ≤ shearScale * (N * (A * ‖u‖ * ‖v‖ * ‖x‖)) :=
      mul_le_mul_of_nonneg_left hSum shear_scale_pos.le
    _ = (shearScale * (N * A)) * ‖u‖ * ‖v‖ * ‖x‖ := by ring
    _ ≤ _ := by
      gcongr
      exact le_add_of_nonneg_left (by norm_num)

/-- With the two inputs fixed, the masked shear converges in the real-frame norm. -/
theorem newton_shear_riesz_limit (c : Constants) (cut : ShearCut) (u v : realFrameSpace) :
    Tendsto (fun L : ℝ => newtonShearRiesz c cut L u v) atTop
      (𝓝 (trialEinsteinStrongRiesz c u v)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let N : ℝ := Fintype.card (Spins 3)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let δ := (ε / 2) / (shearScale * (N + 1))
  have hDen : 0 < shearScale * (N + 1) := mul_pos shear_scale_pos (by linarith)
  have hδ : 0 < δ := div_pos (half_pos hε) hDen
  have hPrice : shearScale * (N * δ) ≤ ε / 2 := by
    calc
      _ ≤ shearScale * ((N + 1) * δ) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith : N ≤ N + 1) hδ.le) shear_scale_pos.le
      _ = _ := by rw [← mul_assoc, mul_comm _ δ]; exact div_mul_cancel₀ _ hDen.ne'
  have hLimit (a : Spins 3) :=
    newton_shear_contraction (shear_symbol_measurable c a) (shear_majorant_memLp c)
      (shear_majorant_nonneg c) (fun k => shear_symbol_bound c k a) (a 0) (a 1) (a 2)
      (frameRep_real u).1 (frameRep_real v).1 (shear_cut_measurable cut)
      (fun L k => weight_bounds cut (L⁻¹ • k)) (newton_shear_plateau cut) δ hδ
  filter_upwards [eventually_all.mpr hLimit] with L hL
  rw [dist_eq_norm]
  let x := newtonShearRiesz c cut L u v - trialEinsteinStrongRiesz c u v
  let I (a : Spins 3) := ∫ p, spinTriple (a 0) (a 1) (a 2)
    (fun k => shearMaskedSymbol c cut L k a) (frameRep u) (frameRep v) (frameRep x) p
  let J (a : Spins 3) := ∫ p, spinTriple (a 0) (a 1) (a 2)
    (fun k => trialEinsteinStrongSymbol c k a) (frameRep u) (frameRep v) (frameRep x) p
  have hSpin (a : Spins 3) : ‖I a - J a‖ ≤ δ * ‖x‖ := by
    simpa only [I, J, shearMaskedSymbol, shear_frame_norm] using hL a (frameRep_real x).1
  have hInner : ⟪x, x⟫_ℝ = shearScale * (∑ a, (I a - J a)).re := by
    change ⟪newtonShearRiesz c cut L u v - trialEinsteinStrongRiesz c u v, x⟫_ℝ = _
    rw [inner_sub_left, newton_shear_riesz_inner, trialEinsteinStrongRiesz_inner]
    change shearScale * (∑ a, I a).re - shearScale * (∑ a, J a).re = _
    rw [← mul_sub, ← Complex.sub_re, ← Finset.sum_sub_distrib]
  have hSum : (∑ a, (I a - J a)).re ≤ N * (δ * ‖x‖) := by
    calc
      _ ≤ ‖∑ a, (I a - J a)‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ ∑ a, ‖I a - J a‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Spins 3, δ * ‖x‖ := Finset.sum_le_sum fun a _ => hSpin a
      _ = _ := by simp only [N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hNorm : ‖x‖ ≤ ε / 2 := by
    apply shear_norm_le (half_pos hε).le
    rw [hInner]
    calc
      _ ≤ shearScale * (N * (δ * ‖x‖)) := mul_le_mul_of_nonneg_left hSum shear_scale_pos.le
      _ = (shearScale * (N * δ)) * ‖x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hPrice (norm_nonneg _)
  exact hNorm.trans_lt (half_lt_self hε)

end QG.Scalar.Laboratory
