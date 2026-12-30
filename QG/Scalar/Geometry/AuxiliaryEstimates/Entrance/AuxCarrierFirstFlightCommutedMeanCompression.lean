import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedMeanRows

/-! The mean of the projected mass-inversion defect needs only ordinary order sixteen. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private density density_measurable meanPrice meanPrice_eq_section meanPrice_add_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedMeanRows
open private harmonicLoss spatialLoss weightedMode_loseTwo spatialLoss_memLp from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxDevelopedSourceBudget

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

theorem meanPrice_cut_le_zero_section (n : ℕ) (v : CylinderL2) :
    meanPrice 12 (cylinderCut n v) ≤
      eLpNorm spatialLoss 2 volume * (ENNReal.ofReal ((1+(n:ℝ)^2)^7) * ‖v‖ₑ) := by
  let w := cylinderCut n v
  let D : ℝ := (1+(n:ℝ)^2)^7
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hLoss : weightedMode 12 (density w) 0 = spatialLoss • weightedMode 14 (density w) 0 := by
    rw [weightedMode_loseTwo]
    simp [harmonicLoss]
  let _ : ENNReal.HolderTriple 2 2 1 := by
    have h : Real.HolderTriple 2 2 1 := by rw [Real.holderTriple_iff]; norm_num
    simpa using h.ennrealOfReal
  have hSection : eLpNorm (fun k => v (0,k)) 2 volume ≤ ‖v‖ₑ := by
    have hP : (Measure.dirac (0 : ℤ)).prod (volume : Measure Space3) ≤ phaseFrequencyMeasure :=
      Measure.prod_mono (Measure.le_sum Measure.dirac _) le_rfl
    have hM : Measurable (Prod.mk (0 : ℤ) : Space3 → PhaseFrequency) :=
      measurable_const.prodMk measurable_id
    calc
      _ = eLpNorm v 2 ((Measure.dirac (0 : ℤ)).prod (volume : Measure Space3)) := by
        rw [Measure.dirac_prod]
        exact (eLpNorm_map_measure (Lp.stronglyMeasurable v).aestronglyMeasurable hM.aemeasurable).symm
      _ ≤ eLpNorm (⇑v) 2 phaseFrequencyMeasure := eLpNorm_mono_measure _ hP
      _ = ‖v‖ₑ := (Lp.enorm_def v).symm
  have hW : eLpNorm (weightedMode 14 (density w) 0) 2 volume ≤ ENNReal.ofReal D * ‖v‖ₑ := by
    refine (eLpNorm_mono_ae (weightedMode_measurable (density_measurable w 0).aestronglyMeasurable) ?_).trans
      ((eLpNorm_const_smul (p := (2 : ℝ≥0∞)) (μ := volume) D (fun k => v (0,k))).le.trans ?_)
    · filter_upwards [cylinder_ae_section (cylinderCut_ae n v) 0] with k hk
      change w (0,k) = _ at hk
      rw [norm_weightedMode, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hD]
      by_cases h : ((0 : ℤ),k) ∈ cylinderCutSet n
      · simp only [Set.indicator_of_mem h] at hk
        change auxModeWeight 14 0 k * ‖w (0,k)‖ ≤ D * ‖v (0,k)‖
        rw [hk]
        have hn : ‖k‖ ≤ (n:ℝ) := mem_closedBall_zero_iff.mp h.2
        have hWeight : auxModeWeight 14 0 k ≤ D := by
          unfold auxModeWeight D
          simp only [Int.cast_zero, zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,Real.sqrt_one,one_mul]
          rw [show (14 : ℕ) = 2*7 by decide, pow_mul, show ScalarModel.bracket k ^ 2 = 1+‖k‖^2 from QG.Geometry.bracket_sq k]
          exact pow_le_pow_left₀ (by positivity) (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) 1) _
        exact mul_le_mul_of_nonneg_right hWeight (norm_nonneg _)
      · simp only [Set.indicator_of_notMem h] at hk
        change auxModeWeight 14 0 k * ‖w (0,k)‖ ≤ D * ‖v (0,k)‖
        rw [hk,norm_zero,mul_zero]
        exact mul_nonneg hD (norm_nonneg _)
    · rw [← ofReal_norm, Real.norm_of_nonneg hD]
      exact mul_le_mul_right hSection _
  rw [meanPrice_eq_section,hLoss]
  exact (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) spatialLoss_memLp.aestronglyMeasurable
    (weightedMode_measurable (density_measurable w 0).aestronglyMeasurable)).trans
      (mul_le_mul_right hW _)

/-- Only the zero harmonic is read by the physical mean. Comparing projected
sources avoids a separate unprojected flat-source tail. -/
theorem eventually_carrierCompressed_axis_source_le_of_projected_mean_lowOrder {e : ℝ} (he : 0 < e)
    {G L : ℝ≥0∞} (hG : G < ∞) (hL : L < ∞) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
        (s : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
        (v₀ : ReducedRate → CylinderL2) (j : ReducedComponent),
      let m := cylinderMassSource M s (configurationSources s n a u)
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      let T := ∑ b : Axis, cylinderCutDerivative Q n b (v₀ (b.succ,j))
      let g := (∑ b : Axis, cylinderCutDerivative Q n b (u (.inr (b.succ,j)))) - T
      ‖m‖ ≤ 1/2 →
      eLpNorm (cylinderWeightedMode 8 (density f)) 2 phaseFrequencyMeasure ≤ G →
      meanPrice 12 (cylinderCut n (f-g)) ≤ L →
      ∀ x i (d : ℕ), d ≤ 11 →
      let F := fun _ : ℝ => carrierCutAxisJet n i d
        (cylinderCompressedWaveForcing P M s n Q a u j + T)
      let N := ‖(auxFourierNormalization : ℂ)‖
      |carrierRealMean n F 0 x| ≤ N*(L.toReal+e) ∧
        ‖carrierCutRealMeanGradient n F (0,x)‖ ≤ 3*(N*(L.toReal+e)) := by
  let J := eLpNorm spatialLoss 2 (volume : Measure Space3)
  have hJ : J < ∞ := spatialLoss_memLp.eLpNorm_lt_top
  let b (n : ℕ) : ℝ := 1+(n:ℝ)^2
  let A := J.toReal*G.toReal
  have hb : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n => A*(b n)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (tendsto_inv_atTop_zero.comp hb).const_mul A
  filter_upwards [hlim.eventually_lt_const he] with n hn
  intro c P M s Q a u v₀ j m f T g hm hf hMean x i d hd F N
  let V := cylinderCompressedWaveForcing P M s n Q a u j + T
  let δ := Ring.inverse (cylinderTimeBlock n m) (cylinderCut n (f+cylinderConvolution m f)) -
    cylinderCut n f
  have hb₀ : 0 < b n := by dsimp [b]; positivity
  have hδ : ‖δ‖ₑ ≤ ENNReal.ofReal ((b n)^8)⁻¹ * G := by
    exact ((enorm_cylinderTimeBlock_inverse_undivided_sub_cut_le n 8 m hm f).trans
      (mul_le_mul_right hf _))
  have hE : meanPrice 12 (cylinderCut n δ) ≤ ENNReal.ofReal e := by
    refine (meanPrice_cut_le_zero_section n δ).trans ((mul_le_mul_right (mul_le_mul_right hδ _) _).trans ?_)
    change J * (ENNReal.ofReal ((b n)^7) * (ENNReal.ofReal (((b n)^8)⁻¹) * G)) ≤ _
    rw [← ENNReal.ofReal_toReal hJ.ne, ← ENNReal.ofReal_toReal hG.ne,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((b n)^8)⁻¹),
      ← ENNReal.ofReal_mul (pow_nonneg hb₀.le _),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    have h : J.toReal * (b n ^ 7 * ((b n ^ 8)⁻¹ * G.toReal)) = A*(b n)⁻¹ := by
      dsimp only [A]
      field_simp [hb₀.ne']
    exact h.trans_le hn.le
  have hV : V = δ + (cylinderCut n f - g) := by
    simp only [V,δ,cylinderCompressedWaveForcing,cylinderCompressedField,cylinderBeforeDivision,Fin.cases_zero]
    generalize Ring.inverse (cylinderTimeBlock n m) (cylinderCut n (f+cylinderConvolution m f)) = z
    generalize cylinderCut n f = w
    dsimp only [g]
    abel
  have heq : cylinderCut n V = cylinderCut n δ + cylinderCut n (f-g) := by
    simp only [hV,map_add,map_sub,cylinderCut_idem]
  have hPrice : meanPrice 12 (cylinderCut n V) ≤ L + ENNReal.ofReal e := by
    rw [heq,add_comm L]
    exact (meanPrice_add_le 12 _ _).trans (add_le_add hE hMean)
  simpa only [ENNReal.toReal_add hL.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he.le, F, N, V] using
    carrierCut_axis_mean_source_le_of_zeroMode n V (ENNReal.add_lt_top.mpr ⟨hL,ENNReal.ofReal_lt_top⟩)
      hPrice x i d hd

end QG.Scalar.Geometry.AuxiliaryPrice
