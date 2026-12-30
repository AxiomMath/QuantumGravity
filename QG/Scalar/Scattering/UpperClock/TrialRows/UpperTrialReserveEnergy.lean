import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStagePhysical
import QG.Scalar.Fields.Reconstruction.WaveFourierCut
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! The localized subtraction uses a separate measured quadratic energy
pair for the high-frequency reserve. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open QG.Scalar.Fields (WaveFourierL2 waveL2Multiplier waveL2Multiplier_ae waveL2Multiplier_norm)

private def trialReserveExponent (j : ℕ) (w : ℝ) : ℝ :=
  if w ≤ 1 then 0 else
    Real.smoothTransition (Real.log (Real.log w / (8 * Real.sqrt j)) / (Real.log j / 4))

/-- The frequency-dependent reserve subtraction of the ordered soft word. -/
def trialReserveWeight (j : ℕ) (b w : ℝ) : ℝ :=
  Real.smoothTransition (w / (j : ℝ)^10 - 1) *
    ((j : ℝ)^18)⁻¹ * (((j : ℝ)^18)/b) ^ trialReserveExponent j w

theorem trialReserveWeight_measurable (j : ℕ) (b : ℝ) :
    Measurable (trialReserveWeight j b) := by
  have hp : Measurable (trialReserveExponent j) := by
    unfold trialReserveExponent
    refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
    exact Real.smoothTransition.continuous.measurable.comp
      (((Real.measurable_log.comp (Real.measurable_log.div_const _))).div_const _)
  unfold trialReserveWeight
  exact (((Real.smoothTransition.continuous.measurable.comp
    ((measurable_id.div_const _).sub_const 1)).mul_const _).mul
    (measurable_const.pow hp))

theorem trialReserveWeight_bound {j : ℕ} (hj : 3 ≤ j) {b : ℝ}
    (hb : 0 < b) (hb' : b ≤ (j : ℝ)^18) (w : ℝ) :
    trialReserveWeight j b w ∈ Icc (0 : ℝ) b⁻¹ := by
  have hj₀ : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  let J : ℝ := (j : ℝ)^18
  have hJ : 0 < J := pow_pos hj₀ _
  have hbase : 1 ≤ J/b := (le_div_iff₀ hb).mpr (by simpa only [one_mul] using hb')
  let t := trialReserveExponent j w
  have ht : t ≤ 1 := by
    unfold t trialReserveExponent
    split
    · exact zero_le_one
    · exact Real.smoothTransition.le_one _
  let p := Real.smoothTransition (w / (j : ℝ)^10 - 1)
  have hp : 0 ≤ p := Real.smoothTransition.nonneg _
  have hp₁ : p ≤ 1 := Real.smoothTransition.le_one _
  have hpow : (J/b)^t ≤ J/b := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hbase ht)
  change 0 ≤ p*J⁻¹*(J/b)^t ∧ p*J⁻¹*(J/b)^t ≤ b⁻¹
  refine ⟨mul_nonneg (mul_nonneg hp (inv_nonneg.mpr hJ.le))
    (Real.rpow_nonneg (zero_le_one.trans hbase) _), ?_⟩
  calc
    _ ≤ (1*J⁻¹) * (J/b) := mul_le_mul
      (mul_le_mul_of_nonneg_right hp₁ (inv_nonneg.mpr hJ.le)) hpow
      (Real.rpow_nonneg (zero_le_one.trans hbase) _) (by positivity)
    _ = b⁻¹ := by field_simp [hJ.ne', hb.ne']

theorem trialReserveWeight_zero (j : ℕ) (b : ℝ) {w : ℝ} (hw : w ≤ (j : ℝ)^10)
    (hj : 3 ≤ j) :
    trialReserveWeight j b w = 0 := by
  have hj₀ : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have h := (div_le_iff₀ (pow_pos hj₀ 10)).mpr (show w ≤ 1 * (j : ℝ)^10 by simpa only [one_mul] using hw)
  rw [trialReserveWeight, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), zero_mul, zero_mul]

attribute [local instance] InnerProductSpace.rclikeToReal

private abbrev trialRealWaveProjection (i : Component) : TrialColumnSpace →L[ℝ] WaveFourierL2 :=
  ContinuousLinearMap.proj i

private def trialEnergyBilinear {w : Space3 → ℝ} {C : ℝ} (hw : Measurable w)
    (hC : ∀ k, |w k| ≤ C) : TrialColumnSpace →L[ℝ] TrialColumnSpace →L[ℝ] ℝ :=
  let M := (waveL2Multiplier (Complex.continuous_ofReal.measurable.comp hw)
    (fun k => (Complex.norm_real (w k)).trans_le (hC k))).restrictScalars ℝ
  ∑ i : Component,
    (((innerSL ℝ : WaveFourierL2 →L[ℝ] WaveFourierL2 →L[ℝ] ℝ).comp
      (trialRealWaveProjection i)).flip.comp (M.comp (trialRealWaveProjection i))).flip

/-- The degree-two real Taylor form is exactly the extra measured energy
pair. The Wick construction supplies its existing unweighted localized
pair and its unlocalized position pair. -/
def trialWeightedEnergyTerm {w : Space3 → ℝ} {C : ℝ} (hw : Measurable w)
    (hC : ∀ k, |w k| ≤ C) : TrialRealTaylorTerm where
  degree := 2
  form := Complex.ofRealCLM.compContinuousMultilinearMap
    ((continuousMultilinearCurryFin1 ℝ TrialColumnSpace ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (trialEnergyBilinear hw hC)).uncurryLeft
  realValue := by intros; simp

theorem trialWeightedEnergyTerm_apply {w : Space3 → ℝ} {C : ℝ} (hw : Measurable w)
    (hC : ∀ k, |w k| ≤ C) (z : Fin 2 → TrialColumnSpace) :
    (trialWeightedEnergyTerm hw hC).form z =
      ((∑ i : Component, (⟪z 0 i, waveL2Multiplier (Complex.continuous_ofReal.measurable.comp hw)
        (fun k => (Complex.norm_real (w k)).trans_le (hC k)) (z 1 i)⟫_ℂ).re : ℝ) : ℂ) := by
  change Complex.ofReal (trialEnergyBilinear hw hC (z 0) (z 1)) = _
  congr 1

/-- On equal inputs the real form is the original frequency-weighted
quadratic energy in the Cartesian L² measure. -/
theorem trialWeightedEnergyTerm_diagonal {w : Space3 → ℝ} {C : ℝ}
    (hw : Measurable w) (hC : ∀ k, |w k| ≤ C) (v : TrialColumnSpace) :
    (trialWeightedEnergyTerm hw hC).form (fun _ => v) =
      ((∑ i : Component, ∫ k, w k * ‖v i k‖^2) : ℝ) := by
  let M := waveL2Multiplier (Complex.continuous_ofReal.measurable.comp hw)
    (fun k => (Complex.norm_real (w k)).trans_le (hC k))
  have h := trialWeightedEnergyTerm_apply hw hC (fun (_ : Fin 2) => v)
  refine h.trans (congrArg Complex.ofReal ?_)
  change (∑ i : Component, (⟪v i, M (v i)⟫_ℂ).re) =
    (∑ i : Component, ∫ k, w k * ‖v i k‖^2)
  apply Finset.sum_congr rfl
  intro i _
  rw [L2.inner_def]
  have hi : (∫ k : Space3, ⟪v i k, M (v i) k⟫_ℂ).re =
      ∫ k : Space3, (⟪v i k, M (v i) k⟫_ℂ).re :=
    (integral_re (L2.integrable_inner (𝕜 := ℂ) (v i) (M (v i)))).symm
  rw [hi]
  apply integral_congr_ae
  filter_upwards [waveL2Multiplier_ae (Complex.continuous_ofReal.measurable.comp hw)
    (fun k => (Complex.norm_real (w k)).trans_le (hC k)) (v i)] with k hk
  change M (v i) k = _ at hk
  rw [hk]
  change (⟪v i k, (w k : ℂ) • v i k⟫_ℂ).re = _
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

variable {c : Constants} (x : Realized c) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
variable {a : ℝ} (ha : 0 < a) {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r)

/-- Quantize the localized energy pair with its own polynomial, the same
count window and the two physical free-energy cuts. -/
def trialStagePhysicalEnergyPair (L : ℝ) (hL : 0 < L) {w : Space3 → ℝ}
    {C : ℝ} (hw : Measurable w) (hC : ∀ k, |w k| ≤ C) : Op x.H :=
  trialStagePhysicalTaylorWick x F j hj ha hq hr L hL 0 [trialWeightedEnergyTerm hw hC]

/-- The unweighted (e^2) and weighted (e e_\nu) terms use the actual
stage-localized (L^2) columns, with unit-frequency `omega` for the reserve. -/
def trialStagePhysicalReservePair (L : ℝ) (hL : 0 < L)
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ (j : ℝ)^18) : Op x.H :=
  trialStagePhysicalEnergyPair x F j hj ha hq hr L hL
    ((trialReserveWeight_measurable j b).comp (by unfold omega; fun_prop))
    (fun k => abs_of_nonneg (trialReserveWeight_bound hj hb hb' (omega c 1 k)).1 ▸
      (trialReserveWeight_bound hj hb hb' (omega c 1 k)).2)

/-- Both insertion rows are self-adjoint, conserve every measurable
spatial-charge cut, and have zero limits at both free ends. -/
theorem trialStagePhysicalEnergyPair_spec (L : ℝ) (hL : 0 < L) {w : Space3 → ℝ} {C : ℝ}
    (hw : Measurable w) (hC : ∀ k, |w k| ≤ C) (ϑ : Canonical.LogMass.Cutoff) :
    let T := trialStagePhysicalEnergyPair x F j hj ha hq hr L hL hw hC
    IsSelfAdjoint T ∧
      (∀ B : Set Space3, MeasurableSet B → Commute T (x.F.charge.P (Prod.snd ⁻¹' B))) ∧
      decaysOnFree x T :=
  trialStagePhysicalTaylorWick_spec x F j hj ha hq hr L hL 0 [trialWeightedEnergyTerm hw hC] ϑ

end QG.Scalar.Scattering
