import QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonAnnular

/-! Real one-body test modes for the original joint number and momentum weight. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Recognition QG.Scalar.Fields
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open private weightAmp_of_ae_ball weighted_configuration_even pair_move_weight
  from QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval
open private closing_weighted_amplitude from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonAnnular
open private whiteVal from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteGraph

/-- The one-body multiplier of the joint occupation and momentum operator. -/
def areaWickJointLeg (k : Space3) : ℝ := 1 * ‖k‖ + 1

/-- The weighted white mode, with the square root on one particle. -/
def areaWickJointMode (b : WhiteBasis) (i : ℕ) : Amp :=
  weightAmp (fun k => Real.sqrt (areaWickJointLeg k)) (configuration (b i))

theorem areaWick_jointMode_shift_zero (b : WhiteBasis) (i : ℕ)
    (hf : Amplitude (areaWickJointMode b i)) : shift (areaWickJointMode b i) = 0 :=
  (shift_config_iff hf).mpr (weighted_configuration_even (b i)
    (fun k => by simp [areaWickJointLeg]) hf)

theorem areaWick_exists_joint_modes :
    ∃ b : WhiteBasis, ∀ i, Amplitude (areaWickJointMode b i) ∧
      Amplitude (weightAmp (labelWeight 1) (areaWickJointMode b i)) := by
  obtain ⟨b, band, hb⟩ := exists_dyadicWhiteBasis
  refine ⟨b, fun i => ?_⟩
  let r : ℝ := (2 : ℝ) ^ (band i)
  let R : ℝ := (2 : ℝ) ^ (band i + 1)
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hR : 0 ≤ R := (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le
  have hs : ∀ᵐ p ∂volume, ¬(r ≤ ‖p‖ ∧ ‖p‖ ≤ R) → configuration (b i) p = 0 := by
    filter_upwards [hb i] with p hp hOutside
    have hz : whiteVal (b i) p = 0 := hp fun hm => hOutside ⟨hm.1, hm.2.le⟩
    funext j
    simp [configuration, undoScalar, frameRep, hz]
  have hf : Amplitude (areaWickJointMode b i) :=
    weightAmp_of_ae_ball (config_valid (b i))
      (hs.mono fun _ hp hk => hp fun h => hk.not_ge h.2)
      (by dsimp [areaWickJointLeg]; fun_prop) (Real.sqrt_nonneg (R + 1))
      (fun k hk => by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        apply Real.sqrt_le_sqrt
        simp only [areaWickJointLeg, one_mul]
        linarith)
  refine ⟨hf, (closing_weighted_amplitude hf (LabelBounds.measurable_labelWeight 1)
    (show 0 ≤ (1+R) * (1+r^(-3/4 : ℝ)) by positivity) ?_).1⟩
  filter_upwards [hs] with k hk hne
  have h : r ≤ ‖k‖ ∧ ‖k‖ ≤ R := by
    by_contra h
    exact hne (by simp [areaWickJointMode, weightAmp, hk h])
  rw [abs_of_nonneg (by unfold labelWeight; positivity)]
  simp only [labelWeight, pow_one]
  have hp : ‖k‖ ^ (-3/4 : ℝ) ≤ r ^ (-3/4 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hr h.1 (by norm_num)
  exact mul_le_mul (add_le_add_right h.2 1) (add_le_add_right hp 1)
    (by positivity) (by positivity)

private theorem areaWick_joint_core_weights {u : realFrameSpace} {z : Label}
    (hz : BoundedLabel 1 z) (hu : configuration u =ᵐ[volume] amplitude 1 z) :
    Amplitude (weightAmp (fun k => Real.sqrt (areaWickJointLeg k)) (configuration u)) ∧
    Amplitude (weightAmp areaWickJointLeg (configuration u)) := by
  obtain ⟨_, R, hR⟩ := hz
  let M := |R| + 1
  have hSupp := hu.mono fun k hk hp => hk.trans (hR k hp)
  refine ⟨weightAmp_of_ae_ball (config_valid u) hSupp
    (by unfold areaWickJointLeg; fun_prop) (Real.sqrt_nonneg M) (fun k hk => ?_),
    weightAmp_of_ae_ball (config_valid u) hSupp
      (by unfold areaWickJointLeg; fun_prop) (show 0 ≤ M by dsimp [M]; positivity) (fun k hk => ?_)⟩
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    simp only [areaWickJointLeg, one_mul, M]
    have := hk.trans (le_abs_self R)
    linarith
  · rw [show areaWickJointLeg k = ‖k‖ + 1 by simp [areaWickJointLeg],
      abs_of_nonneg (by positivity : 0 ≤ ‖k‖ + 1)]
    change ‖k‖ + 1 ≤ |R| + 1
    have := hk.trans (le_abs_self R)
    linarith

theorem areaWick_joint_modes_parseval (b : WhiteBasis) (u v : realFrameSpace)
    (hu : Amplitude (weightAmp (fun k => Real.sqrt (areaWickJointLeg k)) (configuration u)))
    (hv : Amplitude (weightAmp (fun k => Real.sqrt (areaWickJointLeg k)) (configuration v))) :
    HasSum (fun i => conj (pairAmp (areaWickJointMode b i) (configuration u)) *
      pairAmp (areaWickJointMode b i) (configuration v))
      (pairAmp (configuration u) (weightAmp areaWickJointLeg (configuration v))) := by
  let w (k : Space3) := Real.sqrt (areaWickJointLeg k)
  have hw (k : Space3) : w (-k) = w k := by simp [w, areaWickJointLeg]
  obtain ⟨a, ha⟩ := weighted_configuration_even u hw hu
  obtain ⟨d, hd⟩ := weighted_configuration_even v hw hv
  have he₁ (i : ℕ) : pairAmp (areaWickJointMode b i) (configuration u) =
      (⟪b i, a⟫_ℝ : ℂ) := by
    rw [areaWickJointMode, pair_move_weight, ← realFrame_pair_congr EventuallyEq.rfl ha, config_pair]
  have he₂ (i : ℕ) : pairAmp (areaWickJointMode b i) (configuration v) =
      (⟪b i, d⟫_ℝ : ℂ) := by
    rw [areaWickJointMode, pair_move_weight, ← realFrame_pair_congr EventuallyEq.rfl hd, config_pair]
  have he₀ : (⟪a, d⟫_ℝ : ℂ) =
      pairAmp (configuration u) (weightAmp areaWickJointLeg (configuration v)) := by
    rw [← config_pair, realFrame_pair_congr ha hd, pair_move_weight]
    congr 1
    funext k i
    have hk : 0 ≤ areaWickJointLeg k := by unfold areaWickJointLeg; positivity
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
      w, Real.mul_self_sqrt hk]
  rw [← he₀]
  apply (Complex.hasSum_ofReal.mpr (b.hasSum_inner_mul_inner a d)).congr_fun
  intro i
  rw [he₁ i, he₂ i, Complex.conj_ofReal, ← Complex.ofReal_mul, real_inner_comm (b i) a]

end QG.Scalar.Laboratory
