import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedWickChart
import QG.Scalar.Scattering.Collision.Angular.SubleadingInjection

/-! The physical zero-spectator row bound for the scalar angular injection. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private appendSpins_zero from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedWickChart
open private occupationFibreMeasure_finite from QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorMeasure
open private subleadingPair_measurePreserving from QG.Scalar.Scattering.Collision.Angular.SubleadingRest
open private symmetrizeAngularLp symmetrizeAngularLp_ae from QG.Scalar.Scattering.Collision.Angular.SubleadingInjection

attribute [local instance] occupationFibreMeasure_finite

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem subleadingEvenL1 (u : Lp ℂ 2 phaseTwo) :
    (∫⁻ a, ‖subleadingEven u a‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal (∫ a, ‖u a‖ ∂phaseTwo) := by
  have he : Integrable (subleadingEven u) phaseTwo :=
    ((Lp.memLp (symmetrizeAngularLp u)).integrable (by norm_num)).congr (symmetrizeAngularLp_ae u)
  calc
    _ = ENNReal.ofReal (∫ a, ‖subleadingEven u a‖ ∂phaseTwo) := by
      simpa only [ofReal_norm] using
        (ofReal_integral_eq_lintegral_ofReal he.norm
          (Eventually.of_forall fun a => norm_nonneg (subleadingEven u a))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (subleadingEven_integral_norm_le u)

private theorem subleadingIncomingL1 (P : futureCone) (u : Lp ℂ 2 phaseTwo) (i : Spins 2) :
    (∫⁻ p, ‖fixedTotalOccupationWave
        (fixedTotalOccupationSumUnitary P P.property (subleadingInjection u) 0) p i‖ₑ
      ∂occupationFibreMeasure 0 P) ≤ ENNReal.ofReal (∫ a, ‖u a‖ ∂phaseTwo) := by
  let w := fixedTotalOccupationSumUnitary P P.property (subleadingInjection u) 0
  let f (p : Shell 2) := ‖fixedTotalOccupationWave w p i‖ₑ
  have hf : Measurable f := (measurable_fixedTotalOccupationWave w i).enorm
  have hmap := subleadingPair_measurePreserving P P.property
  have hbound : ∀ᵐ a ∂phaseTwo, f (boostedRestPair P a) ≤ ‖subleadingEven u a‖ₑ :=
    (ae_subleadingInjection_physicalWave u P P.property).mono fun a ha => by
      have hai : fixedTotalOccupationWave w (boostedRestPair P a) i =
          if allScalar i then subleadingEven u a else 0 := ha i
      dsimp only [f]
      by_cases hi : allScalar i
      · rw [hai, ite_eq_left hi]
      · rw [hai, ite_eq_right hi, enorm_zero]
        exact zero_le
  exact (hmap.lintegral_comp hf).symm.trans_le ((lintegral_mono_ae hbound).trans (subleadingEvenL1 u))

private theorem subleadingOutgoingL2 (P : futureCone) (n : ℕ) (v : FixedTotalOccupationSum P P.property)
    (j : Spins (2+n)) :
    (∫⁻ q, ‖fixedTotalOccupationWave (v n) q j‖ₑ ^ 2 ∂occupationFibreMeasure n P) ≤
      ENNReal.ofReal (‖v n‖ ^ 2) := by
  calc
    _ ≤ ∫⁻ q, mixedFibreDensity (fixedTotalOccupationWave (v n)) q ∂occupationFibreMeasure n P :=
      lintegral_mono fun q => Finset.single_le_sum
        (f := fun k => ‖fixedTotalOccupationWave (v n) q k‖ₑ ^ (2 : ℕ))
        (fun _ _ => zero_le) (Finset.mem_univ j)
    _ = _ := fixedTotalOccupationWave_norm (v n)

private theorem subleadingRowHalfPower {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (x^2) ^ (1/2 : ℝ) = ENNReal.ofReal x := by
  rw [ENNReal.ofReal_pow hx, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- An outgoing row in L² pairs with the outgoing occupation wave and the
incoming scalar injection with its angular L¹ norm. -/
theorem subleadingLiftedRows (M : BlockLaw) (P : futureCone) (n : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ (i : Spins 2) (j : Spins (2+n)),
      Measurable (fun z : Shell 2 × Shell (2+n) => M 2 (2+n) z.1 z.2 i j))
    (hrow : ∀ (i : Spins 2) (j : Spins (2+n)), ∀ᵐ p ∂occupationFibreMeasure 0 P,
      (∫⁻ q, ‖M 2 (2+n) p q i j‖ₑ ^ 2 ∂occupationFibreMeasure n P) ≤ ENNReal.ofReal (B^2))
    (u : Lp ℂ 2 phaseTwo) (v : FixedTotalOccupationSum P P.property) :
    ‖fixedTotalLifted M P 0 n 0
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P P.property (subleadingInjection u)))
      (fixedTotalOccupationSumWave v)‖ ≤
      (Fintype.card (Spins 2) : ℝ) * (Fintype.card (Spins (2+n)) * B) *
        (∫ a, ‖u a‖ ∂phaseTwo) * ‖v n‖ := by
  let w := fixedTotalOccupationSumUnitary P P.property (subleadingInjection u)
  let U := fixedTotalOccupationWave (w 0)
  let V := fixedTotalOccupationWave (v n)
  let μ := occupationFibreMeasure 0 P
  let ν := occupationFibreMeasure n P
  let A := ∫ a, ‖u a‖ ∂phaseTwo
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  let F (i : Spins 2) (j : Spins (2+n)) (z : Shell 2 × Shell (2+n)) :=
    conj (V z.2 j) * M 2 (2+n) z.1 z.2 i j * U z.1 i
  have hU (i : Spins 2) : Measurable (fun p => U p i) :=
    measurable_fixedTotalOccupationWave (w 0) i
  have hV (j : Spins (2+n)) : Measurable (fun q => V q j) :=
    measurable_fixedTotalOccupationWave (v n) j
  have hF (i j) : Measurable (F i j) :=
    ((Complex.continuous_conj.measurable.comp ((hV j).comp measurable_snd)).mul
      (hm i j)).mul ((hU i).comp measurable_fst)
  have hM (i j) (p : Shell 2) : Measurable (fun q => M 2 (2+n) p q i j) :=
    (hm i j).comp (measurable_const.prodMk measurable_id)
  let C := ENNReal.ofReal B * ENNReal.ofReal ‖v n‖
  have hinner (i j) : ∀ᵐ p ∂μ,
      (∫⁻ q, ‖M 2 (2+n) p q i j‖ₑ * ‖V q j‖ₑ ∂ν) ≤ C := by
    have h2 : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
    filter_upwards [hrow i j] with p hp
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq ν h2 (hM i j p).enorm.aemeasurable
      (hV j).enorm.aemeasurable).trans ?_
    simp only [ENNReal.rpow_two]
    calc
      _ ≤ ENNReal.ofReal (B^2) ^ (1/2 : ℝ) * ENNReal.ofReal (‖v n‖^2) ^ (1/2 : ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hp (by norm_num))
          (ENNReal.rpow_le_rpow (subleadingOutgoingL2 P n v j) (by norm_num))
      _ = C := by rw [subleadingRowHalfPower hB, subleadingRowHalfPower (norm_nonneg _)]
  have hpair (i j) : ‖∫ z, F i j z ∂(μ.prod ν)‖ ≤ B * A * ‖v n‖ := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [lintegral_prod _ (hF i j).enorm.aemeasurable]
    calc
      _ ≤ ∫⁻ p, C * ‖U p i‖ₑ ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hinner i j] with p hp
        have hnorm (q : Shell (2+n)) : ‖F i j (p, q)‖ₑ =
            (‖M 2 (2+n) p q i j‖ₑ * ‖V q j‖ₑ) * ‖U p i‖ₑ := by
          simp only [F, enorm_mul, RCLike.enorm_conj]
          rw [mul_comm ‖V q j‖ₑ]
        simp only [hnorm]
        have hprod : Measurable (fun q => ‖M 2 (2+n) p q i j‖ₑ * ‖V q j‖ₑ) :=
          (hM i j p).enorm.mul (hV j).enorm
        exact (lintegral_mul_const (‖U p i‖ₑ) hprod).trans_le (mul_le_mul' hp le_rfl)
      _ ≤ C * ENNReal.ofReal A := by
        rw [lintegral_const_mul _ (hU i).enorm]
        exact mul_le_mul' le_rfl (subleadingIncomingL1 P u i)
      _ = ENNReal.ofReal (B * A * ‖v n‖) := by
        rw [ENNReal.ofReal_mul (mul_nonneg hB hA), ENNReal.ofReal_mul hB]
        dsimp only [C]
        ac_rfl
  have hLift : fixedTotalLifted M P 0 n 0 (fixedTotalOccupationSumWave w) (fixedTotalOccupationSumWave v) =
      ∑ i, ∑ j, ∫ z, F i j z ∂(μ.prod ν) := by
    have hFac : (Real.sqrt ((2 + (0 + 0)).factorial * (2+(n+0)).factorial : ℝ) /
        ((0 : ℕ).factorial * Real.sqrt ((2+0).factorial * (2+n).factorial : ℝ))) = 1 := by
      simp only [Nat.add_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
      exact div_self (Real.sqrt_ne_zero'.mpr (by positivity))
    unfold fixedTotalLifted
    rw [hFac, Complex.ofReal_one, one_mul]
    simp only [fixedTotalEntry, appendSpins_zero, F, μ, ν, U, V, fixedTotalOccupationSumWave,
      spectatorActiveShell, fixedTotalSpectatorMeasure, Nat.add_zero, Fintype.sum_unique]
    rfl
  change ‖fixedTotalLifted M P 0 n 0 (fixedTotalOccupationSumWave w) (fixedTotalOccupationSumWave v)‖ ≤ _
  rw [hLift]
  calc
    _ ≤ ∑ _i : Spins 2, ∑ _j : Spins (2+n), B * A * ‖v n‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hpair i j))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change _ = (Fintype.card (Spins 2) : ℝ) * (Fintype.card (Spins (2+n)) * B) * A * ‖v n‖
      ring

end QG.Scalar.Scattering
