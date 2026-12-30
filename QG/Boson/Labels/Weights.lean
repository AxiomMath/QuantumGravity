import QG.Boson.Labels.Fourier
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section
open MeasureTheory
open scoped SchwartzMap
namespace QG.Boson.Labels
open ScalarModel

/-- The momentum multiplier appearing on the configuration slice. -/
def positionWeight (k : Space3) : ℝ := Real.sqrt ‖k‖

/-- The momentum multiplier appearing on the momentum slice. -/
def momentumWeight (k : Space3) : ℝ := (positionWeight k)⁻¹

theorem measurable_positionWeight : Measurable positionWeight := by
  unfold positionWeight
  fun_prop

theorem measurable_momentumWeight : Measurable momentumWeight :=
  measurable_positionWeight.inv

def radialBound (k : Space3) : ℝ :=
  if ‖k‖ < 1 then momentumWeight k else 1 + ‖k‖

theorem positionWeight_le_radialBound (k : Space3) :
    |positionWeight k| ≤ radialBound k := by
  have hw : 0 ≤ positionWeight k := Real.sqrt_nonneg _
  rw [abs_of_nonneg hw]
  by_cases hk : ‖k‖ < 1
  · rw [radialBound, ite_eq_left hk]
    by_cases hzero : k = 0
    · simp [hzero, momentumWeight, positionWeight]
    · simp only [momentumWeight, positionWeight]
      have hpos : 0 < Real.sqrt ‖k‖ := Real.sqrt_pos.2 (norm_pos_iff.2 hzero)
      rw [← one_div, le_div_iff₀ hpos, ← sq, Real.sq_sqrt (norm_nonneg k)]
      exact hk.le
  · rw [radialBound, ite_eq_right hk]
    have hs : 1 ≤ ‖k‖ := le_of_not_gt hk
    exact (Real.sqrt_le_self_iff.2 (Or.inr hs)).trans (by linarith)

theorem momentumWeight_le_radialBound (k : Space3) :
    |momentumWeight k| ≤ radialBound k := by
  have hw : 0 ≤ momentumWeight k := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [abs_of_nonneg hw]
  by_cases hk : ‖k‖ < 1
  · simp [radialBound, hk]
  · rw [radialBound, ite_eq_right hk]
    have h : 1 ≤ Real.sqrt ‖k‖ := by
      simpa using Real.sqrt_le_sqrt (le_of_not_gt hk)
    exact (inv_le_one_of_one_le₀ h).trans (by linarith [norm_nonneg k])

private def decayBound (k : Space3) : ℝ :=
  if ‖k‖ < 1 then momentumWeight k else ((1 + ‖k‖) ^ 2)⁻¹

private theorem decayBound_nonneg (k : Space3) : 0 ≤ decayBound k := by
  unfold decayBound momentumWeight positionWeight
  split <;> positivity

private theorem measurable_decayBound : Measurable decayBound := by
  unfold decayBound
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
    measurable_momentumWeight (by fun_prop)

private theorem decayBound_memLp : MemLp decayBound 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm measurable_decayBound.aestronglyMeasurable).2
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (decayBound_nonneg _)]
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : Space3) 1), integrableOn_union]
  constructor
  · have hlocal : IntegrableOn (fun k : Space3 => ‖k‖⁻¹) (Metric.ball 0 1) volume :=
      integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by norm_num)
        (Filter.Eventually.of_forall fun k => by simp [Real.rpow_neg_one])
        (by fun_prop)
    refine hlocal.congr_fun (fun k hk => ?_) measurableSet_ball
    simp only [Metric.mem_ball, dist_zero_right] at hk
    simp [decayBound, hk, momentumWeight, positionWeight, inv_pow, Real.sq_sqrt]
  · have htail : Integrable (fun k : Space3 => (1 + ‖k‖) ^ (-(4 : ℝ))) volume :=
      integrable_one_add_norm (μ := volume) (by norm_num)
    refine htail.integrableOn.congr_fun (fun k hk => ?_) measurableSet_ball.compl
    have hk' : ¬ ‖k‖ < 1 := fun h => hk (by simpa only [Metric.mem_ball, dist_zero_right] using h)
    simp only [decayBound, ite_eq_right hk', inv_pow, ← pow_mul, Nat.reduceMul,
      Real.rpow_neg (by positivity : 0 ≤ 1 + ‖k‖), Real.rpow_ofNat]

private def decaySeminorm : Seminorm ℝ 𝓢(Space3, ℂ) :=
  (Finset.Iic (3, 0)).sup (schwartzSeminormFamily ℝ Space3 ℂ)

private theorem weighted_norm_bound {w : Space3 → ℝ} (hw : ∀ k, |w k| ≤ radialBound k)
    (f : 𝓢(Space3, ℂ)) (k : Space3) :
    ‖(w k : ℂ) * f k‖ ≤ (8 * decaySeminorm f) * decayBound k := by
  have hseminorm {d : ℕ} (hd : d ≤ 3) :
      (1 + ‖k‖) ^ d * ‖f k‖ ≤ 8 * decaySeminorm f := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (3, 0)) hd (n := 0) le_rfl f k
    change (1 + ‖k‖) ^ d * ‖iteratedFDeriv ℝ 0 f k‖ ≤ (2 : ℝ) ^ 3 * decaySeminorm f at h
    simpa only [norm_iteratedFDeriv_zero, show (2 : ℝ) ^ 3 = 8 by norm_num] using h
  rw [norm_mul, Complex.norm_real]
  apply (mul_le_mul_of_nonneg_right (hw k) (norm_nonneg _)).trans
  by_cases hk : ‖k‖ < 1
  · simp only [radialBound, decayBound, ite_eq_left hk, mul_comm (momentumWeight k)]
    exact mul_le_mul_of_nonneg_right (by simpa using hseminorm (d := 0) (by decide))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  · simp only [radialBound, decayBound, ite_eq_right hk]
    have hp : 0 < (1 + ‖k‖) ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hp]
    convert hseminorm (d := 3) le_rfl using 1
    ring

private theorem weighted_memLp {w : Space3 → ℝ} (hm : Measurable w)
    (hw : ∀ k, |w k| ≤ radialBound k) (f : 𝓢(Space3, ℂ)) :
    MemLp (fun k => (w k : ℂ) * f k) 2 volume := by
  apply (decayBound_memLp.const_mul (8 * decaySeminorm f)).mono (by fun_prop)
  exact Filter.Eventually.of_forall fun k => by
    have hn : 0 ≤ (8 * decaySeminorm f) * decayBound k :=
      mul_nonneg (by positivity) (decayBound_nonneg k)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using weighted_norm_bound hw f k

abbrev MomentumLp := Lp ℂ 2 (volume : Measure Space3)

private def weightedToLp {w : Space3 → ℝ} (hm : Measurable w)
    (hw : ∀ k, |w k| ≤ radialBound k) (f : 𝓢(Space3, ℂ)) : MomentumLp :=
  (weighted_memLp hm hw f).toLp _

private theorem weightedToLp_coe {w : Space3 → ℝ} (hm : Measurable w)
    (hw : ∀ k, |w k| ≤ radialBound k) (f : 𝓢(Space3, ℂ)) :
    (weightedToLp hm hw f : Space3 → ℂ) =ᵐ[volume] fun k => (w k : ℂ) * f k :=
  (weighted_memLp hm hw f).coeFn_toLp

private def weightedToLpCLM {w : Space3 → ℝ} (hm : Measurable w)
    (hw : ∀ k, |w k| ≤ radialBound k) : 𝓢(Space3, ℂ) →L[ℝ] MomentumLp := by
  refine SchwartzMap.mkCLMtoNormedSpace (weightedToLp hm hw) ?_ ?_ ?_
  · intro f g
    apply Lp.ext
    filter_upwards [weightedToLp_coe hm hw (f + g), weightedToLp_coe hm hw f,
      weightedToLp_coe hm hw g, Lp.coeFn_add (weightedToLp hm hw f) (weightedToLp hm hw g)]
      with k hfg hf hg hsum
    rw [hfg, hsum]
    simp [hf, hg, mul_add]
  · intro r f
    apply Lp.ext
    filter_upwards [weightedToLp_coe hm hw (r • f), weightedToLp_coe hm hw f,
      Lp.coeFn_smul r (weightedToLp hm hw f)] with k hrf hf hs
    rw [hrf, RingHom.id_apply, hs]
    simp [hf, Complex.real_smul, mul_left_comm]
  · let G := decayBound_memLp.toLp decayBound
    refine ⟨Finset.Iic (3, 0), 8 * ‖G‖, by positivity, fun f => ?_⟩
    change ‖weightedToLp hm hw f‖ ≤ (8 * ‖G‖) * decaySeminorm f
    let C := 8 * decaySeminorm f
    have hc : 0 ≤ C := by unfold C; positivity
    calc
      _ ≤ ‖C • G‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [weightedToLp_coe hm hw f, Lp.coeFn_smul C G,
          decayBound_memLp.coeFn_toLp] with k hf hc' hG
        rw [hf, hc', Pi.smul_apply, show G k = decayBound k from hG, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hc, Real.norm_eq_abs, abs_of_nonneg (decayBound_nonneg k)]
        exact weighted_norm_bound hw f k
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]; unfold C; ring

def positionToLp : 𝓢(Space3, ℂ) →L[ℝ] MomentumLp :=
  weightedToLpCLM measurable_positionWeight positionWeight_le_radialBound

def momentumToLp : 𝓢(Space3, ℂ) →L[ℝ] MomentumLp :=
  weightedToLpCLM measurable_momentumWeight momentumWeight_le_radialBound

theorem positionToLp_coe (f : 𝓢(Space3, ℂ)) :
    (positionToLp f : Space3 → ℂ) =ᵐ[volume] fun k => (positionWeight k : ℂ) * f k :=
  weightedToLp_coe measurable_positionWeight positionWeight_le_radialBound f

theorem momentumToLp_coe (f : 𝓢(Space3, ℂ)) :
    (momentumToLp f : Space3 → ℂ) =ᵐ[volume] fun k => (momentumWeight k : ℂ) * f k :=
  weightedToLp_coe measurable_momentumWeight momentumWeight_le_radialBound f

end QG.Boson.Labels
