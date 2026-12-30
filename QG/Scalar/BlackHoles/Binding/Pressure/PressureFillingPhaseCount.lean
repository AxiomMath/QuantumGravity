import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSpectrum
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingHalfVolume
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylSharpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The sharp one-sided phase count at the physical threshold 1/2. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped ENNReal Topology

namespace QG.Scalar.Binding.PressureFillingPhaseCount

open PressureFillingHalfVolume (phaseMeasure phaseBox fillingTT_trace_coefficient_tendsto_reciprocal)
open PressureFillingWeylHilbert (ComponentSpace FillingOperators fillingOperators_exists)
open PressureFillingWeylSharpNorm (fillingTT_sandwich_gram_norm)
open PressureFillingWeylTraceRemainder (fillingTT_trace_coefficient)
open PressureFillingSpectrum (fillingTT_threshold_retained)

private theorem threeBall_volume {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball (0 : Space3) r) : ℝ≥0∞).toReal = 4 * Real.pi * r ^ 3 / 3 := by
  rw [EuclideanSpace.volume_ball (Fin 3)]
  simp only [Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  have hGamma : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    ring
  rw [hGamma, ENNReal.toReal_ofReal (by positivity)]
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos_of_pos Real.pi_pos
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le]

/-- The coefficient for one signed family, computed with the Cartesian product Lebesgue
measure on the original ball and strict annulus. -/
theorem phaseBox_coefficient {b α β : ℝ} (hb : 0 ≤ b) (hα : 0 ≤ α) (hαβ : α < β) :
    3 / (2 * Real.pi) ^ 3 * ((phaseMeasure (phaseBox b α β)).toReal / 2) =
      b ^ 3 * (β ^ 3 - α ^ 3) / (3 * Real.pi) := by
  have hβ : 0 ≤ β := hα.trans hαβ.le
  let U := Metric.ball (0 : Space3) β
  let V := Metric.closedBall (0 : Space3) α
  have hVU : V ⊆ U := fun _ hk => Metric.mem_ball.mpr
    (Metric.mem_closedBall.mp hk |>.trans_lt hαβ)
  have hUV : volume (U \ V) + volume V = (volume U : ℝ≥0∞) := by
    simpa only [inter_eq_right.mpr hVU] using
      (measure_sdiff_add_inter (μ := (volume : Measure Space3)) U
        (show MeasurableSet V from Metric.isClosed_closedBall.measurableSet))
  have hUfin : volume U ≠ ∞ := measure_ball_lt_top.ne
  have hVfin : volume V ≠ ∞ := (lt_of_le_of_lt (measure_mono hVU) hUfin.lt_top).ne
  have hDfin : volume (U \ V) ≠ ∞ := (lt_of_le_of_lt
    (measure_mono Set.sdiff_subset) hUfin.lt_top).ne
  have hAnn := congrArg ENNReal.toReal hUV
  rw [ENNReal.toReal_add hDfin hVfin] at hAnn
  have hU : (volume U : ℝ≥0∞).toReal = 4 * Real.pi * β ^ 3 / 3 := threeBall_volume hβ
  have hV : (volume V : ℝ≥0∞).toReal = 4 * Real.pi * α ^ 3 / 3 := by
    dsimp only [V]
    rw [Measure.addHaar_closedBall_eq_addHaar_ball]
    exact threeBall_volume hα
  rw [hU, hV] at hAnn
  have hBox : phaseBox b α β = Metric.ball (0 : Space3) b ×ˢ (U \ V) := by
    ext q
    simp only [phaseBox, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_sdiff, Metric.mem_ball,
      Metric.mem_closedBall, dist_zero_right, not_le, U, V]
    tauto
  rw [hBox, Measure.prod_prod, ENNReal.toReal_mul, threeBall_volume hb,
    show (volume (U \ V) : ℝ≥0∞).toReal = 4 * Real.pi * β ^ 3 / 3 - 4 * Real.pi * α ^ 3 / 3 by
      linarith only [hAnn]]
  field_simp [Real.pi_ne_zero]
  ring

private def collar (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem collar_pos (n : ℕ) : 0 < collar n := by unfold collar; positivity

private theorem collar_tendsto_zero : Tendsto collar atTop (𝓝 (0 : ℝ)) := by
  change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ))
  simpa only [one_div, Pi.inv_def] using
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop

set_option maxHeartbeats 2400000 in
/-- After fixing the allowed fractional loss, choose the collars once.
At every sufficiently large scale the exact scalar-plus-TT filling Gram
has a retained subspace of the asserted size and an inverse costing at
most two on it. This is the positive half, before assembling the two
conjugate lists. -/
theorem fillingTT_phase_retention {b α β αGate βGate d ξ : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hαβ : α < β)
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d)
    (hl : d < α ^ 2 - αGate ^ 2) (hu : d < βGate ^ 2 - β ^ 2) (hξ : 0 < ξ) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ∀ᶠ K : ℝ in atTop,
      (Nonempty (FillingOperators b α β δ ε αGate βGate d K)) ∧
      ∀ F : FillingOperators b α β δ ε αGate βGate d K,
        let A := F.sandwich.adjoint.comp F.sandwich
        ∃ (E : Submodule ℂ (ComponentSpace Component)) (_ : FiniteDimensional ℂ E),
          (1 - ξ) * (b ^ 3 * (β ^ 3 - α ^ 3) / (3 * Real.pi)) * K ^ 3 ≤
            (Module.finrank ℂ E : ℝ) ∧
          ∃ D : E ≃L[ℂ] E, (∀ x, (D x : ComponentSpace Component) = A x) ∧
            ‖D.symm.toContinuousLinearMap‖ ≤ 2 := by
  let U := b ^ 3 * (β ^ 3 - α ^ 3) / (3 * Real.pi)
  have hβ : 0 ≤ β := hα.le.trans hαβ.le
  have hU : 0 < U := div_pos (mul_pos (pow_pos hb 3) (sub_pos.mpr
    (pow_lt_pow_left₀ hαβ hα.le (by norm_num)))) (by positivity)
  let V₁ (n : ℕ) := fillingTT_trace_coefficient b α β (collar n) (collar n) 0
  let V₂ (n : ℕ) := fillingTT_trace_coefficient b α β (collar n) (collar n) 1
  let M (n : ℕ) : ℝ := 1 + collar n
  let D (n : ℕ) : ℝ := M n * (M n - 1 / 2)
  let L (n : ℕ) : ℝ := (V₂ n - V₁ n / 2) / D n
  have hv₁ : Tendsto V₁ atTop (𝓝 U) := by
    simpa only [V₁, collar, U, phaseBox_coefficient hb.le hα.le hαβ] using
      fillingTT_trace_coefficient_tendsto_reciprocal hb hα hαβ 0
  have hv₂ : Tendsto V₂ atTop (𝓝 U) := by
    simpa only [V₂, collar, U, phaseBox_coefficient hb.le hα.le hαβ] using
      fillingTT_trace_coefficient_tendsto_reciprocal hb hα hαβ 1
  have hm : Tendsto M atTop (𝓝 (1 : ℝ)) := by
    simpa only [M, add_zero] using tendsto_const_nhds.add collar_tendsto_zero
  have hdLim : Tendsto D atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa only [D, one_mul, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      hm.mul (hm.sub_const (1 / 2 : ℝ))
  have hL : Tendsto L atTop (𝓝 U) := by
    simpa only [L, Pi.div_def, show (U - U / 2) / (1 / 2) = U by ring] using
      (hv₂.sub (hv₁.div_const 2)).div hdLim (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hGoal : (1 - ξ) * U < U := by linarith only [mul_pos hξ hU]
  obtain ⟨n, hn⟩ := (hL.eventually (eventually_gt_nhds hGoal)).exists
  have hcol := collar_pos n
  have hM : (1 / 2 : ℝ) < M n := by dsimp [M]; linarith
  have hD : 0 < D n := mul_pos ((by norm_num : (0 : ℝ) < 1 / 2).trans hM) (sub_pos.mpr hM)
  let η := collar n / 2
  have hη : 0 < η := half_pos hcol
  obtain ⟨Cs, hCs, hSharp⟩ := fillingTT_sandwich_gram_norm (α := α) (δ := collar n)
    hb.le hβ hcol hαGate hβGate hd hη
  obtain ⟨C₁, hC₁, C₂, hC₂, hRetain⟩ := fillingTT_threshold_retained (δ := collar n)
    hb.le hα hβ hcol hαGate hβGate hd hl hu
  let loss := (C₂ + C₁ / 2) / D n
  have hGap : 0 < L n - (1 - ξ) * U := sub_pos.mpr hn
  refine ⟨collar n, collar n, hcol, hcol, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Cs / η),
    eventually_ge_atTop (loss / (L n - (1 - ξ) * U))] with K hK hKN hKL
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  refine ⟨fillingOperators_exists hb.le hα hβ hcol hαGate hβGate hd hK₀, ?_⟩
  intro F A
  have hN : ‖A‖ ≤ M n := by
    have hErr : Cs / K ≤ η := (div_le_iff₀ hK₀).mpr
      (by simpa only [mul_comm η] using (div_le_iff₀ hη).mp hKN)
    exact (hSharp K hK₀ F).trans (by dsimp [M, η] at *; linarith only [hErr])
  obtain ⟨J, hJ, e, w, keep, _, _, _, hRank, Inverse, hInv, hInvN⟩ :=
    hRetain K hK F (θ := 1 / 2) (M := M n) (by norm_num) hM hN
  refine ⟨PressureFillingRetainedRange.retained e keep, inferInstance, ?_, Inverse, hInv, ?_⟩
  · have hsmall : loss ≤ (L n - (1 - ξ) * U) * K := (div_le_iff₀ hGap).mp hKL |>.trans_eq (mul_comm _ _)
    have hphase : (1 - ξ) * U * K ^ 3 ≤ L n * K ^ 3 - loss * K ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hsmall (sq_nonneg K)]
    have hIdent : L n * K ^ 3 - loss * K ^ 2 =
        ((V₂ n - (1 / 2) * V₁ n) * K ^ 3 - (C₂ + (1 / 2) * C₁) * K ^ 2) / D n := by
      dsimp only [L, loss]
      ring
    exact hphase.trans (hIdent.trans_le hRank)
  · norm_num at hInvN ⊢
    exact hInvN

end QG.Scalar.Binding.PressureFillingPhaseCount
