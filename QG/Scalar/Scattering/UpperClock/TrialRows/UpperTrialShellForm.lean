import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellOperator
import QG.Spectral.Forms

/-! Relative form control for the same dyadic trial sum. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition QG.Spectral

namespace TrialShellBounds

variable {H : Hilbert} {S : Spectrum H} {C : ℕ → Op H} {a ζ : ℝ}
    (D : TrialShellBounds S C a ζ)

private def shellFormPrice (a ζ : ℝ) (j : ℕ) (e : ℝ) : ℝ :=
  (trialShell a j).indicator (fun _ => ζ*a*(2 : ℝ)^j/6) e

include D in
private theorem shellFormPrice_sum (I : Finset ℕ) {e : ℝ} (he : 0 ≤ e) :
    ∑ j ∈ I, shellFormPrice a ζ j e ≤ ζ*e := by
  classical
  let J := I.filter fun j => e ∈ trialShell a j
  have hJ : ∑ j ∈ I, shellFormPrice a ζ j e = ∑ j ∈ J, ζ*a*(2 : ℝ)^j/6 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : e ∈ trialShell a j <;> simp [shellFormPrice, h]
  rw [hJ]
  calc
    _ ≤ ∑ j ∈ J, (ζ/3)*e := by
      apply Finset.sum_le_sum
      intro j hj
      have hlow : a*(2 : ℝ)^j/2 ≤ e := (Finset.mem_filter.mp hj).2.1
      calc
        ζ*a*(2 : ℝ)^j/6 = (ζ/3)*(a*(2 : ℝ)^j/2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlow (div_nonneg D.price_nonneg (by norm_num))
    _ = (J.card : ℝ) * ((ζ/3)*e) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * ((ζ/3)*e) := mul_le_mul_of_nonneg_right
      (trialShell_card_le_three D.scale_pos I e) (mul_nonneg (div_nonneg D.price_nonneg (by norm_num)) he)
    _ = _ := by ring

private theorem shellFormPrice_integrable (v : H.E) (j : ℕ) :
    Integrable (shellFormPrice a ζ j) (S.law v) := by
  let := S.finite v
  exact (integrable_const _).indicator measurableSet_Icc

private theorem shellFormPrice_integral (v : H.E) (j : ℕ) :
    (∫ e, shellFormPrice a ζ j e ∂S.law v) =
      (ζ*a*(2 : ℝ)^j/6) * ‖S.P (trialShell a j) v‖^2 := by
  change (∫ e, (trialShell a j).indicator (fun _ => ζ*a*(2 : ℝ)^j/6) e ∂S.law v) = _
  have hs : MeasurableSet (trialShell a j) := measurableSet_Icc
  rw [integral_indicator hs, integral_const, smul_eq_mul,
    measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    ← measureReal_def, ← S.mass _ _ hs, mul_comm]

include D in
private theorem shell_inner_le (v : H.E) (j : ℕ) :
    ‖⟪v,C j v⟫_ℂ‖ ≤ ∫ e, shellFormPrice a ζ j e ∂S.law v := by
  let P := S.P (trialShell a j)
  have h₁ : P (C j v) = C j v := DFunLike.congr_fun (D.support j).1 v
  have h₂ : C j (P v) = C j v := DFunLike.congr_fun (D.support j).2 v
  have hp : P.adjoint = P := (S.symm _ measurableSet_Icc).adjoint_eq
  have h : ⟪v,C j v⟫_ℂ = ⟪P v,C j (P v)⟫_ℂ := by
    rw [h₂, ← ContinuousLinearMap.adjoint_inner_right, hp, h₁]
  rw [h, shellFormPrice_integral]
  calc
    _ ≤ ‖P v‖ * ‖C j (P v)‖ := norm_inner_le_norm _ _
    _ ≤ ‖P v‖ * ((ζ*a*(2 : ℝ)^j/6)*‖P v‖) :=
      mul_le_mul_of_nonneg_left (((C j).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (D.price j) (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

/-- With the same constant as the applied estimate, the real diagonal
form of the full interaction is bounded by the free energy form. -/
theorem interaction_form_abs (hS : S.nonnegative) (v : S.operator.domain) :
    ‖⟪(v : H.E), D.interaction v⟫_ℂ‖ ≤ ζ*(⟪(v : H.E), S.operator v⟫_ℂ).re := by
  let := S.finite (v : H.E)
  have hv : Graph S.operator v (S.operator v) := ⟨v.property,rfl⟩
  have hsum := (D.summable v).hasSum.mapL (innerSL ℂ (v : H.E))
  change ‖⟪(v : H.E), ∑' j, C j v⟫_ℂ‖ ≤ _
  rw [operatorPair hv, ← integral_const_mul]
  apply le_of_tendsto hsum.norm
  refine Eventually.of_forall fun I => ?_
  calc
    _ ≤ ∑ j ∈ I, ∫ e, shellFormPrice a ζ j e ∂S.law v :=
      norm_sum_le_of_le _ fun j _ => D.shell_inner_le v j
    _ = ∫ e, ∑ j ∈ I, shellFormPrice a ζ j e ∂S.law v := by
      rw [integral_finsetSum I (fun j _ => shellFormPrice_integrable (v : H.E) j)]
    _ ≤ _ := by
      apply integral_mono_ae
        (integrable_finsetSum _ fun j _ => shellFormPrice_integrable (v : H.E) j)
        ((firstMoment hv).const_mul ζ)
      filter_upwards [positiveAE hS (v : H.E)] with e he
      exact D.shellFormPrice_sum I he

theorem operator_form_bounds (hS : S.nonnegative) (v : S.operator.domain) :
    (1-ζ)*(⟪(v : H.E), S.operator v⟫_ℂ).re ≤ (⟪(v : H.E), D.operator v⟫_ℂ).re ∧
    (⟪(v : H.E), D.operator v⟫_ℂ).re ≤ (1+ζ)*(⟪(v : H.E), S.operator v⟫_ℂ).re := by
  change _ ≤ (⟪(v : H.E), S.operator v + D.interaction v⟫_ℂ).re ∧
    (⟪(v : H.E), S.operator v + D.interaction v⟫_ℂ).re ≤ _
  rw [inner_add_right, Complex.add_re]
  have h := D.interaction_form_abs hS v
  have hr := Complex.abs_re_le_norm ⟪(v : H.E), D.interaction v⟫_ℂ
  obtain ⟨hlo,hhi⟩ := abs_le.mp (hr.trans h)
  constructor <;> linarith

end TrialShellBounds

end QG.Scalar.Scattering
