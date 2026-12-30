import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingInnerAperture

/-! Derivative bound for a cube aperture after removing its carrier. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff InnerProductSpace SchwartzMap

set_option autoImplicit false

private def innerCutSchwartz : 𝓢(Space3, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM
    (pilotGrazingInnerCut.hasCompactSupport.toSchwartzMap pilotGrazingInnerCut.contDiff)

private theorem innerCutSchwartz_apply (x : Space3) :
    innerCutSchwartz x = (pilotGrazingInnerCut x : ℂ) := rfl

private def derivativeBudget (m : ℕ) (f : 𝓢(Space3, ℂ)) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), SchwartzMap.seminorm ℝ 0 j f

private theorem derivativeBudget_nonneg (m : ℕ) (f : 𝓢(Space3, ℂ)) :
    0 ≤ derivativeBudget m f := Finset.sum_nonneg (fun _ _ => apply_nonneg _ _)

private theorem norm_iteratedFDeriv_le_budget (m : ℕ) (f : 𝓢(Space3, ℂ))
    (j : ℕ) (hj : j ≤ m) (x : Space3) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ derivativeBudget m f :=
  (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f j x).trans
    (Finset.single_le_sum (fun k _ => apply_nonneg (SchwartzMap.seminorm ℝ 0 k) f)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

private theorem cancelInnerCarrier (D : ℝ) (k b x : Space3) :
    grazingCarrierPhase (-(D • k)) x * grazingCarrierPhase k (b + D • x) =
      grazingCarrierPhase k b := by
  unfold grazingCarrierPhase
  rw [← Complex.exp_add, inner_neg_left, real_inner_smul_left, inner_add_right,
    real_inner_smul_right]
  push_cast
  congr 1
  ring

theorem pilotGrazingInnerApertureJet {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) (m : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ {l D : ℝ}, 1 ≤ l*D → ∀ y p z : Space3, ∀ a : ℂ, ∀ f ∈ U, ∀ X,
      let ξ := D • (l^2 • p)
      ‖iteratedFDeriv ℝ m (fun u => grazingCarrierPhase (-ξ) u *
        pilotGrazingInnerAperture l D y p z a f u) X‖ ≤ C*‖a‖*(l*D)^m := by
  have hContinuous : Continuous (derivativeBudget m) := by
    unfold derivativeBudget
    exact continuous_finsetSum _ fun j _ =>
      (schwartz_withSeminorms ℝ Space3 ℂ).continuous_seminorm (0, j)
  obtain ⟨B₀, hB₀⟩ := hU.bddAbove_image hContinuous.continuousOn
  let B := max 1 B₀
  let A := 1 + derivativeBudget m innerCutSchwartz
  have hA : 1 ≤ A := le_add_of_nonneg_right (derivativeBudget_nonneg _ _)
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨(2 : ℝ)^m * A * B, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hA) hB, ?_⟩
  intro l D hScale y p z a f hf X
  dsimp only
  let Y := l • (z-y)
  let E (u : Space3) := f (Y + (l*D) • u)
  let c := a * grazingCarrierPhase (l^2 • p) (z-y)
  have hc : ‖c‖ = ‖a‖ := by
    change ‖a * Complex.exp (Complex.I * ⟪l^2 • p, z-y⟫_ℝ)‖ = ‖a‖
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  have hFun : (fun u => grazingCarrierPhase (-(D • (l^2 • p))) u *
      pilotGrazingInnerAperture l D y p z a f u) =
      fun u => c • (innerCutSchwartz u * E u) := by
    funext u
    have hPoint : z + D • u - y = (z-y) + D • u := by abel
    have hArg : l • ((z-y) + D • u) = Y + (l*D) • u := by
      rw [smul_add, smul_smul]
    simp only [pilotGrazingInnerAperture, pilotGrazingModulate, hPoint, hArg,
      c, E, ← innerCutSchwartz_apply, smul_eq_mul]
    calc
      _ = a * (grazingCarrierPhase (-(D • (l^2 • p))) u *
          grazingCarrierPhase (l^2 • p) ((z-y) + D • u)) *
          (innerCutSchwartz u * f (Y + (l*D) • u)) := by ring
      _ = _ := by rw [cancelInnerCarrier]
  have hCut (j : ℕ) (hj : j ≤ m) : ‖iteratedFDeriv ℝ j innerCutSchwartz X‖ ≤ A :=
    (norm_iteratedFDeriv_le_budget m innerCutSchwartz j hj X).trans
      (le_add_of_nonneg_left zero_le_one)
  have hTranslate : ContDiff ℝ ∞ (fun v : Space3 => f (Y + v)) :=
    (f.smooth ⊤).comp (contDiff_const.add contDiff_id)
  have hESmooth : ContDiff ℝ ∞ E := hTranslate.comp (contDiff_id.const_smul (l*D))
  have hEnvelope (j : ℕ) (hj : j ≤ m) : ‖iteratedFDeriv ℝ j E X‖ ≤ B * (l*D)^m := by
    have hDeriv : iteratedFDeriv ℝ j E X =
        (l*D)^j • iteratedFDeriv ℝ j f (Y + (l*D) • X) := by
      unfold E
      rw [iteratedFDeriv_comp_const_smul (l*D) (hTranslate.of_le (by simp))]
      exact congrArg (fun F => (l*D)^j • F)
        (iteratedFDeriv_comp_add_left (f := (f : Space3 → ℂ)) j Y ((l*D) • X))
    have hBudget : derivativeBudget m f ≤ B :=
      (hB₀ ⟨f, hf, rfl⟩).trans (le_max_right _ _)
    rw [hDeriv, norm_smul, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hScale) _),
      mul_comm B]
    exact mul_le_mul (pow_le_pow_right₀ hScale hj)
      ((norm_iteratedFDeriv_le_budget m f j hj _).trans hBudget) (norm_nonneg _)
      (zero_le_one.trans (one_le_pow₀ hScale))
  have hProduct :
      ‖iteratedFDeriv ℝ m (fun u => innerCutSchwartz u * E u) X‖ ≤
        (2 : ℝ)^m * (A * (B * (l*D)^m)) := by
    refine (norm_iteratedFDeriv_mul_le (innerCutSchwartz.smooth ⊤) hESmooth X (by simp)).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (A * (B * (l*D)^m)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hCut j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
            (hEnvelope (m-j) (Nat.sub_le _ _)) (norm_nonneg _) (zero_le_one.trans hA))
          (by positivity)
      _ = _ := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  rw [hFun, iteratedFDeriv_const_smul_apply'
    (((innerCutSchwartz.smooth ⊤).mul hESmooth).of_le (by simp)).contDiffAt, norm_smul, hc]
  exact (mul_le_mul_of_nonneg_left hProduct (norm_nonneg a)).trans_eq (by ring)

end QG.Scalar.Measurements.Stations
