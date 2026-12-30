import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchSpectrum

/-! A clipped position moment for the normalized grazing launch. -/

noncomputable section

open MeasureTheory Set
open scoped Matrix SchwartzMap

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open QG.Scalar.Laboratory (grazingGaussianImag)
open private grazingGaussianImag_initial from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingGaussianRiccati

set_option autoImplicit false

theorem flight_frame_position (n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ (y p : Space3), ‖p‖ = 1 →
    ∀ (u : ℕ → Axis × Axis → MvPolynomial (Fin 3) ℂ),
      (∀ d, (u 0 d).totalDegree ≤ n ∧
        ∀ h, ‖AddMonoidAlgebra.coeff (u 0 d) h‖ ≤ R) →
    ∀ (a : Axis × Axis) (g f : 𝓢(Space3, ℂ)),
      (∀ x, f x = pilotGrazingSeries l y p (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) u 0 a x) →
      (∫ x, ‖g x‖^2) ≤ 1 →
      (∫ x, ‖g x-f x‖^2) ≤ (R*l⁻¹)^2 →
      (∫ x, (min 1 ‖x-y‖ * ‖g x‖)^2) ≤ (C*l⁻¹)^2 := by

  obtain ⟨S, hS, hSchwartz⟩ := pilotGrazingSchwartz n hR
  obtain ⟨A, hA, hExterior⟩ :=
    pilotGrazingSeries_exterior (τ := Axis × Axis) 0 S hS zero_le_one 1 0
  let C := 1 + 2 * A + 2 * R
  have hR₀ := zero_le_one.trans hR
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  have hCost : 1 + 2 * A ^ 2 + 2 * R ^ 2 ≤ C ^ 2 := by
    dsimp only [C]
    nlinarith only [hA, hR₀, sq_nonneg A, sq_nonneg R, mul_nonneg hA hR₀]
  refine ⟨C, hC, ?_⟩
  intro l hl y p hp u hu a g f hf hg herror
  let Z := Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  have hSym : Zᵀ = Z := by simp [Z, Matrix.transpose_smul]
  have hEntry (i j : Fin 3) : ‖Z i j‖ ≤ R := by
    apply le_trans _ hR
    by_cases hij : i = j <;> simp [Z, Matrix.smul_apply, hij, smul_eq_mul]
  have hImag (x : Space3) : (1/2 : ℝ) * ‖x‖^2 ≤ grazingGaussianImag Z x := by
    change (1/2 : ℝ) * ‖x‖^2 ≤ grazingGaussianImag (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) x
    rw [grazingGaussianImag_initial]
    exact mul_le_of_le_one_left (sq_nonneg _) (by norm_num)
  choose env hEnv hEnvS using
    fun d => hSchwartz Z (u 0 d) hSym hEntry hImag (hu d).1 (hu d).2
  have hEnvs (i : ℕ) (hi : i ≤ 0) (d : Axis × Axis) :
      (∀ x : Space3, env d x = pilotGrazingEval Z (u i d) (fun j => x j)) ∧
      ∀ q, schwartzSeminormFamily ℝ Space3 ℂ q (env d) ≤ S q := by
    obtain rfl := Nat.le_zero.mp hi
    exact ⟨hEnv d, hEnvS d⟩
  obtain ⟨v, hv, _, hExt⟩ :=
    hExterior hl y p Z u (fun _ => env) hp.le hEnvs a
  have hvf : v = f := by
    ext1 x
    exact (hv x).trans (hf x).symm
  subst v
  let E : Set Space3 := {x | 1 ≤ l * ‖x-y‖}
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const (measurable_const.mul (continuous_id.sub continuous_const).norm.measurable)
  let F (x : Space3) := (1 + l * ‖x-y‖) * ‖f x‖
  let M (x : Space3) := ‖g x‖ ^ 2
  let J (x : Space3) := F x ^ 2
  let K (x : Space3) := ‖g x - f x‖ ^ 2
  let W (x : Space3) := min 1 ‖x-y‖
  let L (x : Space3) := (W x * ‖g x‖) ^ 2
  have hTail := (hExt 1 zero_lt_one E hE).1 (fun _ hx => hx)
  have hJOn : IntegrableOn J E := by simpa only [J, F, pow_one] using hTail.1
  have hJBound : (∫ x in E, J x) ≤ A ^ 2 := by
    simpa only [J, F, pow_one, pow_zero, div_one] using hTail.2
  have hM : Integrable M := (g.memLp 2 volume).integrable_norm_pow (by decide)
  have hJ : Integrable (E.indicator J) := (integrable_indicator_iff hE).2 hJOn
  have hK : Integrable K := ((g-f).memLp 2 volume).integrable_norm_pow (by decide)
  have hW₀ (x : Space3) : 0 ≤ W x := le_min zero_le_one (norm_nonneg _)
  have hW₁ (x : Space3) : W x ≤ 1 := min_le_left _ _
  have hW_le_dist (x : Space3) : W x ≤ ‖x-y‖ := min_le_right _ _
  have hWI : Continuous W := continuous_const.min (continuous_id.sub continuous_const).norm
  have hL : Integrable L := by
    refine hM.mono' ((hWI.mul g.continuous.norm).pow 2).aestronglyMeasurable (.of_forall fun x => ?_)
    change ‖(W x * ‖g x‖) ^ 2‖ ≤ ‖g x‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (mul_nonneg (hW₀ x) (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (hW₁ x)) 2
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hlinv : 0 ≤ l⁻¹ := inv_nonneg.mpr hl₀.le
  have hPointwise (x : Space3) :
      L x ≤ (l⁻¹)^2 * M x + (2 * (l⁻¹)^2) * E.indicator J x + 2 * K x := by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      have hfl : W x * ‖f x‖ ≤ l⁻¹ * F x := by
        have hdist : ‖x-y‖ ≤ l⁻¹ * (1 + l * ‖x-y‖) := by
          calc
            _ = l⁻¹ * (l * ‖x-y‖) := by rw [← mul_assoc, inv_mul_cancel₀ hl₀.ne', one_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hlinv
        change W x * ‖f x‖ ≤ l⁻¹ * ((1 + l * ‖x-y‖) * ‖f x‖)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((hW_le_dist x).trans hdist) (norm_nonneg _)
      have hsum : ‖g x‖ ≤ ‖f x‖ + ‖g x - f x‖ := by
        calc
          ‖g x‖ = ‖f x + (g x - f x)‖ := by rw [show f x + (g x - f x) = g x by abel]
          _ ≤ _ := norm_add_le _ _
      have hsumW : W x * ‖g x‖ ≤ l⁻¹ * F x + ‖g x - f x‖ :=
        ((mul_le_mul_of_nonneg_left hsum (hW₀ x)).trans_eq (mul_add _ _ _)).trans
          (add_le_add hfl (mul_le_of_le_one_left (norm_nonneg _) (hW₁ x)))
      have hsq := pow_le_pow_left₀ (mul_nonneg (hW₀ x) (norm_nonneg _)) hsumW 2
      have hM₀ : 0 ≤ (l⁻¹)^2 * M x := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      dsimp only [L, J, K]
      nlinarith only [hsq, hM₀, sq_nonneg (l⁻¹ * F x - ‖g x - f x‖)]
    · rw [Set.indicator_of_notMem hx, mul_zero, add_zero]
      have hdist : ‖x-y‖ ≤ l⁻¹ := by
        rw [← one_div]
        apply (le_div_iff₀ hl₀).2
        change ¬ 1 ≤ l * ‖x-y‖ at hx
        exact (mul_comm l _ ▸ (lt_of_not_ge hx).le)
      have hsq := pow_le_pow_left₀ (mul_nonneg (hW₀ x) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right ((hW_le_dist x).trans hdist) (norm_nonneg (g x))) 2
      exact (by simpa only [L, M, mul_pow] using hsq : L x ≤ (l⁻¹)^2 * M x).trans
        (le_add_of_nonneg_right (mul_nonneg zero_le_two (sq_nonneg _)))
  have hInt₁ := hM.const_mul ((l⁻¹)^2)
  have hInt₂ := hJ.const_mul (2 * (l⁻¹)^2)
  have hInt₃ := hK.const_mul 2
  have hInt₁₂ : Integrable (fun x => (l⁻¹)^2 * M x + (2 * (l⁻¹)^2) * E.indicator J x) :=
    hInt₁.add hInt₂
  change (∫ x, L x) ≤ (C * l⁻¹)^2
  calc
    _ ≤ ∫ x, (l⁻¹)^2 * M x + (2 * (l⁻¹)^2) * E.indicator J x + 2 * K x :=
      integral_mono hL (hInt₁₂.add hInt₃) hPointwise
    _ = (l⁻¹)^2 * (∫ x, M x) + (2 * (l⁻¹)^2) * (∫ x in E, J x) + 2 * (∫ x, K x) := by
      rw [integral_add hInt₁₂ hInt₃, integral_add hInt₁ hInt₂]
      simp only [integral_const_mul, integral_indicator hE]
    _ ≤ (l⁻¹)^2 * 1 + (2 * (l⁻¹)^2) * A^2 + 2 * (R*l⁻¹)^2 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hg (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hJBound (by positivity)))
        (mul_le_mul_of_nonneg_left herror zero_le_two)
    _ = (l⁻¹)^2 * (1 + 2*A^2 + 2*R^2) := by ring
    _ ≤ (l⁻¹)^2 * C^2 := mul_le_mul_of_nonneg_left hCost (sq_nonneg _)
    _ = _ := by ring

end QG.Scalar.Fields
