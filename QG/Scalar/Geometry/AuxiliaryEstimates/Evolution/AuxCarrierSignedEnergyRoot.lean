import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Integration of the signed square-root energy inequality through
possible zeros of the exact energy. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

theorem sqrt_le_add_signed_integral_of_abs_deriv_le
    {r : ℝ} (hr : 0 < r) (U p : ℝ → ℝ)
    (hU : ∀ t ∈ Ioo (-r) r, 0 ≤ U t ∧ DifferentiableAt ℝ U t)
    (hp : ContinuousOn p (Ioo (-r) r)) (hp₀ : ∀ t ∈ Ioo (-r) r, 0 ≤ p t)
    (hd : ∀ t ∈ Ioo (-r) r, |deriv U t| ≤ 2 * Real.sqrt (U t) * p t)
    {t : ℝ} (ht : t ∈ Ioo (-r) r) :
    Real.sqrt (U t) ≤ Real.sqrt (U 0) + ∫ x in Ι 0 t, p x := by
  have h₀ : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
  apply le_of_forall_pos_le_add
  intro δ hδ
  let R τ := Real.sqrt (U τ + δ^2)
  let P (τ : ℝ) := ∫ x in 0..τ, p x
  have hpos (τ : ℝ) (hτ : τ ∈ Ioo (-r) r) : 0 < U τ + δ^2 :=
    add_pos_of_nonneg_of_pos (hU τ hτ).1 (sq_pos_of_pos hδ)
  have hR (τ : ℝ) (hτ : τ ∈ Ioo (-r) r) : HasDerivAt R (deriv U τ / (2 * R τ)) τ :=
    ((hU τ hτ).2.hasDerivAt.add_const (δ^2)).sqrt (hpos τ hτ).ne'
  have hP (τ : ℝ) (hτ : τ ∈ Ioo (-r) r) : HasDerivAt P (p τ) τ := by
    have hmem : Ioo (-r) r ∈ 𝓝 τ := isOpen_Ioo.mem_nhds hτ
    have hcont := (hp τ hτ).continuousAt hmem
    exact intervalIntegral.integral_hasDerivAt_right
      ((hp.mono (ordConnected_Ioo.uIcc_subset h₀ hτ)).intervalIntegrable)
      ⟨Ioo (-r) r,hmem,hp.aestronglyMeasurable measurableSet_Ioo⟩ hcont
  have hLE (τ : ℝ) : Real.sqrt (U τ) ≤ R τ :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
  have hRate (τ : ℝ) (hτ : τ ∈ Ioo (-r) r) : |deriv U τ / (2 * R τ)| ≤ p τ := by
    have hRpos := Real.sqrt_pos.mpr (hpos τ hτ)
    change 0 < R τ at hRpos
    have hpτ := hp₀ τ hτ
    have hdpos : 0 < 2 * R τ := mul_pos (by norm_num) hRpos
    rw [abs_div, abs_of_pos hdpos, div_le_iff₀ hdpos]
    calc
      _ ≤ 2 * Real.sqrt (U τ) * p τ := hd τ hτ
      _ = (2 * p τ) * Real.sqrt (U τ) := by ring
      _ ≤ (2 * p τ) * R τ := mul_le_mul_of_nonneg_left (hLE τ) (by positivity)
      _ = _ := by ring
  have hR₀ : R 0 ≤ Real.sqrt (U 0) + δ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    change (Real.sqrt (U 0 + δ^2))^2 ≤ _
    rw [Real.sq_sqrt (hpos 0 h₀).le]
    have h := Real.sq_sqrt (hU 0 h₀).1
    have hcross : 0 ≤ Real.sqrt (U 0) * δ := by positivity
    nlinarith only [h,hcross]
  have hInt : |P t| = ∫ x in Ι 0 t, p x := by
    unfold P
    rw [intervalIntegral.abs_intervalIntegral_eq, abs_of_nonneg]
    exact setIntegral_nonneg measurableSet_uIoc fun x hx =>
      hp₀ x (ordConnected_Ioo.uIcc_subset h₀ ht (uIoc_subset_uIcc hx))
  have hSigned : R t ≤ R 0 + |P t| := by
    by_cases hh : 0 ≤ t
    · let F := fun τ => R τ - P τ
      have hF (τ : ℝ) (hτ : τ ∈ Ioo (-r) r) :
          HasDerivAt F (deriv U τ / (2 * R τ) - p τ) τ := (hR τ hτ).sub (hP τ hτ)
      have hMono : AntitoneOn F (Ioo (-r) r) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo _ _)
          (fun τ hτ => (hF τ hτ).continuousAt.continuousWithinAt)
        · intro τ hτ
          exact (hF τ (interior_subset hτ)).hasDerivWithinAt
        · intro τ hτ
          exact sub_nonpos.mpr (le_of_abs_le (hRate τ (interior_subset hτ)))
      have he := hMono h₀ ht hh
      have hp0 : P 0 = 0 := intervalIntegral.integral_same
      change R t - P t ≤ R 0 - P 0 at he
      linarith only [he,hp0,le_abs_self (P t)]
    · let F := fun τ => R τ + P τ
      have hF (τ : ℝ) (hτ : τ ∈ Ioo (-r) r) :
          HasDerivAt F (deriv U τ / (2 * R τ) + p τ) τ := (hR τ hτ).add (hP τ hτ)
      have hMono : MonotoneOn F (Ioo (-r) r) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
          (fun τ hτ => (hF τ hτ).continuousAt.continuousWithinAt)
        · intro τ hτ
          exact (hF τ (interior_subset hτ)).hasDerivWithinAt
        · intro τ hτ
          have hh' := (abs_le.mp (hRate τ (interior_subset hτ))).1
          linarith only [hh']
      have he := hMono ht h₀ (le_of_not_ge hh)
      have hp0 : P 0 = 0 := intervalIntegral.integral_same
      change R t + P t ≤ R 0 + P 0 at he
      linarith only [he,hp0,neg_le_abs (P t)]
  rw [hInt] at hSigned
  linarith only [hLE t,hSigned,hR₀]

end QG.Scalar.Geometry.AuxiliaryPrice
