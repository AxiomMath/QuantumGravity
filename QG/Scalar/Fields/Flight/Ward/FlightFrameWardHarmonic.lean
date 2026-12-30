import QG.Scalar.Measurements.Area.Focusing.AngularGreen

/-! Angular eigenvalues and solid-angle bounds for the first two Cartesian derivatives. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Geometry QG.Scalar.Laboratory Barriers
open private solid_continuous_integrable from QG.Scalar.Measurements.Area.Focusing.AngularGreen

set_option autoImplicit false

private theorem ward_partial_zero {f : Function3}
    (hh : ∀ (a : ℝ) x, f (a • x) = a ^ (0 : ℕ) * f x) (i : Axis) :
    partialD f i = 0 := by
  have hc : f = fun _ => f 0 := by
    funext x
    simpa only [zero_smul, pow_zero, one_mul] using (hh 0 x).symm
  rw [hc]
  funext x
  simp [partialD]

private theorem ward_angular_eigen {f : Function3} {l : ℕ} (hf : ContDiff ℝ 2 f)
    (hh : ∀ (a : ℝ) x, f (a • x) = a ^ l * f x) (hLap : grad2 f = 0)
    (x : Space3) : angularLaplace f x = (l:ℝ) * ((l:ℝ)+1) * f x := by
  have hEuler := congrFun (euler_homogeneous (hf.differentiable (by norm_num)) hh) x
  change (∑ i, x i * partialD f i x) = (l:ℝ) * f x at hEuler
  unfold angularLaplace
  rw [show grad2 f x = 0 from congrFun hLap x, sub_zero, hEuler]
  cases l with
  | zero => simp [ward_partial_zero hh, partialD_zero]
  | succ l =>
    have hrow (i : Axis) :
        (∑ j, x j * partialD (partialD f i) j x) = (l:ℝ) * partialD f i x := by
      simpa only [Matrix.mulVec, dotProduct, cartesianHessian, Matrix.of_apply, mul_comm]
        using cartesianHessian_radial hf hh x i
    simp_rw [mul_assoc, ← Finset.mul_sum, hrow, mul_left_comm _ (l:ℝ), ← Finset.mul_sum, hEuler]
    push_cast
    ring

private theorem ward_harmonic_partial {f : Function3} {l J : ℕ} (hl : l ≤ J)
    (hf : ContDiff ℝ ∞ f) (hh : ∀ (a : ℝ) x, f (a • x) = a ^ l * f x)
    (hLap : grad2 f = 0) (i : Axis) :
    ContDiff ℝ ∞ (partialD f i) ∧ grad2 (partialD f i) = 0 ∧
      (∀ (a : ℝ) x, partialD f i (a • x) = a ^ (l-1) * partialD f i x) ∧
      (∫ n : Angle, (partialD f i n.val)^2 ∂solid) ≤
        (3*(1+(J:ℝ))^2) * ∫ n : Angle, (f n.val)^2 ∂solid := by
  have hSmooth : ContDiff ℝ ∞ (partialD f i) :=
    contDiff_infty.mpr fun m => partialD_smooth (m := m) (contDiff_infty.mp hf (m+1)) i
  refine ⟨hSmooth, partialD_harmonic (contDiff_infty.mp hf 3) hLap i, ?_, ?_⟩
  · cases l with
    | zero => simp [ward_partial_zero hh i]
    | succ l =>
      simpa only [Nat.succ_sub_one] using partialD_homogeneous (contDiff_infty.mp hf 1) hh i
  have hNorm : 0 ≤ ∫ n : Angle, (f n.val)^2 ∂solid := integral_nonneg fun _ => sq_nonneg _
  cases l with
  | zero =>
    simpa [ward_partial_zero hh i] using mul_nonneg (by positivity : 0 ≤ 3*(1+(J:ℝ))^2) hNorm
  | succ l =>
    have hf2 := contDiff_infty.mp hf 2
    have hJ : (l:ℝ)+1 ≤ (J:ℝ) := by exact_mod_cast hl
    have hFactor : ((l:ℝ)+l+3) * ((l:ℝ)+1) ≤ 3*(1+(J:ℝ))^2 := by
      calc
        _ ≤ (3*(1+(J:ℝ))) * (1+(J:ℝ)) :=
          mul_le_mul (by linarith only [hJ, (Nat.cast_nonneg J : (0:ℝ) ≤ J)])
            (by linarith only [hJ]) (by positivity) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ ∫ n : Angle, Barriers.gradientPair f f n.val ∂solid := by
        apply integral_mono (solid_continuous_integrable (hSmooth.continuous.pow 2))
          (solid_continuous_integrable (gradientPair_contDiff hf2 hf2).continuous)
        intro n
        change (partialD f i n.val)^2 ≤ Barriers.gradientPair f f n.val
        simpa only [Barriers.gradientPair, pow_two] using
          (Finset.single_le_sum (f := fun j : Axis => (partialD f j n.val)^2)
            (fun j _ => sq_nonneg (partialD f j n.val)) (Finset.mem_univ i))
      _ = ((l:ℝ)+l+3) * ((l:ℝ)+1) * ∫ n : Angle, (f n.val)^2 ∂solid := by
        simpa only [pow_two] using solid_gradientPair hf2 hf2 hLap hh hh
      _ ≤ _ := mul_le_mul_of_nonneg_right hFactor hNorm

def flightFrameWardHarmonic (j : ModeIndex) (d : Option (Axis × Option Axis)) : Function3 :=
  match d with
  | none => modes.atMode j
  | some (i,none) => partialD (modes.atMode j) i
  | some (i,some l) => partialD (partialD (modes.atMode j) i) l

theorem flight_frame_ward_harmonic (j : ModeIndex) (d : Option (Axis × Option Axis)) :
    let Y := flightFrameWardHarmonic j d
    ContDiff ℝ ∞ Y ∧ (∫ n : Angle, (Y n.val)^2 ∂solid) ≤ 9*(1+(j.degree:ℝ))^4 ∧
      ∃ l : ℕ, j.degree ≤ l+2 ∧
        ∀ x, angularLaplace Y x = (l:ℝ)*((l:ℝ)+1) * Y x := by
  intro Y
  let f := modes.atMode j
  let K := 3*(1+(j.degree:ℝ))^2
  have hK : 1 ≤ K := by
    have hSq : 1 ≤ (1+(j.degree:ℝ))^2 := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
    dsimp [K]
    linarith only [hSq]
  have hK2 : K ≤ K^2 := by
    simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hK (zero_le_one.trans hK)
  have hBudget : K^2 = 9*(1+(j.degree:ℝ))^4 := by dsimp [K]; ring
  have hf : ContDiff ℝ ∞ f := contDiff_infty.mpr (modes.smooth j.degree j.component)
  have hh := modes.homogeneous j.degree j.component
  have hLap := modes.harmonic j.degree j.component
  have hNorm : (∫ n : Angle, (f n.val)^2 ∂solid) = 1 := by
    simpa [f, Harmonics.atMode, pow_two] using modes.orthogonal j.degree j.degree j.component j.component
  cases d with
  | none =>
    change ContDiff ℝ ∞ f ∧ (∫ n : Angle, (f n.val)^2 ∂solid) ≤ _ ∧ _
    refine ⟨hf, ?_, j.degree, by omega, ward_angular_eigen (contDiff_infty.mp hf 2) hh hLap⟩
    rw [hNorm, ← hBudget]
    exact hK.trans hK2
  | some d =>
    rcases d with ⟨i, d⟩
    obtain ⟨hi, hLapi, hhi, hNormi⟩ := ward_harmonic_partial (le_refl j.degree) hf hh hLap i
    have hFirst : (∫ n : Angle, (partialD f i n.val)^2 ∂solid) ≤ K := by
      simpa only [hNorm, mul_one] using hNormi
    cases d with
    | none =>
      change ContDiff ℝ ∞ (partialD f i) ∧ (∫ n : Angle, (partialD f i n.val)^2 ∂solid) ≤ _ ∧ _
      refine ⟨hi, ?_, j.degree-1, by omega, ward_angular_eigen (contDiff_infty.mp hi 2) hhi hLapi⟩
      rw [← hBudget]
      exact hFirst.trans hK2
    | some l =>
      obtain ⟨hil, hLapil, hhil, hNormil⟩ :=
        ward_harmonic_partial (Nat.sub_le j.degree 1) hi hhi hLapi l
      change ContDiff ℝ ∞ (partialD (partialD f i) l) ∧
        (∫ n : Angle, (partialD (partialD f i) l n.val)^2 ∂solid) ≤ _ ∧ _
      refine ⟨hil, ?_, j.degree-1-1, by omega, ward_angular_eigen (contDiff_infty.mp hil 2) hhil hLapil⟩
      rw [← hBudget, pow_two]
      exact hNormil.trans (mul_le_mul_of_nonneg_left hFirst (zero_le_one.trans hK))

end QG.Scalar.Fields
