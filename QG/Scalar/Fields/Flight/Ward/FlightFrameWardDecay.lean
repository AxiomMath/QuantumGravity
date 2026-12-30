import QG.Scalar.Measurements.NullFaces.Flux.FaceParseval

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace QG.Scalar.Fields
open ScalarModel ScalarModel.Null QG.Geometry QG.Scalar.Laboratory

open private angularLaplace_iterate_smooth from QG.Scalar.Measurements.NullFaces.Flux.FaceParseval

set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem flight_frame_ward_decay (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {d l : ℕ} {Y : Function3}, ContDiff ℝ ∞ Y →
      (∫ n : Angle, (Y n.val)^2 ∂solid) ≤ 9*(1+(d:ℝ))^4 → d ≤ l+2 →
      (∀ x, angularLaplace Y x = (l:ℝ)*((l:ℝ)+1) * Y x) →
      ∀ {f : Function3}, ContDiff ℝ ∞ f → ∀ {M : ℝ}, 0 ≤ M →
      (∀ n : Angle, |f n.val| ≤ M ∧ |(angularLaplace^[m+4]) f n.val| ≤ M) →
      (1+(d:ℝ))^m * |∫ n : Angle, f n.val * Y n.val ∂solid| ≤ C * M := by
  let B : ℝ := solid.real univ + 9
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨(4 : ℝ)^(m+4) * B, by positivity, ?_⟩
  intro d l Y hY hYNorm hd hEigen f hf M hM hPoint
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  let A : ℝ := 1 + (d : ℝ)
  have hA : 1 ≤ A := le_add_of_nonneg_right (Nat.cast_nonneg d)
  have hApos : 0 < A := zero_lt_one.trans_le hA
  let E : ℝ := (l : ℝ) * ((l : ℝ) + 1)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  let coefficient (g : Function3) : ℝ := ∫ n : Angle, g n.val * Y n.val ∂solid
  have hSquare : Integrable (fun n : Angle => (Y n.val)^2) solid :=
    ((hY.continuous.comp continuous_subtype_val).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hCoeff (g : Function3) (hg : ∀ n : Angle, |g n.val| ≤ M) :
      |coefficient g| ≤ B * A^4 * M := by
    rw [← Real.norm_eq_abs]
    have hMeasure : solid.real univ + 9 * A^4 ≤ B * A^4 := by
      calc
        _ ≤ solid.real univ * A^4 + 9 * A^4 := add_le_add
          (le_mul_of_one_le_right measureReal_nonneg (one_le_pow₀ hA)) le_rfl
        _ = _ := by dsimp only [B]; ring
    calc
      _ ≤ ∫ n : Angle, M * (1 + (Y n.val)^2) ∂solid := by
        refine norm_integral_le_of_norm_le (((integrable_const (1 : ℝ)).add hSquare).const_mul M) ?_
        refine ae_of_all _ fun n => ?_
        change ‖g n.val * Y n.val‖ ≤ M * (1 + (Y n.val)^2)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hYBound : |Y n.val| ≤ 1 + (Y n.val)^2 := by
          nlinarith only [sq_nonneg (|Y n.val| - 1), sq_abs (Y n.val), abs_nonneg (Y n.val)]
        exact (mul_le_mul_of_nonneg_right (hg n) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hYBound hM)
      _ = M * (solid.real univ + ∫ n : Angle, (Y n.val)^2 ∂solid) := by
        rw [integral_const_mul, integral_add (integrable_const _) hSquare, integral_const,
          smul_eq_mul, mul_one]
      _ ≤ M * (B * A^4) :=
        mul_le_mul_of_nonneg_left ((add_le_add (le_refl (solid.real univ)) hYNorm).trans hMeasure) hM
      _ = B * A^4 * M := by ring
  have hTransfer (g : Function3) (hg : ContDiff ℝ ∞ g) :
      coefficient (angularLaplace g) = E * coefficient g := by
    dsimp only [coefficient]
    rw [← angularLaplace_solid_adjoint (contDiff_infty.mp hg 2) (contDiff_infty.mp hY 2),
      ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun n => by
      dsimp only
      rw [hEigen]
      dsimp only [E]
      ring
  have hIter (q : ℕ) : coefficient ((angularLaplace^[q]) f) = E^q * coefficient f := by
    induction q with
    | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]
    | succ q ih =>
      rw [Function.iterate_succ_apply', hTransfer _ (angularLaplace_iterate_smooth hf q), ih, pow_succ']
      ring
  have hScaled : A^(m+4) * |coefficient f| ≤ (4 : ℝ)^(m+4) * (B * A^4 * M) := by
    by_cases hl : l = 0
    · have hdNat : d ≤ 2 := by simpa only [hl, zero_add] using hd
      have hdReal : (d : ℝ) ≤ 2 := by exact_mod_cast hdNat
      have hSmall : A ≤ 4 := by dsimp only [A]; linarith only [hdReal]
      exact mul_le_mul (pow_le_pow_left₀ hApos.le hSmall _)
        (hCoeff f (fun n => (hPoint n).1)) (abs_nonneg _) (by positivity)
    · have hlReal : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hl)
      have hdReal : (d : ℝ) ≤ (l : ℝ) + 2 := by exact_mod_cast hd
      have hBase : A ≤ 4 * E := by
        dsimp only [A, E]
        nlinarith only [hdReal, hlReal, sq_nonneg (l : ℝ)]
      have hPower : A^(m+4) ≤ (4 : ℝ)^(m+4) * E^(m+4) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hApos.le hBase _
      have hL := hCoeff ((angularLaplace^[m+4]) f) (fun n => (hPoint n).2)
      rw [hIter, abs_mul, abs_of_nonneg (pow_nonneg hE _)] at hL
      calc
        _ ≤ ((4 : ℝ)^(m+4) * E^(m+4)) * |coefficient f| :=
          mul_le_mul_of_nonneg_right hPower (abs_nonneg _)
        _ = (4 : ℝ)^(m+4) * (E^(m+4) * |coefficient f|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)
  change A^m * |coefficient f| ≤ ((4 : ℝ)^(m+4) * B) * M
  refine le_of_mul_le_mul_right ?_ (pow_pos hApos 4)
  calc
    _ = A^(m+4) * |coefficient f| := by rw [pow_add]; ring
    _ ≤ (4 : ℝ)^(m+4) * (B * A^4 * M) := hScaled
    _ = _ := by ring

end QG.Scalar.Fields
