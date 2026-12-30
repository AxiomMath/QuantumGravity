import QG.Scalar.Dynamics.Einstein.Fluctuations.DisplacedLines
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCubic

/-! Cubic displacement estimates on the full strength window. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral
open private displacement_flat from QG.Scalar.Dynamics.Einstein.Fluctuations.DisplacedLines
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {s : ResponseScale}

/-- A cubic displacement and its inverse have zero first and second
coefficients, with a uniformly polynomial remainder price. -/
theorem displacement_cubic_flat {r : ℕ → ℝ → Amp}
    (hr : ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ (s.L n)⁻¹ → Amplitude (r n t) ∧
      Amplitude (weightAmp (labelWeight 1) (r n t)) ∧
      normAmp (weightAmp (labelWeight 1) (r n t)) ≤ s.L n)
    (S : Sectors x.H) (hE : x.F = S.fock c.hbar) :
    let V := fun n (t : ℝ) => S.displacement (t^3 • (s.L n • r n t))
    ScaleCubic x.F.energy s V ∧ ScaleCubic x.F.energy s (fun n t => (V n t).symm) := by
  intro V
  have hNear : ∀ᶠ n in atTop, ∃ M ≥ (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ), Amplitude (r n t) ∧
      Amplitude (weightAmp (labelWeight 1) (r n t)) ∧
      normAmp (weightAmp (labelWeight 1) (r n t)) ≤ M := by
    filter_upwards [hr, s.large.eventually_gt_atTop 0] with n hn hL
    refine ⟨s.L n, hL.le, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (inv_pos.mpr hL)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact hn t ht.le
  obtain ⟨hV, hInv⟩ := displacement_flat (s := s) hNear S hE
  have hV0 (n : ℕ) (u : x.H.E) : V n 0 u = u := by
    simp only [V, zero_pow (by decide : 3 ≠ (0 : ℕ)), zero_smul, S.displacement_zero]
  have hInv0 (n : ℕ) (u : x.H.E) : (V n 0).symm u = u :=
    (V n 0).symm_apply_eq.mpr (hV0 n u).symm
  have hZero : ScalePolynomial x.F.energy s (0 : ℕ → x.H.E) :=
    ⟨0, ScaleColumn.zero _ _ (Eventually.of_forall fun _ => by simp)⟩
  obtain ⟨C, hC, hPrice⟩ := marked_ordinary_displacement_price S c.quantum
  have hBound {u : ℕ → x.H.E} (hu : ScalePolynomial x.F.energy s u) :
      ∃ k : ℕ, ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ (s.L n)⁻¹ →
        ‖V n t (u n) - u n‖ ≤ (s.L n)^k * |t|^3 := by
    obtain ⟨k, hk⟩ := hu
    obtain ⟨D, hD, hGraph⟩ := hk.2 1 1 one_pos
    refine ⟨k+5, ?_⟩
    filter_upwards [hr, s.range, hGraph, s.large.eventually_ge_atTop (C*D)]
      with n hr hRange hGraph hLarge
    obtain ⟨z, hz, hzNorm⟩ := hGraph 1 le_rfl
    rw [hE, Nat.cast_one] at hz
    rw [pow_one, Real.rpow_one] at hzNorm
    let l := s.L n
    have hl₀ : 0 ≤ l := (zero_le_one.trans hRange.1).trans hRange.2
    have hzBound : ‖z‖ ≤ D*l^(k+2) := calc
      _ ≤ l*(D*l*l^k) :=
        hzNorm.trans (mul_le_mul_of_nonneg_right hRange.2 (by positivity))
      _ = _ := by rw [pow_add, pow_two]; ring
    intro t ht
    obtain ⟨ha, hw, hwNorm⟩ := hr t ht
    have hW : Amplitude (weightAmp (labelWeight 1) (l • r n t)) := by
      rw [weightAmp_real_smul]
      exact line_valid hw l
    have hW₃ : Amplitude (weightAmp (labelWeight 1) (t^3 • (l • r n t))) := by
      rw [weightAmp_real_smul]
      exact line_valid hW _
    have hWeighted : normAmp (weightAmp (labelWeight 1) (t^3 • (l • r n t))) ≤
        l^2 * |t|^3 := by
      rw [weightAmp_real_smul, normAmp_real_smul _ hW, weightAmp_real_smul,
        normAmp_real_smul _ hw, abs_pow, abs_of_nonneg hl₀]
      calc
        _ ≤ |t|^3*(l*l) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hwNorm hl₀) (pow_nonneg (abs_nonneg _) _)
        _ = _ := by ring
    calc
      _ ≤ C * normAmp (weightAmp (labelWeight 1) (t^3 • (l • r n t))) * ‖z‖ :=
        hPrice (line_valid (line_valid ha l) (t^3)) hW₃ hz
      _ ≤ C*(l^2*|t|^3)*(D*l^(k+2)) := mul_le_mul
        (mul_le_mul_of_nonneg_left hWeighted hC.le) hzBound (norm_nonneg _) (by positivity)
      _ = (C*D) * l^(k+4) * |t|^3 := by
        rw [show k+4 = (k+2)+2 by omega, pow_add l (k+2) 2]
        ring
      _ ≤ l^(k+5) * |t|^3 := by
        rw [show k+5 = (k+4)+1 by omega, pow_succ' l (k+4)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLarge (pow_nonneg hl₀ _))
          (pow_nonneg (abs_nonneg _) _)
  refine ⟨⟨hV.strong.mono fun _ h => h.1, ?_⟩, ⟨hInv.strong.mono fun _ h => h.1, ?_⟩⟩
  · intro u hu
    obtain ⟨k, hk⟩ := hBound hu
    refine ⟨0, 0, by simpa only [hV0] using hu, hZero, hZero, ⟨k, ?_⟩⟩
    simpa only [hV0, Pi.zero_apply, smul_zero, sub_zero] using hk
  · intro u hu
    obtain ⟨k, hk⟩ := hBound hu
    refine ⟨0, 0, by simpa only [hInv0] using hu, hZero, hZero, ⟨k, ?_⟩⟩
    filter_upwards [hk] with n hn t ht
    rw [hInv0, Pi.zero_apply, smul_zero, sub_zero, smul_zero, sub_zero,
      ← (V n t).norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply, norm_sub_rev]
    exact hn t ht

end QG.Scalar.Fields
