import QG.Scalar.Dynamics.Einstein.Fluctuations.PlainQuadratic
import QG.Scalar.Dynamics.Einstein.Fluctuations.PlainOrdinary
import QG.Scalar.Laboratory.Communication.WorkingSpace.ComovingShift
import QG.Scalar.Laboratory.Communication.Probes.PlanePrice

/-! The physical Weyl on the joint graph at an arbitrary amplitude.
Positive moments suffice. The two displacements each cost degree two
and the quadratic costs degree three per order. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Recognition QG.Scalar.Measurements.Laboratory QG.Scalar.Measurements.Laboratory.PlanePrice

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert} {c : Constants}

private theorem plain_quadratic_order (A : Shear c) (S : Sectors H) (B : WhiteBasis) (m : ℕ) :
    ∃ D > (0 : ℝ), ∀ {M : ℝ}, 1 ≤ M → ∀ {f : Amp}, Amplitude f → normAmp f ≤ M →
      let E := S.jointEnergy c.hbar 1
      ∀ {v : H.E} {b : ℝ}, E.graphBound m v b →
        E.graphBound m ((A.form (shift f)).quadraticPart.action S B (-1/c.hbar) v)
          ((D*M^3)^m * b) := by
  obtain ⟨C, hC, hControl⟩ := plain_quadratic_control A S B
  let t := -1 / c.hbar
  let U := ∑ i ∈ Finset.range (m+1), C i
  let Y := 3 * (1+U) * |t| + 5
  have hU : 0 ≤ U := Finset.sum_nonneg fun i _ => (hC i).le
  have hY : 0 < Y := by unfold Y; positivity
  refine ⟨4 * Y^3 * Real.exp 2, by positivity, ?_⟩
  rintro M hM f hf hN E v b ⟨z,hz,hb⟩
  have hM₀ := zero_le_one.trans hM
  have hF : 0 ≤ normAmp f := Real.sqrt_nonneg _
  let y := 3 * (1 + U * normAmp f) * |t| + 5
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y ≤ Y*M := by
    rw [show Y*M = 3 * (M+U*M)*|t| + 5*M by unfold Y; ring]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hM (mul_le_mul_of_nonneg_left hN hU)) (by norm_num))
      (abs_nonneg _)) (le_mul_of_one_le_right (by norm_num) hM)
  refine bound_enlarge (jointQuadratic_price A S B (hControl hf) m t hz)
    (mul_le_mul ?_ hb (norm_nonneg _) (by positivity))
  rw [← Finset.sum_mul]
  change (4 * y^3 * Real.exp 2)^m ≤ _
  rw [show 4 * Y^3 * Real.exp 2 * M^3 = 4 * (Y * M)^3 * Real.exp 2 by ring]
  gcongr

theorem plain_weyl_order (A : Shear c) (S : Sectors H) (B : WhiteBasis) (m : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {M : ℝ}, 1 ≤ M → ∀ {f : Amp}, Amplitude f → normAmp f ≤ M →
      Amplitude (weightAmp (jointLabelWeight (m+2)) f) →
      normAmp (weightAmp (jointLabelWeight (m+2)) f) ≤ M →
      let E := S.jointEnergy c.hbar 1
      ∀ {v : H.E} {b : ℝ}, E.graphBound m v b →
        E.graphBound m (A.W S B f v) ((C * M^7)^m * b) := by
  obtain ⟨D, hD, hOrd⟩ := ordinary_joint_power S c.quantum m
  obtain ⟨K, hK, hQuad⟩ := plain_quadratic_order A S B m
  let U := D * 2^2
  have hU : 0 < U := by unfold U; positivity
  refine ⟨max 1 (U^2*K), le_max_left _ _, ?_⟩
  intro M hM f hf hF hw hW E v b hv
  have hM₀ := zero_le_one.trans hM
  let g := (1/2 : ℂ) • f
  let w := jointLabelWeight (m+2)
  have hg : Amplitude g := amplitude_smul _ hf
  have he : weightAmp w g = (1/2 : ℂ) • weightAmp w f :=
    funext fun k => smul_comm (w k : ℂ) (1/2 : ℂ) (f k)
  have hgw : Amplitude (weightAmp w g) := he ▸ amplitude_smul _ hw
  have hgN : 1 + normAmp (weightAmp w g) ≤ 2*M := by
    rw [two_mul, ← ampLp_norm hgw, he, ampLp_smul _ hw, norm_smul, ampLp_norm hw,
      show ‖(1/2 : ℂ)‖ = 1/2 by norm_num [norm_div]]
    refine add_le_add hM ?_
    exact (mul_le_mul_of_nonneg_left hW (by norm_num : (0:ℝ) ≤ 1/2)).trans (by linarith)
  have hHalf {u : H.E} {d : ℝ} (hu : E.graphBound m u d) :
      E.graphBound m (S.displacement g u) ((U*M^2)^m * d) := by
    obtain ⟨z, hz, hZ⟩ := hu
    refine bound_enlarge (hOrd hg hgw hz) (mul_le_mul ?_ hZ (norm_nonneg _) (by positivity))
    unfold U
    rw [mul_assoc, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hD.le (sq_nonneg _))
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.sqrt_nonneg _)) hgN 2) hD.le) _
  let P := A.form (shift f)
  let t := -1 / c.hbar
  have h₁ := hQuad hM hf hF (hHalf hv)
  have h₂ := bound_smul (wave t (P.r/4)) h₁
  rw [waveNorm, one_mul] at h₂
  rw [physical_weyl_half_shift A S B hf]
  refine bound_enlarge (hHalf h₂) ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow,
    show U * M^2 * (K * M^3) * (U * M^2) = U^2*K*M^7 by ring]
  have hb := bound_nonneg hv
  gcongr
  exact le_max_right _ _

end QG.Scalar.Dynamics.Einstein
