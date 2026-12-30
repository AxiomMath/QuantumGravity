import QG.Scalar.Fields.Transfers.NewtonHardThreshold
import QG.Scalar.Fields.Transfers.NewtonHardLabel
import QG.Scalar.Fields.Transfers.NewtonHardShift
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

/-! Removing a hard incoming leg on every near dyad of the moving displacement. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Canonical.CellRegion Canonical.RadialDelay
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private labelWeight_nonneg labelWeight_ge_one from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

private theorem hard_projection_rate {C H : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H) :
    ∀ᶠ L : ℝ in atTop, ∀ N : ℝ, 0 ≤ N → N ≤ L * L^(1/4:ℝ) →
      (L^8)⁻¹ + C * (H * (L^8)⁻¹ * N) + N * (H * (L^8)⁻¹ * N) ≤ (L^5)⁻¹ := by
  have hTop := tendsto_rpow_atTop (show 0 < (1/2:ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hTop.eventually_ge_atTop (1+C*H+H)]
    with L hL hBig
  intro N hN hBound
  let R := L * L^(1/4 : ℝ)
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hL (Real.one_le_rpow hL (by norm_num))
  have hR₂ := le_self_pow₀ hR (by decide : 2 ≠ 0)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hEq : L^(1/2:ℝ) * R^2 = L^3 := by
    unfold R
    rw [mul_pow, ← Real.rpow_mul_natCast hL₀.le, mul_left_comm,
      ← Real.rpow_add hL₀]
    norm_num
    ring
  calc
    _ = (1 + C*H*N + H*N^2) * (L^8)⁻¹ := by ring
    _ ≤ (R^2 + C*H*R^2 + H*R^2) * (L^8)⁻¹ := by
      have h₁ := hR.trans hR₂
      have h₂ := hBound.trans hR₂
      gcongr
    _ = (1+C*H+H) * R^2 * (L^8)⁻¹ := by ring
    _ ≤ L^(1/2:ℝ) * R^2 * (L^8)⁻¹ := by gcongr
    _ = _ := by
      rw [hEq, show L^8 = L^5 * L^3 by ring, mul_inv_rev, ← mul_assoc,
        mul_inv_cancel₀ (pow_pos hL₀ 3).ne', one_mul]

set_option maxHeartbeats 1200000 in
/-- This costs only the order-sixteen free graph. No bound on the
incident number of spectator particles is required. -/
theorem newton_hard_projection {c : Constants} (x : Realized c) {M : UpperMesh}
    (d : Design c M) (F : Profiles) (a start : ℝ)
    (S : Sectors x.H) (hFree : x.F = S.fock c.hbar) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ L : ℝ in atTop, ∀ i : ℕ, scale i ≤ B*L →
      ∀ {f : Amp}, Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
      ∀ {v z : x.H.E}, Graph ((S.fock c.hbar).energy.power 16) v z →
        let u := S.scaling L (S.displacement (L • f) v)
        ‖movingOrderedWait_collisionProjection x d F a start i u‖ ≤ (L^5)⁻¹ * ‖z‖ := by
  obtain ⟨C,hC,hShift⟩ := newton_hard_shift S c.quantum
  filter_upwards [eventually_gt_atTop (0 : ℝ), newton_hard_label c hB,
    hard_projection_rate hC.le (pow_nonneg c.quantum.le 16)] with L hL hHard hRate
  intro i hi f hf hfW h₁₇ v z hz u
  let w := fun k : Space3 => movingOrderedWait_hardWeight (c.hbar / c.mass) (scale i) (L⁻¹ • k)
  have hw : Measurable w := (movingOrderedWait_hardWeight_measurable _ _).comp (by fun_prop)
  have hf' := line_valid hf L
  have hfW' (j : ℕ) : Amplitude (weightAmp (labelWeight j) (L • f)) := by
    rw [weightAmp_real_smul]
    exact line_valid (hfW j) L
  let N := normAmp (weightAmp (labelWeight 17) (L • f))
  have hN : N ≤ L * L^(1/4:ℝ) := by
    unfold N
    rw [weightAmp_real_smul, normAmp_real_smul _ (hfW 17), abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left h₁₇ hL.le
  have hLabel : normAmp (L • f) ≤ N := by
    apply normAmp_le_of_component_le hf' (hfW' 17)
    intro k j
    change ‖(L • f) k j‖ ≤ ‖(labelWeight 17 k : ℂ) * (L • f) k j‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (labelWeight_nonneg 17 k)]
    exact le_mul_of_one_le_left (norm_nonneg _) (labelWeight_ge_one _ _)
  obtain ⟨hW,hWeights⟩ := hHard i hi
  obtain ⟨hg,hg₁,hgf,hgN,hg₁N⟩ := hWeights hf' hfW'
  obtain ⟨y,hy,hyN⟩ := hShift hw (by positivity : 0 ≤ (L^8)⁻¹) hW hf' (hfW' 1)
    hg hg₁ hgf hz
  refine (newton_hard_threshold x d F a start i S hFree hL hw hy).trans (hyN.trans ?_)
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (hRate N (Real.sqrt_nonneg _) hN)) (norm_nonneg _)
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg₁N hC.le))
    (mul_le_mul hLabel hgN (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end QG.Scalar.Fields
