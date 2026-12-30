import QG.Scalar.Dynamics.Einstein.Rotations.RotationCut

/-! Addition and transport of rotation prices on joint columns. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Radiation
open Scattering.RadialRegistration (base)
open private inverse_scale_column from QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardExpansion

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

/-- A pointwise sum of rotation errors retains the estimates at every inverse power. -/
theorem RotationPrice.triangle {c : Constants} {L : ℕ → ℝ} {a : ℕ → Amp}
    {r s t : ℕ → completedHilbert.E → ℝ} (hL : Tendsto L atTop atTop)
    (hA : RotationPrice c L a r) (hB : RotationPrice c L a s)
    (hTri : ∀ n u, t n u ≤ r n u + s n u) : RotationPrice c L a t := by
  intro v hv p hp
  have hp₁ : 0 < p+1 := by positivity
  filter_upwards [hA v hv (p+1) hp₁, hB v hv (p+1) hp₁, hL.eventually_ge_atTop 2]
    with n hnR hnS hl
  let l := L n
  let y := pulseLabFrame (base c) completedSectors l (a n) (v n)
  have hl₀ : 0 < l := (by norm_num : (0 : ℝ) < 2).trans_le hl
  change t n y ≤ l^(-p)
  calc
    _ ≤ r n y + s n y := hTri _ _
    _ ≤ l^(-(p+1)) + l^(-(p+1)) := add_le_add hnR hnS
    _ = 2 * l^(-(p+1)) := (two_mul _).symm
    _ ≤ l * l^(-(p+1)) := mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hl₀.le _)
    _ = _ := by rw [mul_comm, ← Real.rpow_add_one hl₀.ne']; congr 1; ring

/-- The corrected joint expansion transfers an exit comparison to the incident column. -/
theorem RotationPrice.after {c : Constants} {L : ℕ → ℝ} {a g : ℕ → Amp}
    {U V W : ℕ → Unitary completedHilbert completedHilbert}
    (hL : Tendsto L atTop atTop) (hCut : RotationCut c L a g U)
    (hPrice : RotationPrice c L g (fun n u => ‖V n u - W n u‖)) :
    RotationPrice c L a (fun n u => ‖V n (U n u) - W n (U n u)‖) := by
  let A (n : ℕ) : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors (L n) (a n)
  let B (n : ℕ) : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors (L n) (g n)
  have hTriangle (n : ℕ) (x y : completedHilbert.E) :
      ‖V n x - W n x‖ ≤ ‖V n y - W n y‖ + 2*‖x-y‖ := by
    calc
      _ ≤ ‖V n x - V n y‖ + ‖V n y - W n x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖V n x - V n y‖ + (‖V n y - W n y‖ + ‖W n y - W n x‖) :=
        add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
      _ = _ := by
        simp only [← map_sub, LinearIsometryEquiv.norm_map]
        rw [norm_sub_rev y x]
        ring
  obtain ⟨_, _, hExpansion⟩ := hCut
  obtain ⟨F, _, hForward, _, hExpansion⟩ := hExpansion
  intro v hv p hp
  have hp₂ : 0 < p+2 := by positivity
  obtain ⟨u, hu, hExpansion⟩ := hExpansion v hv (p+2) hp₂
  let w (n : ℕ) := F n (v n) - (L n : ℂ)⁻¹ • u n
  have hw : JointColumn (completedSectors.jointEnergy c.hbar 1) L w :=
    (hForward v hv).sub (inverse_scale_column hL hu)
  filter_upwards [hL.eventually_ge_atTop 2, hExpansion, hPrice w hw (p+2) hp₂]
    with n hl hExpansionₙ hPriceₙ
  have hl₀ : 0 < L n := (by norm_num : (0 : ℝ) < 2).trans_le hl
  have hNear : ‖U n (A n (v n)) - B n (w n)‖ ≤ (L n)^(-(p+2)) := by
    change ‖(B n).symm (U n (A n (v n))) - w n‖ ≤ _ at hExpansionₙ
    calc
      _ = ‖(B n).symm (U n (A n (v n))) - (B n).symm (B n (w n))‖ := by
        rw [← map_sub, LinearIsometryEquiv.norm_map]
      _ ≤ _ := by rwa [LinearIsometryEquiv.symm_apply_apply]
  have hPower : 3 ≤ (L n)^(2 : ℝ) := by
    rw [Real.rpow_two]
    exact (by norm_num : (3 : ℝ) ≤ 2^2).trans (pow_le_pow_left₀ (by norm_num) hl 2)
  change ‖V n (U n (A n (v n))) - W n (U n (A n (v n)))‖ ≤ _
  calc
    _ ≤ ‖V n (B n (w n)) - W n (B n (w n))‖ +
        2*‖U n (A n (v n)) - B n (w n)‖ := hTriangle _ _ _
    _ ≤ (L n)^(-(p+2)) + 2*(L n)^(-(p+2)) :=
      add_le_add hPriceₙ (mul_le_mul_of_nonneg_left hNear (by norm_num))
    _ = 3*(L n)^(-(p+2)) := by ring
    _ ≤ (L n)^(2 : ℝ)*(L n)^(-(p+2)) :=
      mul_le_mul_of_nonneg_right hPower (Real.rpow_nonneg hl₀.le _)
    _ = _ := by rw [← Real.rpow_add hl₀]; congr 1; ring

end QG.Scalar.Dynamics.Einstein
