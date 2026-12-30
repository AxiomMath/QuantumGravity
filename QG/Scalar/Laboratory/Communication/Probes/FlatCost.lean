import QG.Scalar.Fields.SplitStress.LabSplitOrdinaryApplied
import QG.Scalar.Laboratory.Communication.Probes.CutPrice

/-! Cut prices for a flat-frame pair with an ordinary part and an applied residual. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral
open Canonical.AppliedStress (fifth weight)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

theorem flat_cost {c : Constants} {x : Realized c} (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (r : Space3) (j : Index)
    (C : ℕ → fifth x →ₗ[ℂ] x.H.E) (W : ℕ → Op x.H)
    (identity : ∀ (v : fifth x) y, Graph (x.F.energy.power 3) (x.J.symm v.val) y →
      ∀ (n : ℕ) (u : x.H.E), ⟪u, x.J.symm (C n v)⟫_ℂ =
        labSplitOrdinaryForm S c R 1 0 j ρ r n u (x.J.symm v.val) + ⟪u, W n y⟫_ℂ)
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (bound : ∀ n, ‖W n‖ ≤ M)
    (limit : ∀ v y z : x.H.E, Graph ((S.fock c.hbar).energy.power 3) v y →
      Graph ((S.jointEnergy c.hbar 1).power 5) v z →
      ∃ w, Tendsto (fun n => W n y) atTop (𝓝 w) ∧
        (2 ≤ ρ → ‖w‖ ≤ B * ρ^(-3:ℤ) * (1 + Real.log ρ)^B * ‖z‖)) :
    CutPrice (x := x) ρ (|32 * labSplitOrdinaryJointPrice c R 1| + 32*B)
      (|32 * labSplitOrdinaryJointPrice c R ρ| + M)
      (|labSplitOrdinaryEnergyPrice c R ρ| + M) C := by
  intro v
  let u := x.J.symm v.val
  let e := x.F.energy.power 5 ⟨u, v.property.2⟩
  let b := x.F.number.power 5 ⟨u, v.property.1⟩
  have he : Graph ((S.fock c.hbar).energy.power (5 : ℕ)) u e := by
    rw [← hF, Nat.cast_ofNat]
    exact ⟨v.property.2, rfl⟩
  have hb : Graph ((S.fock c.hbar).number.power (5 : ℕ)) u b := by
    rw [← hF, Nat.cast_ofNat]
    exact ⟨v.property.1, rfl⟩
  obtain ⟨q, hq, hqNorm⟩ := rareReturn_incident_joint_of_marginal_graphs S c.quantum 5 he hb
  have hqWeight : ‖q‖ ≤ 32 * weight x v := by
    refine hqNorm.trans_eq ?_
    change (2 : ℝ) ^ 5 * (‖e‖ + ‖b‖) = 32 * (‖b‖ + ‖e‖)
    ring
  obtain ⟨y, hy, hyNorm⟩ := powerMono (S.energyScale c.quantum).nonnegative
    (by norm_num : ((3 : ℕ) : ℝ) ≤ (5 : ℕ)) he
  have hyGraph : Graph (x.F.energy.power 3) u y := by
    rw [hF]
    simpa only [Nat.cast_ofNat] using hy
  have hyWeight : ‖y‖ ≤ weight x v := hyNorm.trans (le_add_of_nonneg_left (norm_nonneg b))
  have hw : 0 ≤ weight x v := add_nonneg (norm_nonneg _) (norm_nonneg _)
  obtain ⟨w, hwlim, hwwide⟩ := limit u y q (by simpa only [Nat.cast_ofNat] using hy) hq
  obtain ⟨A, z, hentry, hlim, hcut, hwide, henergy⟩ :=
    labSplitOrdinary_applied S hF R 1 0 j hρ r Matrix.PosDef.one
      (fun k l => by norm_num) v
  have hC (n : ℕ) : C n v = A n + x.J (W n y) := by
    apply x.J.symm.injective
    rw [map_add, LinearIsometryEquiv.symm_apply_apply]
    apply ext_inner_left ℂ
    intro t
    rw [identity v y hyGraph n t, inner_add_right, hentry]
  have hRlim : Tendsto (fun n => x.J (W n y)) atTop (𝓝 (x.J w)) :=
    (x.J.continuous.tendsto w).comp hwlim
  have hRcut (n : ℕ) : ‖x.J (W n y)‖ ≤ M * ‖y‖ := by
    rw [x.J.norm_map]
    exact (W n).le_of_opNorm_le (bound n) y
  have hREnergy : ‖x.J w‖ ≤ M * ‖y‖ := le_of_tendsto hRlim.norm (.of_forall hRcut)
  refine ⟨z + x.J w, (hlim.add hRlim).congr (fun n => (hC n).symm), ?_, ?_, ?_⟩
  · intro n
    have hA : ‖A n‖ ≤ |32 * labSplitOrdinaryJointPrice c R ρ| * weight x v := calc
      _ ≤ labSplitOrdinaryJointPrice c R ρ * (32 * weight x v) := hcut n
      _ = (32 * labSplitOrdinaryJointPrice c R ρ) * weight x v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) hw
    rw [hC n]
    exact (norm_add_le _ _).trans ((add_le_add hA
      ((hRcut n).trans (mul_le_mul_of_nonneg_left hyWeight hM))).trans_eq (add_mul _ _ _).symm)
  · intro hρ₂
    let D := |32 * labSplitOrdinaryJointPrice c R 1| + 32 * B
    let P := ρ ^ (-3 : ℤ) * (1 + Real.log ρ) ^ D * weight x v
    have hD : 0 ≤ D := add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) hB)
    have hBD : B ≤ D := (le_mul_of_one_le_left hB (by norm_num : (1 : ℝ) ≤ 32)).trans
      (le_add_of_nonneg_left (abs_nonneg _))
    have hρ₁ : 1 ≤ ρ := (by norm_num : (1 : ℝ) ≤ 2).trans hρ₂
    have hwidth : 0 ≤ ρ ^ (-3 : ℤ) := zpow_nonneg hρ.le _
    have hlog : 1 ≤ 1 + Real.log ρ := le_add_of_nonneg_right (Real.log_nonneg hρ₁)
    have hPower (d : ℝ) (hd : d ≤ D) : ρ ^ (-3 : ℤ) * (1 + Real.log ρ) ^ d * weight x v ≤ P :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlog hd) hwidth) hw
    have hA : ‖z‖ ≤ |32 * labSplitOrdinaryJointPrice c R 1| * P := calc
      _ ≤ labSplitOrdinaryJointPrice c R 1 * ρ ^ (-3 : ℤ) * (32 * weight x v) := hwide hρ₁
      _ = (32 * labSplitOrdinaryJointPrice c R 1) * (ρ ^ (-3 : ℤ) * weight x v) := by ring
      _ ≤ |32 * labSplitOrdinaryJointPrice c R 1| * (ρ ^ (-3 : ℤ) * weight x v) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hwidth hw)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [Real.rpow_zero, mul_one] using hPower 0 hD) (abs_nonneg _)
    have hR : ‖x.J w‖ ≤ (32 * B) * P := calc
      _ = ‖w‖ := x.J.norm_map w
      _ ≤ B * ρ ^ (-3 : ℤ) * (1 + Real.log ρ) ^ B * ‖q‖ := hwwide hρ₂
      _ ≤ B * ρ ^ (-3 : ℤ) * (1 + Real.log ρ) ^ B * (32 * weight x v) :=
        mul_le_mul_of_nonneg_left hqWeight
          (mul_nonneg (mul_nonneg hB hwidth) (Real.rpow_nonneg (zero_le_one.trans hlog) _))
      _ = (32 * B) * (ρ ^ (-3 : ℤ) * (1 + Real.log ρ) ^ B * weight x v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hPower B hBD) (mul_nonneg (by norm_num) hB)
    calc
      _ ≤ ‖z‖ + ‖x.J w‖ := norm_add_le _ _
      _ ≤ |32 * labSplitOrdinaryJointPrice c R 1| * P + (32 * B) * P := add_le_add hA hR
      _ = D * P := (add_mul _ _ _).symm
      _ = _ := by simp only [D, P, mul_assoc]
  · intro y' hy'
    have hA : ‖z‖ ≤ |labSplitOrdinaryEnergyPrice c R ρ| * ‖y'‖ :=
      (henergy y' hy').2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
    have hR : ‖x.J w‖ ≤ M * ‖y'‖ := graphUnique hyGraph hy' ▸ hREnergy
    exact (norm_add_le _ _).trans ((add_le_add hA hR).trans_eq (add_mul _ _ _).symm)

end QG.Scalar.Measurements.Laboratory
