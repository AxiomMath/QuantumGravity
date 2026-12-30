import QG.Scalar.Fields.Newton.Activation.HighApproxAlgebra

/-! Transfer of the Taylor polynomial on the original laboratory column. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Constants}
local notation "Core" => movingEnergyCore (completedSectors.jointEnergy c.hbar 1)
local notation "EndJ" => Module.End ℂ Core
local notation "LabOp" => Op completedHilbert

variable {I : Set ℝ} {L : ℕ → ℝ} {y : ℕ → ℝ → Amp} {k : ℕ}

/-- Each power of a first-order operator gains its full power of the scaled radius. -/
theorem HighOrder.pow {A : ℕ → ℝ → EndJ} (hA : HighOrder c I L 1 A)
    (hL : Tendsto L atTop atTop) (j : ℕ) : HighOrder c I L j (fun n s => (A n s)^j) := by
  induction j with
  | zero =>
      simpa only [pow_zero] using (HighOrder.one (c := c) (I := I) hL)
  | succ j ih =>
      simpa only [pow_succ] using ih.mul hA hL

private theorem high_dated_approx_pow {Y : ℕ → ℝ → LabOp} {A : ℕ → ℝ → EndJ}
    (h : HighDatedApprox c I L y Y k A) (hA : HighOrder c I L 1 A)
    (hL : Tendsto L atTop atTop)
    (hY : ∀ η > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ I, ‖Y n s‖ ≤ (L n)^η)
    (j : ℕ) : HighDatedApprox c I L y (fun n s => (Y n s)^j) k (fun n s => (A n s)^j) := by
  induction j with
  | zero =>
      simpa only [pow_zero, Complex.ofReal_one, one_smul] using
        HighDatedApprox.scalar (c := c) (I := I) (y := y) (k := k) (fun _ _ => 1) hL
  | succ j ih =>
      have hB := (hA.pow hL j).lower (Nat.zero_le j) hL
      simpa only [pow_succ'] using h.mul ih hL hY hB

private theorem high_dated_approx_sum {Y : ℕ → ℝ → ℕ → LabOp} {A : ℕ → ℝ → ℕ → EndJ}
    (hL : Tendsto L atTop atTop) (S : Finset ℕ)
    (h : ∀ j ∈ S, HighDatedApprox c I L y (fun n s => Y n s j) k (fun n s => A n s j)) :
    HighDatedApprox c I L y (fun n s => ∑ j ∈ S, Y n s j) k (fun n s => ∑ j ∈ S, A n s j) := by
  induction S using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty, Complex.ofReal_zero, zero_smul] using
        HighDatedApprox.scalar (c := c) (I := I) (y := y) (k := k) (fun _ _ => 0) hL
  | insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      exact (h j (Finset.mem_insert_self ..)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) hL

/-- A Taylor remainder estimated by the first omitted physical power
has the order of that power on each cofinal broad input. -/
theorem high_approx_taylor (hL : Tendsto L atTop atTop)
    {Y : ℕ → ℝ → LabOp} {A : ℕ → ℝ → EndJ} (hk : 3 ≤ k)
    (h : HighDatedApprox c I L y Y k A) (hA : HighOrder c I L 1 A)
    (hY : ∀ η > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ I, ‖Y n s‖ ≤ (L n)^η)
    {T : ℕ → LabOp} {u : ℕ → ℝ → ℕ → ℝ} {C : ℕ → ℝ}
    (hC : subpower atTop L C 0)
    (hTaylor : ∀ᶠ n in atTop, ∀ s ∈ I, (∀ j < k, |u n s j| ≤ C n) ∧
      ∀ w : completedHilbert.E,
        ‖T n w - (∑ j ∈ Finset.range k, u n s j • (Y n s)^j) w‖ ≤ C n * ‖((Y n s)^k) w‖) :
    HighApprox c I L y T k (fun n s => ∑ j ∈ Finset.range k, (u n s j : ℂ) • (A n s)^j) := by
  have hPay (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, |C n| ≤ (L n)^η := by
    simpa only [zero_add] using hC η hη
  have hPow := high_dated_approx_pow h hA hL hY
  have hPoly :
      HighDatedApprox c I L y (fun n s => ∑ j ∈ Finset.range k, u n s j • (Y n s)^j) k
        (fun n s => ∑ j ∈ Finset.range k, (u n s j : ℂ) • (A n s)^j) := by
    refine high_dated_approx_sum hL (Finset.range k) ?_
    intro j hj
    refine (hPow j).smul (a := fun n s => u n s j) (fun η hη => ?_) hL
    filter_upwards [hTaylor, hPay η hη] with n hn hCost
    intro s hs
    exact ((hn s hs).1 j (Finset.mem_range.mp hj)).trans ((le_abs_self _).trans hCost)
  intro φ hφ s hs hy R D v hv ξ hξ
  let ε := ξ/3
  have hε : 0 < ε := div_pos hξ (by norm_num)
  have hTop := hL.comp hφ
  have hColumn := (hA.pow hL k).inputs hL hφ hs hv hε
  filter_upwards [hPoly φ hφ s hs hy R D v hv ε hε, hPow k φ hφ s hs hy R D v hv ε hε,
    hColumn.1, hφ.eventually hTaylor, hφ.eventually (hPay ε hε), hs, hv.1,
    hTop.eventually_gt_atTop 0, ((tendsto_rpow_atTop hε).comp hTop).eventually_ge_atTop 3]
    with n hPn hYn hAn hRn hCn hsn hIn hl hThree
  let l := L (φ n)
  let V : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors l (l • toAmp c (y (φ n) (s n)))
  let b := l^ε
  let g := (l⁻¹ * Real.sqrt (R n))^k
  let w := V (v n).val
  let z := V (((A (φ n) (s n))^k) (v n)).val
  let p := (∑ j ∈ Finset.range k, u (φ n) (s n) j • (Y (φ n) (s n))^j) w
  let q := V ((∑ j ∈ Finset.range k, (u (φ n) (s n) j : ℂ) • (A (φ n) (s n))^j) (v n)).val
  have h₃ : 3 ≤ b := hThree
  have h₁ : 1 ≤ b := le_trans (by norm_num) h₃
  have hd := (norm_nonneg _).trans hIn.2.2
  have hg : 0 ≤ g := by
    have hl' : 0 < l := hl
    dsimp only [g]
    positivity
  have hz : ‖z‖ ≤ b*g*D n := (V.norm_map _).trans_le hAn.2.2
  have hyPow : ‖((Y (φ n) (s n))^k) w‖ ≤ b*g*D n + b*g*D n := calc
    _ = ‖((Y (φ n) (s n))^k) w - z + z‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hYn hz)
  have hC₀ : 0 ≤ C (φ n) :=
    (abs_nonneg _).trans ((hRn (s n) hsn).1 0 (by omega))
  have hRem : ‖T (φ n) w - p‖ ≤ b * (b*g*D n + b*g*D n) :=
    ((hRn (s n) hsn).2 w).trans
      (mul_le_mul ((le_abs_self _).trans hCn) hyPow (norm_nonneg _)
        (hC₀.trans ((le_abs_self _).trans hCn)))
  have hCube : b^3 = l^ξ := by
    dsimp only [b]
    rw [← Real.rpow_mul_natCast (show 0 ≤ l from hl.le)]
    congr 1
    dsimp only [ε]
    push_cast
    ring
  have hFactor : 2*b^2 + b ≤ b^3 := calc
    _ ≤ 2*b^2 + b^2 := add_le_add le_rfl (le_self_pow₀ h₁ (Nat.succ_ne_zero 1))
    _ = 3*b^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h₃ (sq_nonneg b)).trans_eq (by ring)
  change ‖T (φ n) w - q‖ ≤ l^ξ*g*D n
  calc
    _ ≤ ‖T (φ n) w - p‖ + ‖p - q‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ b * (b*g*D n + b*g*D n) + b*g*D n := add_le_add hRem hPn
    _ = (2*b^2 + b)*g*D n := by ring
    _ ≤ _ := by
      rw [← hCube]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFactor hg) hd

end QG.Scalar.Fields
