import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayVacuum
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

/-! Uniform scale budgets and the high-frequency vacuum criterion for
the local colour estimates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory (newtonLocalVacuum newton_ray_vacuum_iff)
open private broad_radius_log_power from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

private theorem local_budget_exp {C a β : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hβ : 0 < β) (p : ℝ) :
    ∀ᶠ l : ℝ in atTop, C*Real.exp (-a*l^β) ≤ l^(-p) := by
  have hDecay := (tendsto_rpow_atTop hβ).eventually
    ((isLittleO_exp_neg_mul_rpow_atTop ha (-p/β)).bound (inv_pos.mpr hC))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hDecay] with l hl h
  have hBound : ‖Real.exp (-a*l^β)‖ ≤ C⁻¹*‖(l^β)^(-p/β)‖ := h
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg
      (Real.rpow_nonneg hl.le _) _), ← Real.rpow_mul hl.le,
    show β*(-p/β) = -p by field_simp] at hBound
  exact (mul_le_mul_of_nonneg_left hBound hC.le).trans_eq (by
    rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul])

/-- The slow radial schedule leaves all three signed local tails
smaller than any prescribed power on the original scale. -/
theorem broad_local_budget (c : Constants) (W : Windows) (p : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {d u s : ℝ} {K : ℕ},
      l^(99/100 : ℝ) ≤ d → d/16000 ≤ u → s ∈ Icc (64 : ℝ) 128 →
      l^(1/3 : ℝ) ≤ (2 : ℝ)^(K*K) →
        let q := (W.stage (l^5) : ℝ)^(-(23/32) : ℝ)
        let θ := l^(1/10 : ℝ)
        let R := c.mass^2*(s*q)
        2*l^(9/10 : ℝ) ≤ d/16000 ∧ 0 ≤ θ ∧ θ ≤ (2 : ℝ)^(K*K) ∧
          ((2 : ℝ)^(K*K))⁻¹ ≤ R ∧ Real.exp (-(θ*R)/4) ≤ l^(-p) ∧
          4*Real.exp (-d/30000) ≤ l^(-p) ∧
          Real.exp (1*(u-(99999/100000)*(2*u))) ≤ l^(-p) := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hm₂ := pow_pos hm 2
  have hScale : Tendsto (fun l : ℝ => l^5) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hScale.eventually W.slow,
    hScale.eventually (W.unbounded.eventually_ge_atTop (1 : ℕ)),
    hScale.eventually (broad_radius_log_power 1 (by norm_num : (0 : ℝ) < 1/200) zero_lt_one),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9/100)).eventually_ge_atTop 32000,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/12)).eventually_ge_atTop
      ((64*c.mass^2)⁻¹),
    local_budget_exp (C := 1) (a := 16*c.mass^2) (β := 21/256) one_pos
      (mul_pos (by norm_num) hm₂) (by norm_num) p,
    local_budget_exp (C := 4) (a := 1/30000) (β := 99/100) (by norm_num)
      (by norm_num) (by norm_num) p,
    local_budget_exp (C := 1) (a := 1/32000) (β := 99/100) one_pos
      (by norm_num) (by norm_num) p]
    with l hl hSlow hStage hLog hRoom hMass hSquare hBand hActive
  intro d u s K hd hu hs hK q θ R
  have hl₀ := zero_lt_one.trans_le hl
  have hStage₁ : 1 ≤ (W.stage (l^5) : ℝ) := by exact_mod_cast hStage
  have hStageMax : (W.stage (l^5) : ℝ) ≤ l^(1/40 : ℝ) := calc
    _ ≤ 2+Real.log (1+l^5) := by linarith only [hSlow]
    _ ≤ (l^5)^(1/200 : ℝ) := by simpa only [pow_one, one_mul] using hLog
    _ = _ := by rw [← Real.rpow_natCast l 5, ← Real.rpow_mul hl₀.le]; norm_num
  have hq : l^(-(23/1280) : ℝ) ≤ q := calc
    _ = (l^(1/40 : ℝ))^(-(23/32) : ℝ) := by rw [← Real.rpow_mul hl₀.le]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hStage₁) hStageMax (by norm_num)
  have hq₀ := (Real.rpow_pos_of_pos hl₀ (-(23/1280) : ℝ)).le.trans hq
  have hqWeak : l^(-(1/4) : ℝ) ≤ q :=
    (Real.rpow_le_rpow_of_exponent_le hl (by norm_num)).trans hq
  have hR : (64*c.mass^2)*q ≤ R := by
    change (64*c.mass^2)*q ≤ c.mass^2*(s*q)
    rw [mul_comm (64 : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs.1 hq₀) hm₂.le
  have hMassInv : l^(-(1/12) : ℝ) ≤ 64*c.mass^2 := by
    rw [Real.rpow_neg hl₀.le]
    exact (inv_anti₀ (inv_pos.mpr (mul_pos (by norm_num) hm₂)) hMass).trans_eq (inv_inv _)
  have hθ : 0 ≤ θ := Real.rpow_nonneg hl₀.le _
  have hProduct : l^(21/256 : ℝ) ≤ θ*q := calc
    _ = θ*l^(-(23/1280) : ℝ) := by
      dsimp only [θ]
      rw [← Real.rpow_add hl₀]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hq hθ
  have hSquareGain : (16*c.mass^2)*l^(21/256 : ℝ) ≤ θ*R/4 := calc
    _ = ((64*c.mass^2)*l^(21/256 : ℝ))/4 := by ring
    _ ≤ ((64*c.mass^2)*(θ*q))/4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hProduct (by positivity)) (by norm_num)
    _ = θ*((64*c.mass^2)*q)/4 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR hθ) (by norm_num)
  have hD₀ : 0 ≤ d := (Real.rpow_nonneg hl₀.le _).trans hd
  have hU₀ : 0 ≤ u := (div_nonneg hD₀ (by norm_num : (0 : ℝ) ≤ 16000)).trans hu
  refine ⟨?_, hθ, (Real.rpow_le_rpow_of_exponent_le hl (by norm_num)).trans hK, ?_, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16000)).mpr
    calc
      _ = 32000*l^(9/10 : ℝ) := by ring
      _ ≤ l^(9/100 : ℝ)*l^(9/10 : ℝ) :=
        mul_le_mul_of_nonneg_right hRoom (Real.rpow_nonneg hl₀.le _)
      _ = l^(99/100 : ℝ) := by rw [← Real.rpow_add hl₀]; norm_num
      _ ≤ _ := hd
  · calc
      _ ≤ (l^(1/3 : ℝ))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hl₀ _) hK
      _ = l^(-(1/12) : ℝ)*l^(-(1/4) : ℝ) := by
        rw [← Real.rpow_add hl₀, ← Real.rpow_neg hl₀.le]
        norm_num
      _ ≤ (64*c.mass^2)*q :=
        mul_le_mul hMassInv hqWeak (Real.rpow_nonneg hl₀.le _) (by positivity)
      _ ≤ _ := hR
  · have hExp : -(θ*R)/4 ≤ -((16*c.mass^2)*l^(21/256 : ℝ)) := by
      rw [neg_div]
      exact neg_le_neg hSquareGain
    exact (Real.exp_le_exp.mpr hExp).trans (by simpa using hSquare)
  · have hExp : -d/30000 ≤ -(1/30000 : ℝ)*l^(99/100 : ℝ) := calc
      _ = -(1/30000 : ℝ)*d := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_left hd (by norm_num)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by norm_num)).trans hBand
  · have hExp : 1*(u-(99999/100000)*(2*u)) ≤ -(1/32000 : ℝ)*l^(99/100 : ℝ) := calc
      _ = -(49999/50000 : ℝ)*u := by ring
      _ ≤ -(1/2 : ℝ)*u := mul_le_mul_of_nonneg_right (by norm_num) hU₀
      _ ≤ -(1/2 : ℝ)*(d/16000) := mul_le_mul_of_nonpos_left hu (by norm_num)
      _ = -(1/32000 : ℝ)*d := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_left hd (by norm_num)
    exact (Real.exp_le_exp.mpr hExp).trans (by simpa only [one_mul] using hActive)

/-- A shell budget below the square-block threshold excludes every
occupied leg above that threshold. -/
theorem broad_local_vacuum_high (c : Constants) (K : ℕ) {H A : ℝ}
    (hA : H ≤ A) (h : A ≤ c.hbar*(6/(2 : ℝ)^(K*K))) {v : completedHilbert.E}
    (hv : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
      (∑ i, if H < c.hbar*‖k i‖ then c.hbar*‖k i‖ else 0) ≤ A) :
    newtonLocalVacuum K v = v := by
  apply (newton_ray_vacuum_iff K v).mpr
  intro m
  filter_upwards [hv m] with k hk hne i
  by_contra! hi
  have hLeg := mul_lt_mul_of_pos_left hi c.quantum
  have hHit : H < c.hbar*‖k i‖ := (hA.trans h).trans_lt hLeg
  have hSingle := Finset.single_le_sum
    (f := fun j : Fin m => if H < c.hbar*‖k j‖ then c.hbar*‖k j‖ else 0)
    (fun j _ => by
      split
      · exact mul_nonneg c.quantum.le (norm_nonneg (k j))
      · exact le_rfl)
    (Finset.mem_univ i)
  rw [ite_eq_left hHit] at hSingle
  exact hLeg.not_ge ((hSingle.trans (hk hne)).trans h)

end QG.Scalar.Dynamics.Radiation
