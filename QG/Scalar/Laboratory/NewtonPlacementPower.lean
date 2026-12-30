import QG.Spectral.Core

/-! Spectral power control under a rapidly small placement difference. -/

noncomputable section

open Filter

namespace QG.Scalar.Laboratory

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false

/-- Interpolating the placement difference between orders zero and 32
preserves the order-16 growth bound. -/
theorem newton_placement_power {H : Hilbert} {E : Spectrum H}
    {P : Unitary H H} (hE : E.nonnegative) (hP : GraphControl E P)
    (u : ℝ → H.E)
    (hp : ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      E.graphBound m (u L) (C * L^m))
    (hr : ∀ m : ℕ, ∀ᶠ L : ℝ in atTop,
      ‖P (u L) - u L‖ ≤ (L^m)⁻¹) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      E.graphBound 16 (P (u L)) (C * L^16) := by
  obtain ⟨q, D, _, hD, hControl⟩ := hP 32 (by norm_num)
  let m := max 32 ⌈q⌉₊
  have hqm : q ≤ (m : ℝ) :=
    (Nat.le_ceil q).trans (Nat.cast_le.mpr (le_max_right _ _))
  have h32m : (32 : ℝ) ≤ m := by
    exact_mod_cast (le_max_left 32 ⌈q⌉₊)
  obtain ⟨A, hA, hAevent⟩ := hp m
  obtain ⟨B, hB, hBevent⟩ := hp 16
  let K := D * A + A
  have hK : 0 ≤ K := add_nonneg (mul_nonneg hD.le hA) hA
  refine ⟨B + Real.sqrt K, add_nonneg hB (Real.sqrt_nonneg _), ?_⟩
  filter_upwards [hAevent, hBevent, hr m, eventually_ge_atTop (1 : ℝ)] with L hAm hB16 hR hL
  obtain ⟨v, hv, hvNorm⟩ := hAm
  obtain ⟨w, hw, hwNorm⟩ := hB16
  obtain ⟨a, ha, haNorm⟩ := powerMono hE hqm hv
  obtain ⟨b, hb, hbNorm⟩ := powerMono hE h32m hv
  have hPlaced := hControl ⟨u L, ha.choose⟩
  have haValue : E.power q ⟨u L, ha.choose⟩ = a := ha.choose_spec
  rw [haValue] at hPlaced
  obtain ⟨c, hc, hcNorm⟩ := hPlaced
  have hDiff32 : Graph (E.power 32) (P (u L) - u L) (c - b) := graphSub hc hb
  have hDiffNorm : ‖c - b‖ ≤ K * L^m := calc
    ‖c - b‖ ≤ ‖c‖ + ‖b‖ := norm_sub_le _ _
    _ ≤ D * (A * L^m) + A * L^m :=
      add_le_add (hcNorm.trans (mul_le_mul_of_nonneg_left (haNorm.trans hvNorm) hD.le))
        (hbNorm.trans hvNorm)
    _ = K * L^m := by simp only [K, add_mul, mul_assoc]
  have hDiff0 : Graph (E.power 0) (P (u L) - u L) (P (u L) - u L) :=
    (powerZero E _ _).mpr rfl
  obtain ⟨r, hrGraph, hrSq⟩ := powerMidpoint hE (by norm_num : (0 : ℝ) ≤ 32) hDiff0 hDiff32
  norm_num at hrGraph
  have hLpow : 0 < L^m := pow_pos (zero_lt_one.trans_le hL) _
  have hrNorm : ‖r‖ ≤ Real.sqrt K := by
    apply Real.le_sqrt_of_sq_le
    calc
      ‖r‖^2 ≤ ‖P (u L) - u L‖ * ‖c - b‖ := hrSq
      _ ≤ (L^m)⁻¹ * (K * L^m) :=
        mul_le_mul hR hDiffNorm (norm_nonneg _) (inv_nonneg.mpr hLpow.le)
      _ = K := by rw [mul_comm K, ← mul_assoc, inv_mul_cancel₀ hLpow.ne', one_mul]
  have hSum : Graph (E.power 16) (P (u L) - u L + u L) (r + w) :=
    graphMem.mpr ((E.power 16).graph.add_mem (graphMem.mp hrGraph) (graphMem.mp hw))
  rw [sub_add_cancel] at hSum
  refine ⟨r + w, hSum, ?_⟩
  calc
    ‖r + w‖ ≤ ‖r‖ + ‖w‖ := norm_add_le _ _
    _ ≤ Real.sqrt K * L^16 + B * L^16 :=
      add_le_add (hrNorm.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_pow₀ hL)))
        hwNorm
    _ = (B + Real.sqrt K) * L^16 := by rw [add_comm B, add_mul]

end QG.Scalar.Laboratory
