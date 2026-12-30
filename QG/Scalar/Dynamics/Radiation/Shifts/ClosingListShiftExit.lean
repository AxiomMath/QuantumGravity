import QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftNormal
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftLeakage
import QG.Scalar.Dynamics.Radiation.Shifts.PlacedHistory
import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeHigh

/-! A capped exit estimate implies the maximal shifted word graph. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- Physical exit caps with a fixed (5/3) energy order and arbitrary
subpower loss and norm precision. -/
def ShiftExitCost (x : Realized c) (U : ℝ → ℝ → Unitary x.H x.H) : Prop :=
  ∀ δ N : ℝ, 0 < δ → 0 < N → ∀ᶠ L : ℝ in atTop, ∀ {t A T : ℝ},
    |t| ≤ 1 → 1+L*t^2 ≤ A → 1 ≤ T → ∀ v, x.F.energy.P (Iic A) v = v →
    ∃ z, x.F.energy.P (Iic (((L*T)^δ*A)^(5/3:ℝ))) z = z ∧
      ‖U L t v-z‖ ≤ (L*T)^(-N)*‖v‖

theorem ShiftNormalCost.exit {U : ℝ → ℝ → Unitary x.H x.H}
    (h : ShiftNormalCost x U) : ShiftExitCost x U := by
  intro δ N hδ hN
  filter_upwards [eventually_ge_atTop (1:ℝ), h δ N hδ hN] with L hL hCost
  intro t A T ht hA hT v hv
  obtain ⟨z, hz, _, hzErr⟩ := hCost ht hA hT v hv
  have hB : 1 ≤ L*T := one_le_mul_of_one_le_of_one_le hL hT
  have hs : 0 ≤ L*t^2 := mul_nonneg (zero_le_one.trans hL) (sq_nonneg _)
  have hCap : 1 ≤ (L*T)^δ*A :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hB hδ.le) (by linarith)
  have hCapPow : (L*T)^δ*A ≤ ((L*T)^δ*A)^(5/3:ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hCap (by norm_num : (1:ℝ) ≤ 5/3)
  refine ⟨z, ?_, hzErr⟩
  have h := outer_projection_of_subset x.F.energy measurableSet_Iic measurableSet_Iic
    (Iic_subset_Iic.mpr hCapPow) z
  rwa [hz] at h

theorem ShiftExitCost.shifted {U : ℝ → ℝ → Unitary x.H x.H}
    (h : ShiftExitCost x U) (m ζ : ℝ) (hm : 0 < m) (hζ : 0 < ζ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, |t| ≤ 1 →
      ShiftedWord x.F.energy (U L t) (L*t^2) m (C*L^ζ) := by
  let p := 5*m/3
  let N := p+1
  let δ := min 1 (ζ/p)
  have hp : 0 < p := by dsimp only [p]; positivity
  have hN : p < N := by dsimp only [N]; linarith
  have hδ : 0 < δ := lt_min one_pos (div_pos hζ hp)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδζ : δ*p ≤ ζ := (le_div_iff₀ hp).mp (min_le_right _ _)
  let E := x.F.energy
  obtain ⟨K, hK, hLeak⟩ := shiftedWord_of_leakage E (freeOrbit x.F c.quantum).positive hm hN
  have hK₀ := zero_le_one.trans hK
  refine ⟨K, hK₀, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), h δ N hδ (hp.trans hN)] with L hL hCost
  intro t ht
  let s := L*t^2
  let D := (L^δ)^(5/3:ℝ)
  have hL₀ := zero_le_one.trans hL
  have hs : 0 ≤ s := mul_nonneg hL₀ (sq_nonneg _)
  have hD : 1 ≤ D := Real.one_le_rpow (Real.one_le_rpow hL hδ.le) (by norm_num)
  have hOut := hLeak (s := s) (C := 1) (D := D) hs le_rfl hD (U L t)
  have hOut := hOut (by
    intro A T hA hT v hv
    have hA₀ : 0 ≤ A := by linarith
    have hT₀ := zero_le_one.trans hT
    let B := D * (A*T)^(5/3:ℝ)
    let b := ((L*T)^δ*A)^(5/3:ℝ)
    obtain ⟨z, hz, hzErr⟩ := hCost ht hA hT v hv
    have hbB : b ≤ B := by
      dsimp only [b, B, D]
      rw [← Real.mul_rpow (Real.rpow_nonneg hL₀ _) (mul_nonneg hA₀ hT₀)]
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      rw [Real.mul_rpow hL₀ hT₀]
      calc
        _ = L^δ*(A*T^δ) := by ring
        _ ≤ L^δ*(A*T) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT hδ₁) hA₀)
          (Real.rpow_nonneg hL₀ _)
    have hFix : E.P (Iic B) z = z := by
      have hProj := outer_projection_of_subset E measurableSet_Iic measurableSet_Iic
        (Iic_subset_Iic.mpr hbB) z
      rwa [hz] at hProj
    have hZero : E.P (Ioi B) z = 0 := by
      have hComp := outer_projection_compl E (measurableSet_Iic (a := B)) z
      rw [compl_Iic, hFix] at hComp
      exact add_left_cancel (hComp.trans (add_zero z).symm)
    have hDecay : (L*T)^(-N) ≤ T^(-N) :=
      Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hT)
        (le_mul_of_one_le_left hT₀ hL) (neg_nonpos.mpr (hp.trans hN).le)
    have hProj := (fromSpectral E).contract (measurableSet_Ioi (a := B)) (U L t v-z)
    change ‖E.P (Ioi B) (U L t v-z)‖ ≤ ‖U L t v-z‖ at hProj
    rw [map_sub, hZero, sub_zero] at hProj
    simpa only [one_mul] using
      (hProj.trans (hzErr.trans (mul_le_mul_of_nonneg_right hDecay (norm_nonneg _)))))
  intro v y hy
  obtain ⟨z, hz, hzN⟩ := hOut v y hy
  refine ⟨z, hz, hzN.trans ?_⟩
  have hPower : D^m ≤ L^ζ := by
    dsimp only [D]
    rw [← Real.rpow_mul (Real.rpow_nonneg hL₀ _), ← Real.rpow_mul hL₀]
    exact Real.rpow_le_rpow_of_exponent_le hL
      ((show δ*(5/3*m) = δ*p by dsimp only [p]; ring).le.trans hδζ)
  rw [mul_one]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPower hK₀) (norm_nonneg _)

theorem physicalShift_of_placed (w : Field x) (f : Factors x)
    (hP : ∀ p : ℝ, 0 < p → QG.Scalar.Integration.PowerOrderOn x.F.energy f.particle univ p p ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.particle.symm univ p p)
    (h : ∀ {d}, closing c d → ShiftExitCost x (placedExit w f d)) : PhysicalShift w := by
  intro d hd m ζ hm hζ
  let E := x.F.energy
  let p := 5*m/3
  have hp : 0 < p := by dsimp only [p]; positivity
  obtain ⟨C, hC, hExit⟩ := (h hd).shifted m ζ hm hζ
  obtain ⟨A, hA, hForward⟩ := (hP m hm).1
  obtain ⟨B, hB, hReverse⟩ := (hP p hp).2
  let Q := 2^p*(B+1)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  refine ⟨A*C*Q, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), hExit] with L hL hExit
  intro t ht v y hy
  let s := L*t^2
  have hs : 0 ≤ s := mul_nonneg (zero_le_one.trans hL) (sq_nonneg _)
  have hInv := sharp_retained_shifted_power_of_power (freeOrbit x.F c.quantum).positive
    hs hp.le hB f.particle.symm (fun v y hy => hReverse v (mem_univ _) y hy)
  obtain ⟨u, hu, huN⟩ := hInv v y ((impulseShiftedEnergy_graph E s p v y).mpr hy)
  obtain ⟨a, ha, haN⟩ := hExit t ht _ _ ((impulseShiftedEnergy_graph E s p _ _).mp hu)
  obtain ⟨z, hz, hzN⟩ := hForward _ (mem_univ _) _ ha
  simp only [placedExit, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply] at hz
  refine ⟨z, hz, hzN.trans ?_⟩
  calc
    _ ≤ A * ((C*L^ζ) * (Q*‖y‖)) := mul_le_mul_of_nonneg_left
      (haN.trans (mul_le_mul_of_nonneg_left huN (by positivity))) hA
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
