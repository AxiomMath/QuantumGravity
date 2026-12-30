import QG.Scalar.Scattering.RadialRegistration
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadSequence

/-! The free energy and the two remainders in the raw time graph. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

/-- The rapid norm of the last remainder offsets its polynomial graph cost
at twice the requested order. -/
theorem high_time_price {c : Constants} {L R D : ℕ → ℝ}
    {v w : ℕ → (base c).H.E} (hL : Tendsto L atTop atTop)
    (hv : BroadInputs (base c) L R D v)
    (hw : BroadInputs (base c) L R (fun n => L n^(-1+1/64:ℝ) * R n * D n) w)
    (m j : ℕ) :
    let E := (base c).F.energy
    ∀ᶠ n in atTop, m = 0 ∨ R n = 1 →
      ∃ e, Graph E.operator (v n) e ∧
        ∀ r : (base c).H.E, ‖r‖ ≤ 3 * ((L n)^(j+4))⁻¹ * D n →
          E.graphBound (↑(2*m : ℕ)) r ((L n)^j * D n) →
          E.graphBound m ((L n)⁻¹ • e + w n + r) (L n^(-31/32:ℝ) * R n * D n) := by
  let E := (base c).F.energy
  have hE : E.nonnegative := (freeOrbit (base c).F c.quantum).positive
  have hGrowth := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/64)).comp hL).eventually_ge_atTop 6
  filter_upwards [hv.1, hv.2 1, hv.2 (m+1), hw.2 m, hL.eventually_ge_atTop 1, hGrowth]
    with n hRange hOne hTop hW hL₁ hSix
  intro hBand
  have hL₀ : 0 < L n := zero_lt_one.trans_le hL₁
  have hR : 0 ≤ R n := zero_le_one.trans hRange.1
  have hD : 0 ≤ D n := (norm_nonneg _).trans hRange.2.2
  have hRm : (R n)^m = 1 := by
    rcases hBand with rfl | hOne
    · exact pow_zero _
    · rw [hOne, one_pow]
  have hRNext : (R n)^(m+1) = R n := by rw [pow_succ, hRm, one_mul]
  obtain ⟨s, hs, _⟩ := hOne
  rw [Nat.cast_one] at hs
  let e := s - v n
  have he : Graph E.operator (v n) e :=
    (powerOne E _ _).mp (by simpa only [e, sub_add_cancel] using hs)
  obtain ⟨u, hu, huN⟩ := hTop
  have hDom : ∀ᵐ x ∂E.law (v n),
      ‖(powerSymbol m * freq) x‖ ≤ 1 * ‖powerSymbol (↑(m+1 : ℕ)) x‖ := by
    filter_upwards [positiveAE hE (v n)] with x hx
    have hx₀ : 0 < 1 + x := by positivity
    rw [Nat.cast_succ, Pi.mul_apply, norm_mul, one_mul]
    simp only [freq, powerSymbol, Complex.norm_real, Real.norm_of_nonneg hx,
      Real.norm_of_nonneg (Real.rpow_nonneg hx₀.le _)]
    rw [Real.rpow_add hx₀, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  obtain ⟨a, ha, haN⟩ := graphOfDomination ((powerMeas m).mul freqMeas)
    (powerMeas (↑(m+1 : ℕ))) hu zero_le_one hDom
  have hea : Graph (E.power m) e a := (graphProduct freqMeas (powerMeas m) he).mpr ha
  refine ⟨e, he, ?_⟩
  intro r hr hrTop
  obtain ⟨b, hb, hbN⟩ := hW
  obtain ⟨z, hz, hzN⟩ := hrTop
  obtain ⟨q, hq, hqN⟩ := powerMidpoint hE (Nat.cast_nonneg (2*m))
    ((powerZero E r r).mpr rfl) hz
  rw [show (0 + (↑(2*m : ℕ) : ℝ))/2 = (m:ℝ) by push_cast; ring] at hq
  have hMid : ‖q‖ ≤ 2 * ((L n)^2)⁻¹ * D n := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    calc
      _ ≤ ‖r‖ * ‖z‖ := hqN
      _ ≤ (3 * ((L n)^(j+4))⁻¹ * D n) * ((L n)^j * D n) :=
        mul_le_mul hr hzN (norm_nonneg _) (by positivity)
      _ = 3 * (((L n)^2)⁻¹ * D n)^2 := by
        rw [pow_add]
        field_simp [hL₀.ne', pow_ne_zero j hL₀.ne']
      _ ≤ _ := by nlinarith [sq_nonneg (((L n)^2)⁻¹ * D n)]
  have hInv : (L n)⁻¹ ≤ L n^(-1+1/64:ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  have hInvSq : ((L n)^2)⁻¹ ≤ L n^(-1+1/64:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hL₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  let B := L n^(-1+1/64:ℝ) * R n * D n
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have haScaled : ‖(L n)⁻¹ • a‖ ≤ 2 * B := by
    rw [one_mul] at haN
    rw [hRNext] at huN
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (L n)⁻¹ * (2 * D n * R n) := mul_le_mul_of_nonneg_left (haN.trans huN) (by positivity)
      _ ≤ L n^(-1+1/64:ℝ) * (2 * D n * R n) :=
        mul_le_mul_of_nonneg_right hInv (by positivity)
      _ = _ := by dsimp only [B]; ring
  have hbScaled : ‖b‖ ≤ 2 * B := by
    simpa only [hRm, mul_one, B] using hbN
  have hqScaled : ‖q‖ ≤ 2 * B := by
    refine hMid.trans ?_
    calc
      _ ≤ 2 * L n^(-1+1/64:ℝ) * D n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInvSq (by norm_num)) hD
      _ ≤ (2 * L n^(-1+1/64:ℝ)) * R n * D n :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hRange.1) hD
      _ = _ := by dsimp only [B]; ring
  have haGraph : Graph (E.power m) ((L n)⁻¹ • e) ((L n)⁻¹ • a) := by
    simpa only [Complex.coe_smul] using
      graphMem.mpr ((E.power m).graph.smul_mem ((L n)⁻¹ : ℝ) (graphMem.mp hea))
  refine ⟨(L n)⁻¹ • a + b + q, graphMem.mpr ((E.power m).graph.add_mem
    ((E.power m).graph.add_mem (graphMem.mp haGraph) (graphMem.mp hb)) (graphMem.mp hq)), ?_⟩
  calc
    _ ≤ (‖(L n)⁻¹ • a‖ + ‖b‖) + ‖q‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (2 * B + 2 * B) + 2 * B := add_le_add (add_le_add haScaled hbScaled) hqScaled
    _ = 6 * B := by ring
    _ ≤ L n^(1/64:ℝ) * B := mul_le_mul_of_nonneg_right hSix hB
    _ = _ := by
      dsimp only [B]
      rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hL₀]
      norm_num

end QG.Scalar.Fields
