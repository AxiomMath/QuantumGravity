import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleColumn
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftReached

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_add bound_enlarge)
open private boundedAdd from QG.Spectral.Continuous
open private softReached_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftReached
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private reached_projection_contract from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry

set_option autoImplicit false

/-- The clock gain in norm holds at every fixed graph order when all
higher orders are controlled at the moving incident scale. -/
theorem ScaleColumn.clock {H : Hilbert} {E : Spectrum H} {s : ResponseScale} {u : ℕ → H.E}
    (h : ScaleColumn E s 1 u) (hE : E.nonnegative)
    (hNorm : ∀ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop,
      ‖u n‖ ≤ C * (s.L n)^ε * s.clock n) :
    ScaleColumn E s s.clock u := by
  refine ⟨s.clock_nonneg, ?_⟩
  intro m ε hε
  let η := (ε / 2) / ((m : ℝ) + 1)
  have hη : 0 < η := div_pos (half_pos hε) (by positivity)
  have hηm : η * (m : ℝ) ≤ ε / 2 := by
    calc
      _ ≤ η * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hη.le
      _ = _ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_ge ((m : ℝ) + 2 / η)
  have hmk : m ≤ k := Nat.cast_le.mp ((le_add_of_nonneg_right (by positivity)).trans hk)
  have hGapₘ : 2 ≤ η * ((k : ℝ) - (m : ℝ)) := by
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp (by linarith)
  obtain ⟨C, hC, hSmall⟩ := hNorm (ε / 2) (half_pos hε)
  obtain ⟨D, hD, hLarge⟩ := h.2 k ε hε
  refine ⟨(2 : ℝ)^m * C + D, by positivity, ?_⟩
  filter_upwards [s.large.eventually_ge_atTop 1, s.band, hSmall, hLarge]
    with n hL hn hSmall hLarge j hj
  let L := s.L n
  let R := s.R n
  let B := D * L^ε
  let r := R * L^η
  let I := Icc (0 : ℝ) r
  let v := u n
  have hR : 1 ≤ R := hn.1
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le hR (Real.one_le_rpow hL hη.le)
  have hI : MeasurableSet I := measurableSet_Icc
  have hSplit : E.P I v + E.P Iᶜ v = v := by
    have hInd : ind I + ind Iᶜ = (1 : ℝ → ℂ) := by
      funext e
      by_cases he : e ∈ I <;> simp [ind, he]
    rw [← boundedInd E hI, ← boundedInd E hI.compl,
      ← boundedAdd E (indBB hI) (indBB hI.compl), hInd, boundedOne]
  have hSupport : ∀ᵐ e ∂E.law (E.P I v), e ≤ r := by
    rw [projLaw E hI]
    exact (ae_restrict_mem hI).mono fun _ he => he.2
  have hRadius : (1 + r) ^ (j : ℝ) ≤ R^j * ((2 : ℝ)^m * L^(ε / 2)) := by
    rw [Real.rpow_natCast]
    have hηj : η * (j : ℝ) ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hη.le).trans hηm
    calc
      _ ≤ (2 * r)^j := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = R^j * ((2 : ℝ)^j * L^(η * (j : ℝ))) := by
        dsimp only [r]
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (L^η) j, ← Real.rpow_mul hL₀.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_right₀ (by norm_num) hj)
          (Real.rpow_le_rpow_of_exponent_le hL hηj) (Real.rpow_nonneg hL₀.le _) (by positivity))
        (pow_nonneg hR₀ _)
  have hLow : E.graphBound j (E.P I v) (R^j * ((2 : ℝ)^m * C * L^ε * s.clock n)) := by
    apply bound_enlarge (positivePower_of_upper_support E hE (Nat.cast_nonneg j)
      (zero_le_one.trans hr) hSupport)
    have hNormLow : ‖E.P I v‖ ≤ C * L^(ε / 2) * s.clock n :=
      (reached_projection_contract E hI v).trans hSmall
    calc
      _ ≤ (R^j * ((2 : ℝ)^m * L^(ε / 2))) * (C * L^(ε / 2) * s.clock n) :=
        mul_le_mul hRadius hNormLow (norm_nonneg _) (by positivity)
      _ = _ := by
        have hLoss : L^(ε / 2) * L^(ε / 2) = L^ε := by
          rw [← Real.rpow_add hL₀, add_halves]
        rw [← hLoss]
        ring
  have hClockLower : L^(-2 : ℝ) ≤ s.clock n := by
    rw [Real.rpow_neg hL₀.le, Real.rpow_two, ← one_div]
    exact div_le_div_of_nonneg_right (one_le_pow₀ hR) (sq_nonneg L)
  have hGap : 2 ≤ η * ((k : ℝ) - (j : ℝ)) :=
    hGapₘ.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_le.mpr hj) _) hη.le)
  have hB : 0 ≤ B := mul_nonneg hD (Real.rpow_nonneg hL₀.le _)
  have hTop : E.graphBound k v (B * R^k) := by
    rw [mul_comm B (R^k)]
    simpa only [Pi.one_apply, mul_one] using hLarge k le_rfl
  have hTail : E.graphBound j (E.P Iᶜ v) (R^j * (D * L^ε * s.clock n)) := by
    apply bound_enlarge (softReached_tail E hE hL hR hB (hj.trans hmk) hGap hTop)
    calc
      _ ≤ s.clock n * B * R^j := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hClockLower hB) (pow_nonneg hR₀ _)
      _ = _ := by dsimp only [B]; ring
  have hSum := bound_add hLow hTail
  rw [hSplit] at hSum
  apply bound_enlarge hSum
  change R^j * ((2 : ℝ)^m * C * L^ε * s.clock n) + R^j * (D * L^ε * s.clock n) ≤
    R^j * ((((2 : ℝ)^m * C + D) * L^ε) * s.clock n)
  exact le_of_eq (by ring)

end QG.Scalar.Fields
