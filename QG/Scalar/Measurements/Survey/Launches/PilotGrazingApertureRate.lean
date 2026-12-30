import QG.Scalar.Measurements.Survey.Launches.PilotGrazingReciprocalInput

/-! Uniform detuning and power bounds for the normalized reciprocal aperture. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false

/-- The omitted sites stay at least half the scaled lattice radius from
the detuned carrier. The chosen derivative order absorbs the polynomial
costs and leaves one power of the schedule parameter to absorb constants. -/
theorem pilotGrazingApertureRate {δ κ₀ radius : ℝ} (hδ : 0 < δ) (hκ₀ : 0 < κ₀)
    (hB : 0 < radius) (q r : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    let m := 8*(q+r+16)
    ∀ᶠ N : ℕ in atTop, ∀ {cut : ContDiffBump (0 : Space3)}
      {lo hi α U Cgram Agram ε : ℝ} {z κ : Space3},
    PilotGrazingReciprocalInput cut N δ κ₀ radius lo hi α U Cgram Agram ε z κ →
    let D := δ*ε^4
    let K := κ₀*(ε^9)⁻¹
    let S := pilotGrazingReciprocalSites D K radius κ
    let W := radius*K*D^2/2
    1 ≤ W ∧ ∀ ξ : Space3, ‖ξ‖ ≤ 3*D*K → ‖ξ-D • κ‖ ≤ W →
      (∀ n, n ∉ S → W ≤ ‖grazingReciprocalSite (2*Real.pi) n - ξ‖) ∧
      A * (D⁻¹)^4 * (A * (1+‖ξ‖)^8 * (A * (N:ℝ)^(q + ((m+8:ℕ):ℝ)/8)) / W^m)
        ≤ ((N:ℝ)⁻¹)^r := by
  intro m
  let a := radius*κ₀*δ^2/2
  let M := 1+3*(δ*κ₀)
  let cost := A^3*(δ⁻¹)^4*M^8/a^m
  have ha : 0 < a := by dsimp only [a]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hGrow : Tendsto (fun N : ℕ => a * (N:ℝ)^(1/4:ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop ha
  filter_upwards [eventually_ge_atTop (1:ℕ), tendsto_atTop.1 hGrow 1,
      tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ)) cost] with N hN hLarge hCost
  intro cut lo hi α U Cgram Agram ε z κ input D K S W
  let b := (N:ℝ)
  have hb : 0 < b := Nat.cast_pos.mpr (zero_lt_one.trans_le hN)
  have hb₁ : 1 ≤ b := by
    change 1 ≤ (N:ℝ)
    exact_mod_cast hN
  have hD : 0 < D := input.d_pos
  have eD : D = δ/b := input.d_eq
  have eK : K = κ₀*b^(9/4:ℝ) := input.K_eq
  have eW : W = a*b^(1/4:ℝ) := by
    change radius*K*D^2/2 = _
    rw [eD, eK]
    calc
      _ = a * (b^(9/4:ℝ) / b^(2:ℝ)) := by
        rw [show b^(2:ℝ) = b^(2:ℕ) from Real.rpow_natCast b 2, div_pow]
        dsimp only [a]
        ring
      _ = _ := by rw [← Real.rpow_sub hb]; norm_num
  have eDK : D*K = (δ*κ₀)*b^(5/4:ℝ) := by
    rw [eD, eK]
    calc
      _ = (δ*κ₀) * (b^(9/4:ℝ) / b^(1:ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_sub hb]; norm_num
  have hW : 1 ≤ W := eW.symm ▸ hLarge
  refine ⟨hW, fun ξ hξ hClose => ⟨?_, ?_⟩⟩
  · intro n hn
    have hSpacing : 0 < 2*Real.pi/D := by positivity
    have hOut : radius*K*D < ‖grazingReciprocalSite (2*Real.pi/D) n - κ‖ := by
      exact lt_of_not_ge (fun h => hn ((grazingReciprocalSelection_mem hSpacing).mpr h))
    have hSite : D • grazingReciprocalSite (2*Real.pi/D) n =
        grazingReciprocalSite (2*Real.pi) n := by
      ext i
      change D * ((2*Real.pi/D) * (n i : ℝ)) = 2*Real.pi*(n i : ℝ)
      field_simp [hD.ne']
    have hScaled : 2*W < ‖grazingReciprocalSite (2*Real.pi) n - D • κ‖ := by
      rw [← hSite, ← smul_sub, norm_smul, Real.norm_of_nonneg hD.le]
      have h := mul_lt_mul_of_pos_left hOut hD
      have he : 2*W = D*(radius*K*D) := by dsimp only [W]; ring
      rw [he]
      exact h
    have hTriangle : ‖grazingReciprocalSite (2*Real.pi) n - D • κ‖ ≤
        ‖grazingReciprocalSite (2*Real.pi) n - ξ‖ + ‖ξ-D • κ‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (grazingReciprocalSite (2*Real.pi) n - ξ) (ξ-D • κ)
    linarith
  · have hPow : 1 ≤ b^(5/4:ℝ) := Real.one_le_rpow hb₁ (by norm_num)
    have hCarrier : 1+‖ξ‖ ≤ M*b^(5/4:ℝ) := by
      calc
        _ ≤ 1+3*D*K := add_le_add_right hξ 1
        _ = 1+3*(δ*κ₀)*b^(5/4:ℝ) := by rw [mul_assoc, eDK]; ring
        _ ≤ _ := by dsimp only [M]; linarith
    have hA₀ : 0 ≤ A := zero_le_one.trans hA
    have hMpow : 0 ≤ M*b^(5/4:ℝ) := mul_nonneg hM (zero_le_one.trans hPow)
    have eInv : D⁻¹ = δ⁻¹*b := by rw [eD, inv_div]; ring
    have e4 : b^(4:ℕ) = b^(4:ℝ) := (Real.rpow_natCast b 4).symm
    have e8 : (b^(5/4:ℝ))^8 = b^(10:ℝ) := by
      rw [← Real.rpow_mul_natCast hb.le]
      norm_num
    have em : (b^(1/4:ℝ))^m = b^((m:ℝ)/4) := by
      rw [← Real.rpow_mul_natCast hb.le]
      congr 1
      ring
    have eExponent : 4+10+(q+((m+8:ℕ):ℝ)/8)-(m:ℝ)/4 = -(r:ℝ)-1 := by
      dsimp only [m]
      push_cast
      ring
    calc
      _ ≤ A * (D⁻¹)^4 * (A * (M*b^(5/4:ℝ))^8 * (A*b^(q+((m+8:ℕ):ℝ)/8)) / W^m) := by
        gcongr
      _ = cost * ((b^(4:ℝ) * b^(10:ℝ) * b^(q+((m+8:ℕ):ℝ)/8)) / b^((m:ℝ)/4)) := by
        rw [eInv, eW, mul_pow (δ⁻¹) b, mul_pow M (b^(5/4:ℝ)),
          mul_pow a (b^(1/4:ℝ)), e4, e8, em]
        simp only [div_eq_mul_inv, mul_inv_rev, cost]
        ring
      _ = cost * b^(-(r:ℝ)-1) := by
        rw [← Real.rpow_add hb, ← Real.rpow_add hb, ← Real.rpow_sub hb, eExponent]
      _ = (cost/b) * (b⁻¹)^r := by
        rw [sub_eq_add_neg, Real.rpow_add hb, Real.rpow_neg_one, Real.rpow_neg_eq_inv_rpow,
          Real.rpow_natCast]
        ring
      _ ≤ (b⁻¹)^r := mul_le_of_le_one_left (pow_nonneg (inv_nonneg.mpr hb.le) r)
        ((div_le_iff₀ hb).mpr (by simpa only [one_mul] using hCost))

end QG.Scalar.Measurements.Stations
