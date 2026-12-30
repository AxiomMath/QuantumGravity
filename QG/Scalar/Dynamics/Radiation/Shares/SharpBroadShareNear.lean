import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareDiagonal
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareLoad

/-! The shared logarithmic profile estimate on one near shell. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open private bare_norm_le_weighted from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private theorem share_load_interpolate {x A B u z t b : ℝ}
    (hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 1 ≤ u)
    (hz : 0 < z) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hProfile : x ≤ A*u*b/z) (hGeometric : x ≤ B*u^2*t*b) :
    x ≤ Real.sqrt (A*B) * (u^2/Real.sqrt z * Real.sqrt t) * b := by
  have hu₀ := zero_le_one.trans hu
  apply (sq_le_sq₀ hx (by positivity)).mp
  calc
    x^2 ≤ (A*u*b/z) * (B*u^2*t*b) := by
      rw [pow_two]
      exact mul_le_mul hProfile hGeometric hx (by positivity)
    _ = (A*B*t*b^2/z)*u^3 := by ring
    _ ≤ (A*B*t*b^2/z)*u^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by decide)) (by positivity)
    _ = (Real.sqrt (A*B) * (u^2/Real.sqrt z * Real.sqrt t) * b)^2 := by
      calc
        _ = (A*B) * (u^2)^2 / z * t * b^2 := by ring
        _ = (Real.sqrt (A*B))^2 * (u^2)^2 / (Real.sqrt z)^2 *
            (Real.sqrt t)^2 * b^2 := by
          rw [Real.sq_sqrt (mul_nonneg hA hB), Real.sq_sqrt hz.le, Real.sq_sqrt ht]
        _ = _ := by ring

/-- Compare the near direction with the cubic velocity at the shared profile. -/
theorem broad_share_near {c : Constants} {N : ℕ}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) (m : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ D ≥ (0:ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) (j i : ℕ),
      c.length * (6 / idealColourCutRadius w i) ≤ (Real.sqrt (r j))⁻¹ →
      ∀ {f : Amp} (hf : Amplitude f) (_hw : ∀ k, Amplitude (weightAmp (labelWeight k) f))
        {b n : ℝ}, 0 < b → 2 ≤ n → n ≤ 2*w.J i → w.J i ≤ 2*n →
        normAmp (weightAmp (labelWeight (m+2)) f) ≤ K*b → K*b ≤ 1 →
        (w.J i)^(1/64:ℝ)*newtonProfileCentre c L (r j) ((w.J i)^32 / idealColourCutRadius w i) f <
          δ^2/4 →
        let k := newtonColourLogFactor δ a n (b^2)
        let R := idealColourCutRadius w i
        normAmp (weightAmp (labelWeight m)
          (broadNearDirection C w δ a j hL hf i - (k^2) • newtonCubicVelocity C w i hL hf)) ≤
          L * (D * (wickVertexDyadicStageLength (w.J i)^(128+m) / Real.sqrt (Real.log (w.J i)) *
            (min (L/R) (R/L))^(1/2:ℝ))) * b^2 := by
  obtain ⟨A, hA, profile⟩ := broad_share_load_profile w hδ ha hK
  obtain ⟨E, hE, diagonal⟩ := broad_share_diagonal C w hδ ha m
  obtain ⟨F, hF, velocity⟩ := opening_local_velocity C w m
  obtain ⟨_, _, velocityValid⟩ := broad_velocity_weight C w
  have hK₀ := zero_le_one.trans hK
  let G : ℝ := 144^2*K
  let B := Real.sqrt (A*(2*G))
  let H := 1/Real.sqrt (Real.log (2:ℝ))
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨E*G*K*H + F*B*K, by positivity, ?_⟩
  intro L hL j i hMeeting f hf hw b n hb hn hnJ hJn hNorm hSmall hPlateau k R
  let u := wickVertexDyadicStageLength (w.J i)
  let t := min (L/R) (R/L)
  let z := Real.log (w.J i)
  let P := openingProfile w δ a j L f i
  let V := newtonCubicVelocity C w i hL hf
  let g := broadNearDirection C w δ a j hL hf i
  let Q := openingNearForce C w δ a j hL hf i
  let p (v : Amp) := normAmp (weightAmp (labelWeight m) v)
  let S := u^(128+m) / Real.sqrt z * Real.sqrt t
  have hL₀ := zero_lt_one.trans_le hL
  have hR : 0 < R := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu : 1 ≤ u := (idealColourCut_stage w i).1
  have hu₀ := zero_le_one.trans hu
  have ht : 0 ≤ t := le_min (by positivity) (by positivity)
  have ht₁ : t ≤ 1 := by
    rcases le_total L R with h | h
    · exact (min_le_left _ _).trans ((div_le_one hR).2 h)
    · exact (min_le_right _ _).trans ((div_le_one hL₀).2 h)
  have hJ : 2 ≤ w.J i := (by norm_num : (2:ℝ) ≤ 3).trans (w.stage i).1
  have hLogTwo : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hz₂ : Real.log (2:ℝ) ≤ z := Real.log_le_log (by norm_num) hJ
  have hz := hLogTwo.trans_le hz₂
  have hNorm₂ : normAmp (weightAmp (labelWeight 2) f) ≤ K*b :=
    (QG.Scalar.Laboratory.newton_lower_label (by omega : 2 ≤ m+2) hf (hw (m+2))).2.trans hNorm
  have hNormm : p f ≤ K*b :=
    (QG.Scalar.Laboratory.newton_lower_label (by omega : m ≤ m+2) hf (hw (m+2))).2.trans hNorm
  have hBare : normAmp f ≤ 1 :=
    (bare_norm_le_weighted hf 2 (hw 2)).trans (hNorm₂.trans hSmall)
  have hLoad : openingLoad w i L f ≤ G*u^2*t*b := by
    calc
      _ ≤ (144*u)^2*t*(K*b) :=
        broad_share_load_geometric w hL₀ i hf (hw 2) (by positivity) hNorm₂
      _ = _ := by dsimp [G]; ring
  have hDifference : |P^2-k^2| ≤ 2 := by
    have hP : |P| ≤ 1 := opening_profile_bound w δ a j L f i
    have hk : |k| ≤ 1 := newtonColourLogFactor_abs_le_one δ a n (b^2)
    calc
      _ ≤ |P^2| + |k^2| := abs_sub _ _
      _ = |P|^2 + |k|^2 := by rw [abs_pow, abs_pow]
      _ ≤ 1^2 + 1^2 := add_le_add (pow_le_pow_left₀ (abs_nonneg _) hP 2)
        (pow_le_pow_left₀ (abs_nonneg _) hk 2)
      _ = 2 := by norm_num
  have hShare : |P^2-k^2| * openingLoad w i L f ≤ B*(u^2/Real.sqrt z * Real.sqrt t)*b := by
    refine share_load_interpolate (mul_nonneg (abs_nonneg _) (openingLoad_nonneg ..))
      hA (by positivity : 0 ≤ 2*G) hu hz ht hb.le ?_ ?_
    · exact profile hL j i hMeeting hf (hw 2) hb hn hnJ hJn hNorm₂ hPlateau.le
    · calc
        _ ≤ 2 * openingLoad w i L f :=
          mul_le_mul_of_nonneg_right hDifference (openingLoad_nonneg ..)
        _ ≤ 2 * (G*u^2*t*b) := mul_le_mul_of_nonneg_left hLoad (by norm_num)
        _ = _ := by ring
  have hVelValid : Amplitude (weightAmp (labelWeight m) V) := (velocityValid hL i m hf).2.1
  have hVelocity : p ((P^2-k^2) • V) ≤ L*((F*B*K)*S)*b^2 := by
    change normAmp (weightAmp (labelWeight m) ((P^2-k^2) • V)) ≤ _
    rw [weightAmp_real_smul, normAmp_real_smul _ hVelValid]
    have hVel : p V ≤ L*(F*u^(123+m)*openingLoad w i L f)*p f :=
      velocity hL i hf (hw m)
    calc
      _ ≤ |P^2-k^2| * (L*(F*u^(123+m)*openingLoad w i L f)*p f) :=
        mul_le_mul_of_nonneg_left hVel (abs_nonneg _)
      _ = L*(F*u^(123+m))*(|P^2-k^2| * openingLoad w i L f)*p f := by ring
      _ ≤ L*(F*u^(123+m))*(B*(u^2/Real.sqrt z * Real.sqrt t)*b)*(K*b) := by
        have hp : 0 ≤ p f := Real.sqrt_nonneg _
        have hFactor : 0 ≤ L*(F*u^(123+m)) := by positivity
        have hEnvelope : 0 ≤ B*(u^2/Real.sqrt z * Real.sqrt t)*b := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hShare hFactor) hNormm hp
          (mul_nonneg hFactor hEnvelope)
      _ = (L*(F*B*K)*(1/Real.sqrt z * Real.sqrt t)*b^2)*u^(125+m) := by
        rw [show 125+m = (123+m)+2 by omega, pow_add]
        ring
      _ ≤ (L*(F*B*K)*(1/Real.sqrt z * Real.sqrt t)*b^2)*u^(128+m) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by omega)) (by positivity)
      _ = _ := by dsimp [S]; ring
  have htSqrt : t ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge' ht ht₁ (by norm_num : 0 ≤ (1/2:ℝ))
        (by norm_num : (1/2:ℝ) ≤ 1))
  have hInv : 1/z ≤ H/Real.sqrt z := by
    have hSq : (Real.sqrt z)^2 = z := Real.sq_sqrt hz.le
    have hInvSqrt : 1/Real.sqrt z ≤ H :=
      one_div_le_one_div_of_le (Real.sqrt_pos.2 hLogTwo) (Real.sqrt_le_sqrt hz₂)
    calc
      _ = 1/(Real.sqrt z)^2 := congrArg (fun q : ℝ => 1/q) hSq.symm
      _ = (1/Real.sqrt z)/Real.sqrt z := by rw [pow_two, div_div]
      _ ≤ _ := div_le_div_of_nonneg_right hInvSqrt (Real.sqrt_nonneg _)
  have hDiagGeom : u^126/z*t ≤ H*S := calc
    _ = u^126 * (1/z) * t := by ring
    _ ≤ u^(128+m) * (H/Real.sqrt z) * Real.sqrt t :=
      mul_le_mul
        (mul_le_mul (pow_le_pow_right₀ hu (by omega : 126 ≤ 128+m)) hInv
          (by positivity) (by positivity))
        htSqrt ht (by positivity)
    _ = _ := by dsimp [S]; ring
  have hDiagonal : p (g-Q) ≤ L*((E*G*K*H)*S)*b^2 := by
    have hDiag : p (g-Q) ≤ L*(E*(u^124*openingLoad w i L f/z)) *
        normAmp (weightAmp (labelWeight (m+2)) f) :=
      diagonal hL j i hMeeting hf hw hBare (broad_share_affine δ hδ hJ hPlateau)
    calc
      _ ≤ _ := hDiag
      _ ≤ L*(E*(u^124*(G*u^2*t*b)/z))*(K*b) := by
        have hWeighted : 0 ≤ normAmp (weightAmp (labelWeight (m+2)) f) := Real.sqrt_nonneg _
        gcongr
      _ = (L*(E*G*K)*b^2)*(u^126/z*t) := by ring
      _ ≤ (L*(E*G*K)*b^2)*(H*S) :=
        mul_le_mul_of_nonneg_left hDiagGeom (by positivity)
      _ = _ := by ring
  have hSplit : g - (k^2) • V = (g-Q) + (P^2-k^2) • V := by
    change g - (k^2) • V = (g-(P^2) • V) + (P^2-k^2) • V
    rw [sub_smul]
    abel
  have hValid := opening_near_valid C w δ a j hL hf hw i
  have hDiagValid : Amplitude (weightAmp (labelWeight m) (g-Q)) := by
    rw [weightAmp_sub]
    exact amplitude_sub (hValid.2.2 m) (hValid.1.2 m)
  have hScaledValid : Amplitude (weightAmp (labelWeight m) ((P^2-k^2) • V)) := by
    rw [weightAmp_real_smul]
    exact line_valid hVelValid _
  change p (g-(k^2) • V) ≤ L*((E*G*K*H + F*B*K)*
    (u^(128+m)/Real.sqrt z*t^(1/2:ℝ)))*b^2
  rw [hSplit, ← Real.sqrt_eq_rpow]
  calc
    _ ≤ p (g-Q) + p ((P^2-k^2) • V) := by
      unfold p
      rw [weighted_amp_add]
      exact normAmp_add_bound hDiagValid hScaledValid
    _ ≤ L*((E*G*K*H)*S)*b^2 + L*((F*B*K)*S)*b^2 := add_le_add hDiagonal hVelocity
    _ = _ := by change _ = L*((E*G*K*H + F*B*K)*S)*b^2; ring

end QG.Scalar.Dynamics.Radiation
