import QG.Scalar.Fields.Newton.Cubic.NewtonArcSpeed
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleSupport
import QG.Scalar.Dynamics.Einstein.Opening.OpeningLocalVelocity
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadHalfDecay
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareLoad

/-! The far dyads have a small weighted velocity even when their share is
changed by any factor in the unit interval. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open private opening_far_ratio from QG.Scalar.Dynamics.Einstein.Opening.OpeningLoadBounds
open private broad_radius_log_power from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius
open private normAmp_finset_le from QG.Scalar.Fields.Newton.Cubic.NewtonArcSpeed
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem broad_share_far_stage (p : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j : ℝ in atTop, (wickVertexDyadicStageLength j)^p * j^(-1/16:ℝ) ≤ η := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    broad_radius_log_power p (by norm_num : (0:ℝ) < 1/32) hη] with j hj hSlow
  have hj₀ := zero_lt_one.trans_le hj
  have hLog := Real.log_nonneg hj
  have hLength : 0 ≤ wickVertexDyadicStageLength j := by
    unfold wickVertexDyadicStageLength
    linarith only [Real.log_nonneg (show 1 ≤ 1 + Real.log j by linarith only [hLog])]
  have hCompare : wickVertexDyadicStageLength j ≤ 2 + Real.log (1+j) := by
    unfold wickVertexDyadicStageLength
    linarith only [Real.log_le_log (show 0 < 1 + Real.log j by linarith only [hLog])
      (show 1 + Real.log j ≤ 1 + j by linarith only [Real.log_le_self hj₀.le])]
  calc
    _ ≤ (η * j^(1/32:ℝ)) * j^(-1/16:ℝ) :=
      mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hLength hCompare p).trans hSlow)
        (Real.rpow_nonneg hj₀.le _)
    _ = η * j^(-1/32:ℝ) := by rw [mul_assoc, ← Real.rpow_add hj₀]; norm_num
    _ ≤ η := mul_le_of_le_one_right hη.le (Real.rpow_le_one_of_one_le_of_nonpos hj (by norm_num))

/-- Far shells contribute an arbitrarily small quadratic velocity in the
incident strength. This bound is uniform in the share factor. -/
theorem broad_share_far {c : Constants} {N j₀ : ℕ} {W : Windows}
    (C : WickVertexCubeFamily N) {w : SplittingWindows N c} (hw : Scheduled W j₀ w)
    (m : ℕ) {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ (hL : 1 ≤ L) (I : Finset ℕ),
      (∀ i ∈ I, L^(102/100:ℝ) ≤ r (w.d+i)) →
      ∀ {f : Amp} (hf : Amplitude f) (_hw : ∀ k, Amplitude (weightAmp (labelWeight k) f))
        {b : ℝ}, 0 < b → normAmp (weightAmp (labelWeight (m+2)) f) ≤ K*b →
      ∀ k ∈ Set.Icc (0:ℝ) 1,
        normAmp (weightAmp (labelWeight m)
          (middleSpeed C w I hL hf - k • middleSpeed C w I hL hf)) ≤ L*ε*b^2 := by
  obtain ⟨A,hA,hShell⟩ := opening_local_velocity C w m
  obtain ⟨_,_,hValid⟩ := broad_velocity_weight C w
  let p := 123+m+2
  let B := 1 + A*(144:ℝ)^2*K^2
  have hK₀ := zero_le_one.trans hK
  have hB : 0 < B := by dsimp [B]; positivity
  let η := (ε/8)/B
  have hη : 0 < η := div_pos (by positivity) hB
  obtain ⟨j,hj⟩ := eventually_atTop.1 (broad_share_far_stage p hη)
  have hLower : Tendsto (fun L : ℝ => (W.stage (L^(102/100:ℝ)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (W.unbounded.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 102/100)))
  filter_upwards [hLower.eventually_ge_atTop j, opening_far_ratio w] with L hStage hFar
  intro hL I hI f hf hfW b hb hSize k hk
  have hL₀ := zero_lt_one.trans_le hL
  have hKb : 0 ≤ K*b := mul_nonneg hK₀ hb.le
  have hm : normAmp (weightAmp (labelWeight m) f) ≤ K*b :=
    (QG.Scalar.Laboratory.newton_lower_label (Nat.le_add_right m 2) hf (hfW (m+2))).2.trans hSize
  have hm₀ : 0 ≤ normAmp (weightAmp (labelWeight m) f) := Real.sqrt_nonneg _
  have h₂ : normAmp (weightAmp (labelWeight 2) f) ≤ K*b :=
    (QG.Scalar.Laboratory.newton_lower_label (show 2 ≤ m+2 by omega) hf (hfW (m+2))).2.trans hSize
  let u (i : ℕ) := wickVertexDyadicStageLength (w.J i)
  let R (i : ℕ) := idealColourCutRadius w i
  let d (i : ℕ) := min (L/R i) (R i/L)
  let v (i : ℕ) := weightAmp (labelWeight m) (newtonCubicVelocity C w i hL hf)
  have hAmp (i : ℕ) : Amplitude (v i) := (hValid hL i m hf).2.1
  have hEach (i : ℕ) (hi : i ∈ I) : normAmp (v i) ≤ (L*B*b^2*η)*Real.sqrt (d i) := by
    have hR : 0 < R i := zero_lt_one.trans_le (idealColourCut_radius_one w i)
    have hd : 0 ≤ d i := le_min (div_nonneg hL₀.le hR.le) (div_nonneg hR.le hL₀.le)
    have hu : 0 ≤ u i := zero_le_one.trans (idealColourCut_stage w i).1
    have hJi : 0 < w.J i := (by norm_num : (0:ℝ) < 3).trans_le (w.stage i).1
    have hiStage : (W.stage (L^(102/100:ℝ)) : ℝ) ≤ w.J i := by
      rw [hw.index i, Nat.cast_le]
      exact W.increasing (hI i hi)
    have hSqrt : Real.sqrt (d i) ≤ (w.J i)^(-1/16:ℝ) := calc
      _ ≤ Real.sqrt ((w.J i)^(-1/8:ℝ)) :=
        Real.sqrt_le_sqrt ((min_le_left _ _).trans (hFar i (hI i hi)))
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hJi.le]; norm_num
    have hPrice : (u i)^p * d i ≤ η * Real.sqrt (d i) := calc
      _ = ((u i)^p * Real.sqrt (d i)) * Real.sqrt (d i) := by
        rw [mul_assoc, ← pow_two, Real.sq_sqrt hd]
      _ ≤ ((u i)^p * (w.J i)^(-1/16:ℝ)) * Real.sqrt (d i) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSqrt (pow_nonneg hu _))
          (Real.sqrt_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hj _ (hStage.trans hiStage)) (Real.sqrt_nonneg _)
    have hLoad : openingLoad w i L f ≤ (144*u i)^2 * d i * (K*b) :=
      broad_share_load_geometric w hL₀ i hf (hfW 2) hKb h₂
    calc
      _ ≤ L * (A*(u i)^(123+m)*openingLoad w i L f) *
          normAmp (weightAmp (labelWeight m) f) := hShell hL i hf (hfW m)
      _ ≤ L * (A*(u i)^(123+m)*((144*u i)^2 * d i * (K*b))) * (K*b) := by
        gcongr
      _ = (L*(A*(144:ℝ)^2*K^2)*b^2) * ((u i)^p * d i) := by
        dsimp only [p]
        rw [pow_add (u i) (123+m) 2]
        ring
      _ ≤ (L*B*b^2) * (η * Real.sqrt (d i)) := by
        have hB' : A*(144:ℝ)^2*K^2 ≤ B := le_add_of_nonneg_left zero_le_one
        exact mul_le_mul (by gcongr) hPrice (mul_nonneg (pow_nonneg hu _) hd) (by positivity)
      _ = _ := by ring
  let g := middleSpeed C w I hL hf
  have hSum : weightAmp (labelWeight m) g = ∑ i ∈ I, v i := by
    funext q
    simp only [g, v, middleSpeed, weightAmp, Finset.sum_apply, Finset.smul_sum]
  have hNorm : normAmp (weightAmp (labelWeight m) g) ≤ L*ε*b^2 := calc
    _ ≤ ∑ i ∈ I, normAmp (v i) := by
      rw [hSum]
      exact normAmp_finset_le I v (fun i _ => hAmp i)
    _ ≤ ∑ i ∈ I, (L*B*b^2*η)*Real.sqrt (d i) := Finset.sum_le_sum hEach
    _ = (L*B*b^2*η)*(∑ i ∈ I, Real.sqrt (d i)) := (Finset.mul_sum ..).symm
    _ ≤ (L*B*b^2*η)*8 := mul_le_mul_of_nonneg_left (broad_half_sum w hL₀ I) (by positivity)
    _ = _ := by dsimp only [η]; field_simp [hB.ne']
  have he : g-k • g = (1-k) • g := by rw [sub_smul, one_smul]
  change normAmp (weightAmp (labelWeight m) (g-k • g)) ≤ _
  rw [he, weightAmp_real_smul, normAmp_real_smul _ ((middle_support C w I hL hf).2.1 m),
    abs_of_nonneg (sub_nonneg.mpr hk.2)]
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (by linarith only [hk.1])).trans hNorm

end QG.Scalar.Dynamics.Radiation
