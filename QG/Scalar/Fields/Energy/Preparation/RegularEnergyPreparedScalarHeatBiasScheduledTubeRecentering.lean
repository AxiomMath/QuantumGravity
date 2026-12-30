import QG.Scalar.Geometry.Radial.Evolution.RadialQuantifiedWidth
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeTaper

/-! Separate the scalar input error from the translation of the smooth reference. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Fields

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH (native)
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry
open Dirichlet (x_sub)
open QG.Scalar.Integration (ScheduleInputs)
open private polar_sphere_L2 sphericalMean from QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap
open private taper_interval from QG.Scalar.Geometry.Radial.Evolution.RadialQuantifiedWidth
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private translate_zero_amp from QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube
open private amplitude_congr xWeight_congr from QG.Scalar.Geometry.Spacetime.Restart

set_option maxHeartbeats 900000

/-- On Fourier Lebesgue space, only the input discrepancy pays the
weighted band sup norm. The recentering discrepancy pays the order
`m + 1` norm of the radial reference, uniformly in the stage taper. -/
theorem regularHeatScheduledTube_recentering_error {s : Schedule} {j : ℕ}
    (S : Stage s j) (m : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hBand : ∀ k : Space3, ‖bracket k ^ m * (Real.sqrt (units.hbar * ‖k‖) * S.taper ‖k‖)‖ ≤ M)
    {z w : Amp} (hz : Amplitude z) (hw : Amplitude w) (hr : radialScalar w)
    (hNext : X (m + 1) (toEnergy units (scalar w))) :
    xNorm m (toEnergy units (S.radialData z) - toEnergy units (S.radialData w)) ≤
      M * lpNorm (fun k => z k sc - w k sc) 2 volume +
        ‖centre S.probe S.cutoff z‖ * xNorm (m + 1) (toEnergy units (scalar w)) := by
  let a := -centre S.probe S.cutoff z
  let A (k : Space3) := bracket k ^ m * (Real.sqrt (units.hbar * ‖k‖) * S.taper ‖k‖)
  let F (u : Amp) (k : Space3) := A k • u k sc
  let u := DS.translate a z
  let Y := xWeight m (toEnergy units (S.radialData z) - toEnergy units (S.radialData w))
  let V := xWeight (m + 1) (toEnergy units (scalar w))
  have htc : Continuous S.taper := by
    have h : Continuous (fun x : ℝ => 1 - (1 - S.taper x)) :=
      continuous_const.sub (S.taperStep.2.1 0).continuous
    simpa only [sub_sub_cancel] using h
  have hAc : Continuous A := (Real.continuous_sqrt.comp
    (continuous_const.add (continuous_norm.pow 2))).pow m |>.mul
      ((Real.continuous_sqrt.comp (continuous_const.mul continuous_norm)).mul (htc.comp continuous_norm))
  have hAL : MemLp A ∞ volume := memLp_top_of_bound hAc.aestronglyMeasurable M (.of_forall hBand)
  have hF (v : Amp) (hv : Amplitude v) : MemLp (F v) 2 volume := hAL.smul (hv.1 sc)
  have hu : Amplitude u := amplitude_translated hz a
  have hY : Amplitude Y := x_sub (stage_radialData_smoothEnergy S hz m)
    (stage_radialData_smoothEnergy S hw m)
  have hScalarV : scalar V = V := by
    funext k c
    rcases c with c | ⟨⟩
    · simp [V, scalar, xWeight, toEnergy, weightedAmp]
    · rfl
  have hScalarY : scalar Y = Y := by
    funext k c
    rcases c with c | ⟨⟩
    · simp [Y, scalar, xWeight, toEnergy, weightedAmp, Stage.radialData, spherical]
    · rfl
  have hFormula (v : Amp) (k : Space3) : xWeight m (toEnergy units (S.radialData v)) k sc =
      sphericalMean (F (DS.translate (-centre S.probe S.cutoff v) v)) k := by
    have hn (n : Angle) : ‖‖k‖ • (n : Space3)‖ = ‖k‖ := by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp n.property, mul_one,
        Real.norm_of_nonneg (norm_nonneg _)]
    change bracket k ^ m • (Real.sqrt (units.hbar * ‖k‖) •
      ((∫ n : Angle, S.taper ‖‖k‖ • (n : Space3)‖ •
        DS.translate (-centre S.probe S.cutoff v) v (‖k‖ • (n : Space3)) sc ∂solid) /
        (4 * Real.pi : ℝ))) = _
    simp only [sphericalMean, F, A, bracket, hn, mul_smul, integral_smul]
    simp [Complex.real_smul, div_eq_mul_inv, mul_assoc]
  have hEq : (fun k => Y k sc) =ᵐ[volume] sphericalMean (F u - F w) := by
    filter_upwards [(polar_sphere_L2 (hF u hu)).1, (polar_sphere_L2 (hF w hw)).1] with k hki hkw
    have hSub : Y k sc = xWeight m (toEnergy units (S.radialData z)) k sc -
        xWeight m (toEnergy units (S.radialData w)) k sc := by
      simp only [Y, xWeight, weightedAmp, Pi.smul_apply, Pi.sub_apply, smul_sub]
    rw [hSub, hFormula, hFormula, S.centre_zero hr, neg_zero, translate_zero_amp]
    simp only [sphericalMean, ← sub_div, Pi.sub_apply, integral_sub hki hkw, u, a]
  have hLpEq : lpNorm (fun k => Y k sc) 2 volume = lpNorm (sphericalMean (F u - F w)) 2 volume :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae hEq)
  change normAmp Y ≤ M * _ + _ * normAmp V
  rw [← hScalarY, normAmp_scalar_eq_lpNorm hY, ← hScalarV, normAmp_scalar_eq_lpNorm hNext,
    hLpEq, ← norm_neg (centre S.probe S.cutoff z)]
  let D (k : Space3) := ‖z k sc - w k sc‖
  let G (k : Space3) := ‖V k sc‖
  have hD : MemLp D 2 volume := ((hz.1 sc).sub (hw.1 sc)).norm
  have hG : MemLp G 2 volume := (hNext.1 sc).norm
  have hPoint (k : Space3) : ‖(F u - F w) k‖ ≤ M * D k + ‖a‖ * G k := by
    let c := cis (-⟪k, a⟫_ℝ)
    have hC : ‖c‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    have hPhase : ‖c - 1‖ ≤ ‖k‖ * ‖a‖ :=
      Real.norm_exp_I_mul_ofReal_sub_one_le.trans
        (by simpa only [norm_neg, Real.norm_eq_abs] using abs_real_inner_le_norm k a)
    have hSplit : (F u - F w) k =
        c * (A k • (z k sc - w k sc)) + (c - 1) * (A k • w k sc) := by
      simp only [F, u, DS.translate, Pi.smul_apply, Pi.sub_apply, Complex.real_smul,
        smul_eq_mul, c]
      ring
    have hbr : ‖k‖ ≤ bracket k :=
      (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)
    have hT : ‖S.taper ‖k‖‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (taper_interval S ‖k‖).1]
      exact (taper_interval S ‖k‖).2
    have hPhase' : ‖k‖ * ‖A k‖ * ‖w k sc‖ ≤ G k := by
      have hbr₀ : 0 ≤ bracket k := Real.sqrt_nonneg _
      simp only [A, G, V, xWeight, toEnergy, scalar, sc, Sum.elim_inr, weightedAmp, Pi.smul_apply,
        norm_mul, norm_smul, norm_pow, pow_succ]
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg hbr₀]
      calc
        _ ≤ bracket k * (bracket k ^ m * (Real.sqrt (units.hbar * ‖k‖) * 1)) * ‖w k (Sum.inr ())‖ := by
          gcongr
        _ = _ := by ring
    refine (congrArg norm hSplit).le.trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul, norm_mul, hC, one_mul, norm_smul, norm_smul]
    apply add_le_add (mul_le_mul_of_nonneg_right (hBand k) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_right hPhase (by positivity)).trans (by
      rw [show ‖k‖ * ‖a‖ * (‖A k‖ * ‖w k sc‖) =
        ‖a‖ * (‖k‖ * ‖A k‖ * ‖w k sc‖) by ring]
      exact mul_le_mul_of_nonneg_left hPhase' (norm_nonneg _))
  refine (polar_sphere_L2 ((hF u hu).sub (hF w hw))).2.trans ?_
  refine (lpNorm_mono_real ((hD.const_mul M).add (hG.const_mul ‖a‖)) hPoint).trans ?_
  apply (lpNorm_add_le (hD.const_mul M) (by norm_num)).trans
  change lpNorm (M • D) 2 volume + lpNorm (‖a‖ • G) 2 volume ≤
    M * lpNorm (fun k => z k sc - w k sc) 2 volume + ‖a‖ * lpNorm (fun k => V k sc) 2 volume
  have hD' : lpNorm D 2 volume = lpNorm (fun k => z k sc - w k sc) 2 volume :=
    lpNorm_norm ((hz.1 sc).sub (hw.1 sc)).aestronglyMeasurable 2
  have hG' : lpNorm G 2 volume = lpNorm (fun k => V k sc) 2 volume :=
    lpNorm_norm (hNext.1 sc).aestronglyMeasurable 2
  rw [lpNorm_const_smul, lpNorm_const_smul, Real.nnnorm_of_nonneg hM,
    Real.nnnorm_of_nonneg (norm_nonneg a), hD', hG']
  rfl

private theorem scheduledTube_taper_weight_le {s : Schedule} {j : ℕ} (S : Stage s j)
    (m : ℕ) (hb : 1 ≤ s.band j) (k : Space3) :
    ‖bracket k ^ m * (Real.sqrt (units.hbar * ‖k‖) * S.taper ‖k‖)‖ ≤
      2 ^ m * Real.sqrt units.hbar * s.band j ^ (m + 1) := by
  let b := s.band j
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hBr₀ : 0 ≤ bracket k := Real.sqrt_nonneg _
  have ht := taper_interval S ‖k‖
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hBr₀ m)
    (mul_nonneg (Real.sqrt_nonneg _) ht.1))]
  by_cases hk : ‖k‖ ≤ b
  · have hbb := mul_le_mul hb hb (by norm_num) hb₀
    have hBr : bracket k ≤ 2 * b := (Real.sqrt_le_iff).2 ⟨by positivity, by
      nlinarith only [hbb, pow_le_pow_left₀ (norm_nonneg k) hk 2]⟩
    have hK : Real.sqrt ‖k‖ ≤ b := (Real.sqrt_le_iff).2 ⟨hb₀, by nlinarith only [hk, hbb]⟩
    rw [Real.sqrt_mul units.quantum.le]
    calc
      _ ≤ (2 * b) ^ m * (Real.sqrt units.hbar * b * 1) :=
        mul_le_mul (pow_le_pow_left₀ hBr₀ hBr _)
          (mul_le_mul (mul_le_mul_of_nonneg_left hK (Real.sqrt_nonneg _)) ht.2 ht.1 (by positivity))
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ht.1)
          (by positivity)
      _ = _ := by dsimp only [b]; rw [mul_pow, pow_succ]; ring
  · have hOff : S.taper ‖k‖ = 0 := by
      linarith [S.taperStep.2.2.2.2 _ (le_of_not_ge hk)]
    rw [hOff, mul_zero, mul_zero]
    positivity

/-- On the full original activation slab, the order-six native radial
overlap separates the physical scalar discrepancy and the displacement
of the scalar centre, with an inverse-cubic error from the actual taper. -/
theorem regularHeatScheduledTube_activation_overlap_bound {J : ℝ}
    (a : QG.Canonical.BH.Pair J) {s : Schedule} (S : ∀ j, Stage s j)
    (hPaid : ∀ᶠ j in atTop, ReferenceActivationCost a s 10 j (2 * s.band j)) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j → ∀ i : Bool,
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ z : Amp, Amplitude z →
        let v := native R j (referencePath a i t)
        xNorm 6 (toEnergy units ((S j).radialData z) - toEnergy units (scalar v)) ≤
          64 * Real.sqrt units.hbar * s.band j ^ (7 : ℕ) *
            lpNorm (fun k => z k sc - v k sc) 2 volume +
          (4 * 4 ^ (7 : ℕ) * s.band j) * ‖centre (S j).probe (S j).cutoff z‖ +
          (64 * 4 ^ (10 : ℕ)) / s.band j ^ (3 : ℕ) := by
  have hStage := eventually_active_stage_of_eventually (hPaid.mono fun _ h _ _ => h)
  filter_upwards [hStage, regularHeatScheduledTube_activation_taper a S hPaid]
    with R hStage hTaper j hj i t ht z hz
  let A := (a.ref i).evolution
  let T := A.launch 8 + t
  let v := native R j (referencePath a i t)
  obtain ⟨w, hw, hr, hSc, hErrX, hErr, _⟩ := hTaper j hj i t ht
  have hEnergy : toEnergy units (scalar w) =ᵐ[volume] toEnergy units (scalar v) := by
    filter_upwards [hSc] with k hk
    change scalar w k = scalar v k at hk
    simp only [toEnergy, weightedAmp, hk]
  have hDifference : (fun k => z k sc - w k sc) =ᵐ[volume] (fun k => z k sc - v k sc) := by
    filter_upwards [hSc] with k hk
    have he : w k sc = v k sc := congrFun hk sc
    rw [he]
  obtain ⟨_, hSmooth, hNorm⟩ := continuation_active_native_fourier A T R j hj
  have hNext : X 7 (toEnergy units (scalar w)) :=
    (amplitude_congr (xWeight_congr hEnergy)).mpr (hSmooth 7)
  have hPaid := hStage j hj
  have hCost := (hPaid i t ⟨ht.1, ht.2.trans (activation_relative_le_fourth s hj)⟩).2
  have hOrder₇ := (lower_X (by decide : (7 : ℕ) ≤ 10) ((A.lift T).2.1 10)).2
  have hNorm₇ : xNorm 7 (toEnergy units (scalar w)) ≤ 4 * 4 ^ (7 : ℕ) * s.band j := by
    rw [xNorm_eq_of_ae 7 hEnergy]
    exact (hNorm 7).trans ((mul_le_mul_of_nonneg_left
      (hOrder₇.trans hCost) (by positivity)).trans_eq (by ring))
  have hb : 1 ≤ s.band j := by
    linarith [s.aperture j, Real.log_nonneg (show 1 ≤ r j from one_le_pow₀ (by norm_num))]
  have hb₀ : 0 ≤ s.band j := zero_le_one.trans hb
  have hRecenter := regularHeatScheduledTube_recentering_error (S j) 6 (by positivity)
    (scheduledTube_taper_weight_le (S j) 6 hb) hz hw hr hNext
  have hD : lpNorm (fun k => z k sc - w k sc) 2 volume =
      lpNorm (fun k => z k sc - v k sc) 2 volume :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae hDifference)
  let Q (u : Amp) := toEnergy units ((S j).radialData u)
  change xNorm 6 (Q z - toEnergy units (scalar v)) ≤ _
  rw [show Q z - toEnergy units (scalar v) =
    (Q z - Q w) + (Q w - toEnergy units (scalar v)) by abel]
  apply (xNorm_add_le (x_sub (stage_radialData_smoothEnergy (S j) hz 6)
    (stage_radialData_smoothEnergy (S j) hw 6)) hErrX).trans
  apply add_le_add _ hErr
  rw [hD] at hRecenter
  apply hRecenter.trans
  simp only [show (2 : ℝ) ^ (6 : ℕ) = 64 by norm_num]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hNorm₇
    (norm_nonneg (centre (S j).probe (S j).cutoff z))).trans_eq (mul_comm _ _))

/-- The same overlap price applies on the installed tube at every
placement. The displacement in the price measures the centre relative
to that placement. Stage validity supplies the actual spatial moments. -/
theorem regularHeatScheduledTube_placed_overlap_bound {J : ℝ}
    (a : QG.Canonical.BH.Pair J) {s : Schedule} (S : ∀ j, Stage s j)
    (hPaid : ∀ᶠ j in atTop, ReferenceActivationCost a s 10 j (2 * s.band j)) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j → (S j).valid → ∀ i : Bool,
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ z ∈ (S j).tube, Amplitude z →
        ∀ x : Space3,
          let v := native R j (referencePath a i t)
          xNorm 6 (toEnergy units ((S j).radialData z) - toEnergy units (scalar v)) ≤
            64 * Real.sqrt units.hbar * s.band j ^ (7 : ℕ) *
              lpNorm (fun k => z k sc - DS.translate x v k sc) 2 volume +
            (4 * 4 ^ (7 : ℕ) * s.band j) * ‖centre (S j).probe (S j).cutoff z - x‖ +
            (64 * 4 ^ (10 : ℕ)) / s.band j ^ (3 : ℕ) := by
  filter_upwards [regularHeatScheduledTube_activation_overlap_bound a S hPaid]
    with R hBound j hj hValid i t ht z hzTube hz x
  let v := native R j (referencePath a i t)
  let u := DS.translate (-x) z
  let A := (a.ref i).evolution
  have hv : Amplitude v := (continuation_active_native_fourier A (A.launch 8 + t) R j hj).1
  obtain ⟨_, l, hl, _, _, hLaw⟩ := hValid
  obtain ⟨_, hI, hMom, hlz, _⟩ := hLaw z hzTube
  have hn := (hl.trans_le hlz).ne'
  have hUndo : DS.translate (-x) (DS.translate x v) = v := by
    rw [QG.Canonical.BH.FractionSymbol.translate_add, neg_add_cancel, translate_zero_amp]
  have hDist : lpNorm (fun k => u k sc - v k sc) 2 volume =
      lpNorm (fun k => z k sc - DS.translate x v k sc) 2 volume := by
    have h := scalar_L2_distance_translate hz (amplitude_translated hv x) (-x)
    rwa [hUndo] at h
  have h := hBound j hj i t ht u (amplitude_translated hz (-x))
  change xNorm 6 (toEnergy units ((S j).radialData u) - toEnergy units (scalar v)) ≤
    _ * lpNorm (fun k => u k sc - v k sc) 2 volume +
    _ * ‖centre (S j).probe (S j).cutoff u‖ + _ at h
  rw [hDist, stage_radialData_translate (S j) z (-x) hI hMom hn,
    stage_centre_translate (S j) z (-x) hI hMom hn, neg_add_eq_sub] at h
  exact h

end QG.Scalar.Fields
