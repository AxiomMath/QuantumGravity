import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleLabelDeriv
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleScalarContinuous
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleSpeedContinuous
import QG.Scalar.Dynamics.Einstein.Opening.OpeningNearLip
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSymbol
import QG.Scalar.Dynamics.Radiation.Profiles.BroadColourArc

/-! The retained opening arc gives the broad colour centre on its canonical energy path. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open QG.Scalar.Laboratory (newton_energy_label)
open private amplitude_of_ae_eq normAmp_ae_eq toAmp_toEnergy_ae from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private weightAmp_real_smul ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private bare_norm_le_weighted from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private idealColourAmp_ae_zero from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityPolar
open private ampLp_finite_sum from QG.Scalar.Fields.Operators.ShiftPlane

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The retained label equation determines the broad colour centre on either signed half
of the unit interval. The rate and speed use the same retained shells on the canonical
representative of the given path. -/
theorem opening_colour_centre {c : Constants} {N : ℕ}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c) {δ a : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) {j : ℕ} {z : Bool} {L : ℝ} {M T : Finset ℕ}
    (hRetained : OpeningRetained w.d j z L M T) (hL : 1 ≤ L)
    {f : ℝ → Amp} (hf : ∀ s, Amplitude (f s))
    (hfW : ∀ s m, Amplitude (weightAmp (labelWeight m) (f s)))
    (hd : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ m,
      HasDerivAt (fun q => ampLp (weightAmp (labelWeight m) (L • f q)))
        (ampLp (weightAmp (labelWeight m) (openingSpeed C w δ a j M T hL (hf s)))) s)
    {t : ℝ} (ht : |t| ≤ 1) :
    ∃ g α, BroadColourCentre C w δ a j z L t (fun s => toEnergy c (f s)) g α := by
  have hTime : uIcc (0 : ℝ) t ⊆ Icc (-1 : ℝ) 1 :=
    uIcc_subset_Icc (by norm_num) (abs_le.mp ht)
  have hL₀ := zero_lt_one.trans_le hL
  let y (s : ℝ) := toEnergy c (f s)
  let F (s : ℝ) := toAmp c (y s)
  let X (s : ℝ) := broadLabel c L y s
  let W := weightAmp (labelWeight 1)
  have hEq (s : ℝ) : F s =ᵐ[volume] f s := toAmp_toEnergy_ae c (f s)
  have hF (s : ℝ) : Amplitude (F s) := amplitude_of_ae_eq (hf s) (hEq s).symm
  have hWeightEq (m : ℕ) {u v : Amp} (he : u =ᵐ[volume] v) :
      weightAmp (labelWeight m) u =ᵐ[volume] weightAmp (labelWeight m) v := by
    filter_upwards [he] with k hk using congrArg (fun v => (labelWeight m k : ℂ) • v) hk
  have hFW (s : ℝ) (m : ℕ) : Amplitude (weightAmp (labelWeight m) (F s)) :=
    amplitude_of_ae_eq (hfW s m) (hWeightEq m (hEq s)).symm
  have hX (s : ℝ) : Amplitude (X s) := line_valid (hF s) L
  have hXW (s : ℝ) : Amplitude (W (X s)) := by
    change Amplitude (weightAmp (labelWeight 1) (L • F s))
    rw [weightAmp_real_smul]
    exact line_valid (hFW s 1) L
  have hOldWeight (s : ℝ) : Amplitude (W (L • f s)) := by
    dsimp only [W]
    rw [weightAmp_real_smul]
    exact line_valid (hfW s 1) L
  have hWeightedPath : (fun s => ampLp (W (X s))) = fun s => ampLp (W (L • f s)) :=
    funext fun s => ampLp_congr (hXW s) (hOldWeight s) (hWeightEq 1 ((hEq s).const_smul (L : ℂ)))
  have hFWCont : ContinuousOn (fun s => ampLp (W (F s))) (uIcc 0 t) := by
    have hXWCont : ContinuousOn (fun s => ampLp (W (X s))) (uIcc 0 t) := by
      rw [hWeightedPath]
      exact fun s hs => (hd s (hTime hs) 1).continuousAt.continuousWithinAt
    have hScale : (fun s => ampLp (W (F s))) = fun s => L⁻¹ • ampLp (W (X s)) := by
      funext s
      change ampLp (W (F s)) = L⁻¹ • ampLp (weightAmp (labelWeight 1) (L • F s))
      rw [weightAmp_real_smul, ampLp_real_smul (hFW s 1), inv_smul_smul₀ hL₀.ne']
    rw [hScale]
    exact hXWCont.const_smul L⁻¹
  have hWNorm : ContinuousOn (fun s => normAmp (W (F s))) (uIcc 0 t) :=
    hFWCont.norm.congr fun s _ => (ampLp_norm (hFW s 1)).symm
  obtain ⟨s₀, _, hMax⟩ := isCompact_uIcc.exists_isMaxOn ⟨0, left_mem_uIcc⟩ hWNorm
  let D := normAmp (W (F s₀)) + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos
  have hFD (s : ℝ) (hs : s ∈ uIcc 0 t) : normAmp (W (F s)) ≤ D :=
    (hMax hs).trans (le_add_of_nonneg_right zero_le_one)
  have hfD (s : ℝ) (hs : s ∈ uIcc 0 t) : normAmp (W (f s)) ≤ D :=
    (normAmp_ae_eq (hWeightEq 1 (hEq s))).ge.trans (hFD s hs)
  let V (s : ℝ) (i : ℕ) := broadNearDirection C w δ a j hL (hF s) i
  let V₀ (s : ℝ) (i : ℕ) := broadNearDirection C w δ a j hL (hf s) i
  have hV (s : ℝ) (i : ℕ) := (opening_near_valid C w δ a j hL (hF s) (hFW s) i).2
  have hV₀ (s : ℝ) (i : ℕ) := (opening_near_valid C w δ a j hL (hf s) (hfW s) i).2
  have hNearEq (s : ℝ) (hs : s ∈ uIcc 0 t) (i : ℕ) : V s i =ᵐ[volume] V₀ s i := by
    obtain ⟨K, _, hLip⟩ := opening_near_lip C w hδ ha hD 1 j hL i
    have hZero : normAmp (W (F s - f s)) = 0 := by
      rw [← normAmp_zero]
      apply normAmp_ae_eq
      filter_upwards [hWeightEq 1 (hEq s)] with k hk
      rw [show W (F s - f s) = W (F s) - W (f s) from weightAmp_sub _ _ _]
      exact sub_eq_zero.mpr hk
    have hBound : normAmp (W (V s i - V₀ s i)) ≤ K * normAmp (W (F s - f s)) :=
      hLip (hF s) (hf s) (hFW s) (hfW s) (hFD s hs) (hfD s hs)
    rw [hZero, mul_zero] at hBound
    have hSub := amplitude_sub (hV s i).1 (hV₀ s i).1
    have hSubW : Amplitude (W (V s i - V₀ s i)) := by
      dsimp only [W]
      rw [weightAmp_sub]
      exact amplitude_sub ((hV s i).2 1) ((hV₀ s i).2 1)
    have hZeroV := idealColourAmp_ae_zero hSub
      (le_antisymm ((bare_norm_le_weighted hSub 1 hSubW).trans hBound) (Real.sqrt_nonneg _))
    filter_upwards [hZeroV] with k hk using sub_eq_zero.mp hk
  let g (s : ℝ) := openingSpeed C w δ a j M T hL (hF s)
  let α (s : ℝ) := openingRate C w δ a j M T L (F s)
  have hSmooth (s : ℝ) : SmoothEnergy (y s) :=
    fun m => (newton_energy_label c m (hf s) (hfW s (m+1))).1
  have hSymbol (s : ℝ) := hRetained.symbol C w δ a hL (hF s)
  have hVelocity (s : ℝ) := (hSymbol s).weight (hSmooth s) 1
  have hSpeedEq (s : ℝ) (hs : s ∈ uIcc 0 t) :
      g s =ᵐ[volume] openingSpeed C w δ a j M T hL (hf s) := by
    have hSum : (∑ i ∈ M, V s i) =ᵐ[volume] ∑ i ∈ M, V₀ s i := by
      filter_upwards [ae_all_iff.mpr (hNearEq s hs)] with k hk
      rw [Finset.sum_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => hk i
    exact hSum.add (middle_speed_ae C w T hL (hF s) (hf s) (hEq s))
  have hDerivative (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun q => ampLp (W (X q))) (ampLp (W (g s))) s := by
    have he := hWeightEq 1 (hSpeedEq s hs)
    have hG₀ := amplitude_of_ae_eq (hVelocity s).2 he
    rw [hWeightedPath, ampLp_congr (hVelocity s).2 hG₀ he]
    exact hd s (hTime hs) 1
  have hLabel (s : ℝ) (hs : s ∈ uIcc 0 t) :=
    middle_label_deriv hX hXW (hVelocity s).1 (hVelocity s).2 (hDerivative s hs)
  have hFCont : ContinuousOn (fun s => ampLp (F s)) (uIcc 0 t) := by
    have hScale : (fun s => ampLp (F s)) = fun s => L⁻¹ • ampLp (X s) := by
      funext s
      change ampLp (F s) = L⁻¹ • ampLp (L • F s)
      rw [ampLp_real_smul (hF s), inv_smul_smul₀ hL₀.ne']
    rw [hScale]
    exact (show ContinuousOn (fun s => ampLp (X s)) (uIcc 0 t) from
      fun s hs => (hLabel s hs).1.continuousAt.continuousWithinAt).const_smul L⁻¹
  refine ⟨g, α, hF, fun s _ => ⟨hSmooth s, hL, hSymbol s⟩, ?_, ?_,
    fun s hs => (hLabel s hs).1, fun s hs => (hLabel s hs).2.1, fun s hs => (hLabel s hs).2.2⟩
  · change ContinuousOn (fun s =>
      (∑ i ∈ M, -(L^2 * broadNearScalar C w δ a j L (F s) i / c.hbar)) +
        ∑ i ∈ T, -(L^2 * (newtonCubicScalar C w i L (F s) / L^2) / c.hbar)) (uIcc 0 t)
    refine (continuousOn_finsetSum M fun i _ => ?_).add
      (middle_scalar_continuous C w T hL hF hFCont)
    have hNear := opening_near_scalar_continuous C w hδ ha 1 j hL i hF (fun s => hFW s 1) hFWCont
    exact ((continuousOn_const.mul hNear).div_const c.hbar).neg
  · have hNearCont (i : ℕ) : ContinuousOn (fun s => ampLp (V s i)) (uIcc 0 t) := by
      obtain ⟨K, _, hLip⟩ := opening_near_lip C w hδ ha hD 1 j hL i
      intro s hs
      apply (ampLp_tendsto (fun q => (hV q i).1) (hV s i).1).2
      have hW := (ampLp_tendsto (fun q => hFW q 1) (hFW s 1)).1 (hFWCont s hs)
      refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_
        (by simpa only [mul_zero] using hW.const_mul K)
      filter_upwards [self_mem_nhdsWithin] with q hq
      rw [← weightAmp_sub]
      have hSub := amplitude_sub (hV q i).1 (hV s i).1
      have hSubW : Amplitude (W (V q i - V s i)) := by
        dsimp only [W]
        rw [weightAmp_sub]
        exact amplitude_sub ((hV q i).2 1) ((hV s i).2 1)
      exact (bare_norm_le_weighted hSub 1 hSubW).trans
        (hLip (hF q) (hF s) (hFW q) (hFW s) (hFD q hq) (hFD s hs))
    refine ((continuousOn_finsetSum M fun i _ => hNearCont i).add
      (middle_speed_continuous C w T hL hF hFCont)).congr fun s _ => ?_
    obtain ⟨hSum, hLp⟩ := ampLp_finite_sum M (V s) (fun i => (hV s i).1)
    change ampLp ((∑ i ∈ M, V s i) + middleSpeed C w T hL (hF s)) =
      (∑ i ∈ M, ampLp (V s i)) + ampLp (middleSpeed C w T hL (hF s))
    rw [ampLp_add hSum (middle_support C w T hL (hF s)).1, hLp]

end QG.Scalar.Dynamics.Einstein
