import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeIterate
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeLinear
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeSoft
import QG.Scalar.Dynamics.Einstein.MarkedWords.CutProbeError
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbePrice
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeDyad

/-! The simultaneous caps of the full bare probe from its dyadic pieces. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.Boson QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation

open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private local_pair_zero from QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalKick
open private probeIterate_band probeIterate_band_measurable probeIterate_add_error
  from QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeIterate

set_option autoImplicit false

private theorem probeCaps_weyl_split (c : Constants) {f : Amp} (hf : Amplitude f)
    {lo hi : ℝ} (hEdge : lo ≤ hi) (v : completedHilbert.E) :
    (lateShear c).W completedSectors whiteBasis ({k : Space3 | ‖k‖ ≤ hi}.indicator f) v =
      (lateShear c).W completedSectors whiteBasis ((probeIterate_band lo hi).indicator f)
        ((lateShear c).W completedSectors whiteBasis ({k : Space3 | ‖k‖ ≤ lo}.indicator f) v) := by
  let V := probeIterate_band lo hi
  let upper := V.indicator f
  let lower := {k : Space3 | ‖k‖ ≤ lo}.indicator f
  have hUpper : Amplitude upper := amplitude_indicator hf (probeIterate_band_measurable lo hi)
  have hLower : Amplitude lower :=
    amplitude_indicator hf (measurableSet_le measurable_norm measurable_const)
  have hSum : upper + lower = {k : Space3 | ‖k‖ ≤ hi}.indicator f := by
    funext k
    by_cases hk : ‖k‖ ≤ lo
    · simp [upper, lower, V, probeIterate_band, not_lt.mpr hk, hk, hk.trans hEdge]
    · have hMem : k ∈ V ↔ ‖k‖ ≤ hi := by
        change (lo < ‖k‖ ∧ ‖k‖ ≤ hi) ↔ ‖k‖ ≤ hi
        exact ⟨And.right, fun hki => ⟨lt_of_not_ge hk, hki⟩⟩
      have hOut : k ∉ {k : Space3 | ‖k‖ ≤ lo} := hk
      simp only [Pi.add_apply, upper, lower, indicator_of_notMem hOut, add_zero]
      by_cases hki : ‖k‖ ≤ hi
      · exact (indicator_of_mem (hMem.mpr hki) f).trans
          (indicator_of_mem (s := {k : Space3 | ‖k‖ ≤ hi}) hki f).symm
      · exact (indicator_of_notMem (fun hV => hki (hMem.mp hV)) f).trans
          (indicator_of_notMem (s := {k : Space3 | ‖k‖ ≤ hi}) hki f).symm
  have hZero : pairAmp upper lower = 0 := local_pair_zero (V := V)
    (Eventually.of_forall fun _ hk => indicator_of_notMem hk _)
    (Eventually.of_forall fun k hk => by
      have hOut : k ∉ {k : Space3 | ‖k‖ ≤ lo} := not_le.mpr hk.1
      exact indicator_of_notMem hOut _)
  have hPhase : ordinaryPhase upper lower = 1 := real_phase (by
    rw [← pair_conj upper lower, hZero, map_zero])
  have hMul := (lateShear c).W_mul completedSectors whiteBasis hUpper hLower v
  rw [hPhase, one_smul, hSum] at hMul
  exact hMul.symm

/-- Simultaneous cap propagation for the full probe from its short steps
on the low dyads and the ordinary high-frequency displacement. -/
theorem probe_caps_of_dyads (c : Constants) (z : Label) {m : ℕ} (hm : 0 < m)
    (h : ∀ᶠ d : ℝ in atTop, ∀ j : ℕ, ∀ a : ProbePoint, ∀ T ≥ (1 : ℝ),
      let r := (2 : ℝ)^j
      let f := {k : Space3 | r⁻¹ < ‖k‖ ∧ ‖k‖ ≤ 2*r⁻¹}.indicator (probeLeg c z a)
      let U := (lateShear c).W completedSectors whiteBasis ((m : ℝ)⁻¹ • f)
      let T' := (1+r^(-(1/2) : ℝ))*T
      ∀ v, ShiftCap c (T*d) v → SquareCap c (T*d^(17/20 : ℝ)) v →
        ∃ y, ShiftCap c (T'*d) y ∧ SquareCap c (T'*d^(17/20 : ℝ)) y ∧
          ‖y‖ ≤ ‖v‖ ∧ ‖U v-y‖ ≤ 2*Real.exp (-(d^(1/2 : ℝ)+(j : ℝ)))*‖v‖) :
    CappedMotion c (bareProbe (lateShear c) whiteBasis z) := by
  intro K hK
  obtain ⟨D, hD, hLow⟩ := probeLow_iterate c z hm h K hK
  have hD₁ := hK.trans hD
  have hD₂ : D ≤ 2*D := le_mul_of_one_le_left (zero_le_one.trans hD₁) (by norm_num)
  refine ⟨2*D, hD.trans hD₂, fun N hN => ?_⟩
  have hOrder : 0 ≤ N+1 := by positivity
  filter_upwards [hLow (N+1) hOrder,
    probeLinear_caps (c := c) z hD₁ hOrder,
    cutProbe_error (c := c) z hK hOrder,
    eventually_ge_atTop (4 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/25)).eventually_ge_atTop 2]
    with d hLowD hLinearD hCutD hLarge hEdge a v hvCap hvSquare
  have hd := (show (1 : ℝ) ≤ 4 by norm_num).trans hLarge
  have hd₀ := zero_lt_one.trans_le hd
  let ε := d^(-(N+1))
  have hε : 0 < ε := Real.rpow_pos_of_pos hd₀ _
  obtain ⟨j, hSoft⟩ := probeSoft_small (c := c) z a
    (D := K*d) (ε := ε) (mul_nonneg (zero_le_one.trans hK) hd₀.le) hε
  obtain ⟨y, hyCap, hySquare, hyNorm, hyErr⟩ := hLowD j a v hvCap hvSquare
  obtain ⟨w, hwCap, hwSquare, hwNorm, hwErr⟩ :=
    hLinearD a (D*d^(17/20 : ℝ)) y hyCap hySquare
  let r := 2*((2 : ℝ)^j)⁻¹
  let R := d^(2/25 : ℝ)
  let f := probeLeg c z a
  let W (g : Amp) := (lateShear c).W completedSectors whiteBasis g
  let hard := (probeIterate_band 2 R).indicator f
  let lowPrefix := (probeIterate_band r 2).indicator f
  let soft := {k : Space3 | ‖k‖ ≤ r}.indicator f
  have hr : r ≤ 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)))
      (by norm_num : (0 : ℝ) ≤ 2)
  have hf : Amplitude f := probeLeg_valid z a
  have hHard : Amplitude hard := amplitude_indicator hf (probeIterate_band_measurable _ _)
  have hOrd : W hard = completedSectors.displacement hard := shear_W_gt_two hHard
    (Eventually.of_forall fun k hk => by
      have hOut : k ∉ probeIterate_band 2 R := fun hIn => hk.not_gt hIn.1
      exact indicator_of_notMem hOut _)
  have hSplit : cutProbe c z d a v = W hard (W lowPrefix (W soft v)) := calc
    _ = W hard (W ({k : Space3 | ‖k‖ ≤ 2}.indicator f) v) :=
      probeCaps_weyl_split c hf hEdge v
    _ = _ := congrArg (W hard) (probeCaps_weyl_split c hf hr v)
  have hSoftErr : ‖W soft v-v‖ ≤ ε*‖v‖ := hSoft v hvCap
  have hPrefixErr : ‖W lowPrefix (W soft v)-y‖ ≤ ε*‖v‖ + ε*‖v‖ :=
    probeIterate_add_error (W lowPrefix) hSoftErr hyErr
  have hHardErr : ‖W hard y-w‖ ≤ ε*‖v‖ := by
    rw [hOrd]
    exact hwErr.trans (mul_le_mul_of_nonneg_left hyNorm hε.le)
  have hCutApprox : ‖cutProbe c z d a v-w‖ ≤ (ε*‖v‖ + ε*‖v‖) + ε*‖v‖ := by
    rw [hSplit]
    exact probeIterate_add_error (W hard) hPrefixErr hHardErr
  refine ⟨w, hwCap, ShiftRows.square_cap_mono hwSquare
    (mul_le_mul_of_nonneg_right hD₂ (Real.rpow_nonneg hd₀.le _)), hwNorm.trans hyNorm, ?_⟩
  change ‖W f v-w‖ ≤ _
  calc
    _ ≤ ‖W f v-cutProbe c z d a v‖ + ‖cutProbe c z d a v-w‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε*‖v‖ + ((ε*‖v‖ + ε*‖v‖) + ε*‖v‖) := add_le_add (hCutD a v hvCap) hCutApprox
    _ = (4*d^(-(N+1)))*‖v‖ := by dsimp only [ε]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (shift_absorb_dyad hd hLarge) (norm_nonneg v)

end QG.Scalar.Dynamics.Radiation
