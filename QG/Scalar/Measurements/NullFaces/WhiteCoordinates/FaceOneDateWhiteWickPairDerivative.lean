import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickCutDerivative

noncomputable section

open Filter Set
open scoped Classical ContDiff Topology
open QG.Boson QG.ScalarModel
open QG.Scalar.Evaporation
open TerminalActualShearCutJets TerminalActualShearJets TerminalActualShearSymbol
open TerminalContractedPhase TerminalContractedShell

namespace QG.Scalar.Laboratory

open private scale radius weightTerm from QG.Boson.Dyadic
open private scale_pos norm_leg_le_radius weightTerm_contDiff weightTerm_eventuallyEq_zero
  termWindow_leg_bounds eventually_cutWeight_eq_partialSum cut_window_card_le_two
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets
open private translatedPair from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickOutgoingJets

set_option maxHeartbeats 900000

private theorem wick_literal_fderiv_le (c : Constants) (cut : ShearCut) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ (n : ℕ) (k : Shell 3) (a : Spins 3) {t : ℝ},
      0 < t → t ≤ radius k → ContDiffAt ℝ ∞ (fun l => actualSymbol c cut l a) k ∧
        ‖iteratedFDeriv ℝ n (fun l => actualSymbol c cut l a) k‖ ≤
          C n * (2/t) ^ (1/2 : ℝ) * Real.log (2+2/t) *
            ((2/t) * Real.sqrt (Real.log (2+2/t)))^n := by
  obtain ⟨B, hB, hTerm⟩ := oneDate_whiteWick_term_fderiv_le c cut
  refine ⟨fun n => 2 * B n, fun n => mul_nonneg (by norm_num) (hB n), ?_⟩
  intro n k a t ht htr
  let S := 2/t
  let T := Real.sqrt (Real.log (2+S))
  let F := fun i (l : Shell 3) =>
    (weightTerm cut l i : ℂ) * uncutWhiteSymbol c l a
  have hS : 0 < S := div_pos (by norm_num) ht
  have hLog : 0 ≤ Real.log (2+S) := Real.log_nonneg (by linarith)
  have hr := ht.trans_le htr
  obtain ⟨N, hLocal, _⟩ := eventually_cutWeight_eq_partialSum cut hr
  let J := (Finset.range N).filter (fun i => k ∈ weightTermWindow cut i)
  have hJ (i : ℕ) (hi : i ∈ J) := (Finset.mem_filter.mp hi).2
  have hCard := cut_window_card_le_two cut k hr J hJ
  have hOff : ∀ᶠ l in 𝓝 k, ∀ i ∈ Finset.range N, i ∉ J →
      (weightTerm cut l i : ℂ) = 0 := by
    apply (eventually_all_finset (Finset.range N)).mpr
    intro i hi
    by_cases hj : i ∈ J
    · exact Eventually.of_forall fun _ hn => (hn hj).elim
    · exact (weightTerm_eventuallyEq_zero
        (fun h => hj (Finset.mem_filter.mpr ⟨hi,h⟩))).mono fun _ hz _ => hz
  have hExpand : (fun l => actualSymbol c cut l a) =ᶠ[𝓝 k]
      fun l => ∑ i ∈ J, F i l := by
    filter_upwards [hLocal, hOff] with l hl ho
    change (cut.weight l : ℂ) = ∑ i ∈ Finset.range N, (weightTerm cut l i : ℂ) at hl
    rw [actualSymbol_eq_cut_smul, Complex.real_smul, hl, Finset.sum_mul]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hj
    change (weightTerm cut l i : ℂ) * uncutWhiteSymbol c l a = 0
    rw [ho i hi hj, zero_mul]
  have hAt (i : ℕ) (hi : i ∈ J) : ContDiffAt ℝ ∞ (F i) k := by
    have hLeg := termWindow_leg_bounds (hJ i hi)
    have hLeg₀ (j : Fin 3) : k j ≠ 0 := norm_pos_iff.mp
      ((mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr
        (Real.log_pos (by linarith [scale_pos cut i])))) (inv_pos.mpr (scale_pos cut i))).trans_le
          (hLeg j).1)
    exact (weightTerm_contDiff cut i).contDiffAt.mul (uncutWhiteSymbol_contDiffAt c a hLeg₀)
  refine ⟨(ContDiffAt.sum hAt).congr_of_eventuallyEq hExpand, ?_⟩
  rw [(hExpand.iteratedFDeriv ℝ n).eq_of_nhds,
    iteratedFDeriv_fun_sum_apply (fun i hi => (hAt i hi).of_le (by simp))]
  let A := B n * S ^ (1/2 : ℝ) * Real.log (2+S) * (S*T)^n
  have hA : 0 ≤ A := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (hB n) (Real.rpow_nonneg hS.le _)) hLog)
      (pow_nonneg (mul_nonneg hS.le (Real.sqrt_nonneg _)) _)
  calc
    _ ≤ ∑ _ ∈ J, A := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have hSi₀ := scale_pos cut i
      have hSi : scale cut i ≤ S := (le_div_iff₀ ht).mpr
        (((mul_le_mul_of_nonneg_left htr hSi₀.le).trans
          (cut.support (hJ i hi).1).2.le).trans_eq (by ring))
      have hLi : Real.log (2 + scale cut i) ≤ Real.log (2+S) :=
        Real.log_le_log (by linarith) (by linarith)
      have hLogi := Real.log_nonneg (show 1 ≤ 2 + scale cut i by linarith)
      have hScale : scale cut i * Real.sqrt (Real.log (2 + scale cut i)) ≤ S*T :=
        mul_le_mul hSi (Real.sqrt_le_sqrt hLi) (Real.sqrt_nonneg _) hS.le
      refine (hTerm n i k a).trans ?_
      rw [Real.rpow_add hSi₀, Real.rpow_natCast, pow_add, Real.sq_sqrt hLogi]
      calc
        _ = B n * (scale cut i)^(1/2 : ℝ) * Real.log (2 + scale cut i) *
              (scale cut i * Real.sqrt (Real.log (2 + scale cut i)))^n := by
          rw [mul_pow]; ring
        _ ≤ A := by
          exact mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hSi₀.le hSi (by norm_num)) (hB n)) hLi hLogi (mul_nonneg (hB n) (Real.rpow_nonneg hS.le _)))
            (pow_le_pow_left₀ (by positivity) hScale n) (by positivity)
            (mul_nonneg (mul_nonneg (hB n) (Real.rpow_nonneg hS.le _)) hLog)
    _ = (J.card : ℝ) * A := by simp [nsmul_eq_mul]
    _ ≤ 2 * A := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hA
    _ = _ := by change 2 * A = 2 * B n * S ^ (1/2 : ℝ) * Real.log (2+S) * (S*T)^n
                dsimp [A]; ring

private def wickPlaneChart : Plane →L[ℝ] Shell 3 :=
  ContinuousLinearMap.pi ![-(ContinuousLinearMap.fst ℝ Space3 Space3 +
    ContinuousLinearMap.snd ℝ Space3 Space3), ContinuousLinearMap.fst ℝ Space3 Space3,
    ContinuousLinearMap.snd ℝ Space3 Space3]

private theorem wickPlaneChart_apply (q : Plane) : wickPlaneChart q = ![-(q.1+q.2), q.1, q.2] := by
  funext j
  fin_cases j <;> rfl

private theorem wickPlaneChart_norm : ‖wickPlaneChart‖ ≤ 2 := by
  apply wickPlaneChart.opNorm_le_bound (by norm_num)
  intro q
  rw [wickPlaneChart_apply]
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro j
  have h₁ : ‖q.1‖ ≤ ‖q‖ := le_max_left _ _
  have h₂ : ‖q.2‖ ≤ ‖q‖ := le_max_right _ _
  fin_cases j
  · change ‖-(q.1+q.2)‖ ≤ 2 * ‖q‖
    rw [norm_neg]
    exact (norm_add_le _ _).trans (by linarith)
  · change ‖q.1‖ ≤ 2 * ‖q‖
    linarith [norm_nonneg q]
  · change ‖q.2‖ ≤ 2 * ‖q‖
    linarith [norm_nonneg q]

/-- All mixed physical outgoing derivatives, uniform in the incoming cutoff and spins.
The operator norm uses the maximum of the two Euclidean norms on the free plane. -/
theorem oneDate_whiteWick_pair_fderiv_le (c : Constants) (cut : ShearCut) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ (n : ℕ) (q : Plane) (a : Spins 3) {t : ℝ},
      0 < t → t ≤ ‖q.1+q.2‖ →
      ContDiffAt ℝ ∞ (fun w : Plane => whiteWickPairSymbol c cut a w.1 w.2) q ∧
        ‖iteratedFDeriv ℝ n (fun w : Plane => whiteWickPairSymbol c cut a w.1 w.2) q‖ ≤
          C n * (2/t) ^ (1/2 : ℝ) * Real.log (2+2/t) *
            (2 * ((2/t) * Real.sqrt (Real.log (2+2/t))))^n := by
  obtain ⟨C, hC, hBound⟩ := wick_literal_fderiv_le c cut
  refine ⟨C, hC, fun n q a t ht hq => ?_⟩
  have hRad : t ≤ radius (wickPlaneChart q) :=
    hq.trans (by simpa only [wickPlaneChart_apply, Matrix.cons_val_zero, norm_neg]
      using norm_leg_le_radius (wickPlaneChart q) 0)
  obtain ⟨hs, hb⟩ := hBound n (wickPlaneChart q) a ht hRad
  let F := fun l : Shell 3 => actualSymbol c cut l a
  have he : (fun w : Plane => whiteWickPairSymbol c cut a w.1 w.2) =
      fun w => F (wickPlaneChart w) := by
    funext w
    simp only [whiteWickPairSymbol, F, wickPlaneChart_apply, translatedPair]
  rw [he]
  refine ⟨ContDiffAt.comp (f := wickPlaneChart) (g := F) q hs
    wickPlaneChart.contDiff.contDiffAt, ?_⟩
  have hAff := wick_fderiv_affine_le wickPlaneChart 0 q n (f := F)
    (by simpa only [zero_add] using hs)
  simp only [zero_add] at hAff
  refine hAff.trans ((mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) wickPlaneChart_norm n)
    (by positivity) ?_).trans_eq ?_)
  · exact (norm_nonneg _).trans hb
  · rw [mul_pow 2 ((2 / t) * Real.sqrt (Real.log (2 + 2 / t))) n]
    ring

end QG.Scalar.Laboratory
