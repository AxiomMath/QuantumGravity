import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets

/-! Bounds for the literal shear on either free momentum slice. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology
open QG.Boson QG.ScalarModel
open QG.Scalar.Evaporation
open TerminalActualShearCutJets TerminalActualShearJets TerminalActualShearSymbol
open TerminalContractedPhase TerminalOuterSymbolBudget

namespace QG.Scalar.Laboratory

open private scale radius weightTerm from QG.Boson.Dyadic
open private translatedTriple_apply translatedTriple_smooth from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedPhase
open private eventually_cutWeight_eq_partialSum cut_window_card_le_two termWindow_leg_bounds
  weightTerm_eventuallyEq_zero weightTerm_contDiff norm_leg_le_radius scale_pos
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets
open private directionalJet_congr directionalJet_eq_fderiv directionalJet_affine
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterSymbolBudget

/-- The literal coefficient on the two independent outgoing momenta. -/
def whiteWickPairSymbol (c : Constants) (cut : ShearCut) (a : Spins 3)
    (k p : Space3) : ℂ :=
  actualSymbol c cut (translatedTriple (k + p, p)) a

private theorem translatedLiteral_jet_le (c : Constants) (cut : ShearCut) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ (n : ℕ) (k p u : Space3) (a : Spins 3) {t : ℝ},
      0 < t → t ≤ ‖k‖ →
      ContDiffAt ℝ ∞ (fun l => actualSymbol c cut (translatedTriple (l,p)) a) k ∧
      ‖directionalJet u n (fun l => actualSymbol c cut (translatedTriple (l,p)) a) k‖ ≤
        C n * (2 / t) ^ (1 / 2 : ℝ) * Real.log (2 + 2/t) *
          ((2 / t) * Real.sqrt (Real.log (2 + 2/t)) * ‖u‖) ^ n := by
  classical
  obtain ⟨B, hB, hBound⟩ := translated_weightTerm_uncutWhiteSymbol_jet_le c cut
  refine ⟨fun n => 2 * B n, fun n => mul_nonneg (by norm_num) (hB n), ?_⟩
  intro n k p u a t ht htk
  let Q := fun l : Space3 => translatedTriple (l, p)
  let F := fun i (l : Space3) =>
    (weightTerm cut (Q l) i : ℂ) * uncutWhiteSymbol c (Q l) a
  let S := 2 / t
  let T := Real.sqrt (Real.log (2 + S))
  have hS : 0 < S := div_pos (by norm_num) ht
  have hLog : 0 ≤ Real.log (2 + S) := Real.log_nonneg (by linarith)
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hQ : ContDiff ℝ ∞ Q :=
    translatedTriple_smooth.comp (contDiff_id.prodMk contDiff_const)
  have htr : t ≤ radius (Q k) := htk.trans (by simpa only [Q, translatedTriple_apply,
    Matrix.cons_val_zero, norm_neg] using norm_leg_le_radius (translatedTriple (k,p)) 0)
  have hr := ht.trans_le htr
  obtain ⟨N, hLocal, _⟩ := eventually_cutWeight_eq_partialSum cut hr
  let J := (Finset.range N).filter (fun i => Q k ∈ weightTermWindow cut i)
  have hJ (i : ℕ) (hi : i ∈ J) := (Finset.mem_filter.mp hi).2
  have hCard := cut_window_card_le_two cut (Q k) hr J hJ
  have hOff : ∀ᶠ l in 𝓝 k, ∀ i ∈ Finset.range N, i ∉ J →
      (weightTerm cut (Q l) i : ℂ) = 0 := by
    apply (eventually_all_finset (Finset.range N)).mpr
    intro i hi
    by_cases hj : i ∈ J
    · exact Eventually.of_forall fun _ hn => (hn hj).elim
    · exact ((weightTerm_eventuallyEq_zero
        (fun h => hj (Finset.mem_filter.mpr ⟨hi,h⟩))).comp_tendsto
          hQ.continuous.continuousAt.tendsto).mono fun _ hz _ => hz
  have hExpand : (fun l => actualSymbol c cut (Q l) a) =ᶠ[𝓝 k]
      fun l => ∑ i ∈ J, F i l := by
    filter_upwards [hLocal.comp_tendsto hQ.continuous.continuousAt.tendsto, hOff] with l hl ho
    change (cut.weight (Q l) : ℂ) = ∑ i ∈ Finset.range N, (weightTerm cut (Q l) i : ℂ) at hl
    rw [actualSymbol_eq_cut_smul, Complex.real_smul, hl, Finset.sum_mul]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hj
    change (weightTerm cut (Q l) i : ℂ) * uncutWhiteSymbol c (Q l) a = 0
    rw [ho i hi hj, zero_mul]
  have hAt (i : ℕ) (hi : i ∈ J) : ContDiffAt ℝ ∞ (F i) k := by
    have hLeg := termWindow_leg_bounds (hJ i hi)
    have hLeg₀ (j : Fin 3) : Q k j ≠ 0 := norm_pos_iff.mp
      ((mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr
        (Real.log_pos (by linarith [scale_pos cut i])))) (inv_pos.mpr (scale_pos cut i))).trans_le
          (hLeg j).1)
    exact ((weightTerm_contDiff cut i).comp hQ).contDiffAt.mul
      ((uncutWhiteSymbol_contDiffAt c a hLeg₀).comp k hQ.contDiffAt)
  have hSum :
      directionalJet u n (fun l => ∑ i ∈ J, F i l) k =
        ∑ i ∈ J, directionalJet u n (F i) k := by
    rw [directionalJet_eq_fderiv u k n (ContDiffAt.sum hAt),
      iteratedFDeriv_fun_sum_apply (fun i hi => (hAt i hi).of_le (by simp)), sum_apply]
    exact Finset.sum_congr rfl fun i hi => (directionalJet_eq_fderiv u k n (hAt i hi)).symm
  refine ⟨(ContDiffAt.sum hAt).congr_of_eventuallyEq hExpand, ?_⟩
  rw [directionalJet_congr u n hExpand, hSum]
  calc
    _ ≤ ∑ _ ∈ J, B n * S ^ (1/2 : ℝ) * Real.log (2 + S) * ((S*T) * ‖u‖)^n := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have hSi : scale cut i ≤ S := (le_div_iff₀ ht).mpr
        (((mul_le_mul_of_nonneg_left htr (scale_pos cut i).le).trans
          (cut.support (hJ i hi).1).2.le).trans_eq (by ring))
      have hLi : Real.log (2 + scale cut i) ≤ Real.log (2 + S) :=
        Real.log_le_log (by linarith [scale_pos cut i]) (by linarith)
      have hTi := Real.sqrt_le_sqrt hLi
      have hScale := mul_le_mul hSi hTi (Real.sqrt_nonneg _) hS.le
      have hLogi : 0 ≤ Real.log (2 + scale cut i) := Real.log_nonneg
        (by linarith [scale_pos cut i])
      have hSi0 := (scale_pos cut i).le
      have h := hBound n i k p u a
      rw [Real.rpow_add (scale_pos cut i), Real.rpow_natCast, pow_add,
        Real.sq_sqrt hLogi] at h
      refine h.trans ?_
      calc
        _ = B n * (scale cut i)^(1/2 : ℝ) * Real.log (2 + scale cut i) *
              (scale cut i * Real.sqrt (Real.log (2 + scale cut i)) * ‖u‖)^n := by
          simp only [mul_pow]
          ring
        _ ≤ _ := by
          exact mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hSi0 hSi (by norm_num)) (hB n)) hLi hLogi
                (mul_nonneg (hB n) (Real.rpow_nonneg hS.le _)))
            (pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_right hScale (norm_nonneg u)) _)
            (by positivity)
            (mul_nonneg (mul_nonneg (hB n) (Real.rpow_nonneg hS.le _)) hLog)
    _ = (J.card : ℝ) * (B n * S ^ (1/2 : ℝ) * Real.log (2 + S) * ((S*T) * ‖u‖)^n) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (B n * S ^ (1/2 : ℝ) * Real.log (2 + S) * ((S*T) * ‖u‖)^n) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hCard)
        (mul_nonneg (mul_nonneg (mul_nonneg (hB n) (Real.rpow_nonneg hS.le _)) hLog)
          (pow_nonneg (mul_nonneg (mul_nonneg hS.le hT) (norm_nonneg _)) _))
    _ = _ := by
      change 2 * (B n * S ^ (1/2 : ℝ) * Real.log (2 + S) * ((S*T) * ‖u‖)^n) =
        2 * B n * S ^ (1/2 : ℝ) * Real.log (2+S) * ((S*T) * ‖u‖)^n
      ring

private theorem translatedPair (k p : Space3) :
    translatedTriple (k + p, p) = ![-(k + p), k, p] := by
  funext i
  fin_cases i <;> simp [translatedTriple_apply]

private theorem whiteWickPairSymbol_swap (c : Constants) (cut : ShearCut) (a : Spins 3)
    (k p : Space3) :
    whiteWickPairSymbol c cut a k p =
      whiteWickPairSymbol c cut (a ∘ Equiv.swap (1 : Fin 3) 2) p k := by
  have he : translatedTriple (k + p, p) ∘ Equiv.swap (1 : Fin 3) 2 =
      translatedTriple (p + k, k) := by
    rw [translatedPair, translatedPair]
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def, add_comm]
  unfold whiteWickPairSymbol actualSymbol
  rw [← he, WhiteSymbol.average_invariant]

/-- At every point with input radius at least t, either outgoing slot
has the same derivative cost and the same uniform prefactor. Both
bounds are on the literal cut symbol in physical momentum. -/
theorem oneDate_whiteWick_outgoingJets (c : Constants) (cut : ShearCut) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ (n : ℕ) (k p u : Space3) (a : Spins 3) {t : ℝ},
        0 < t → t ≤ ‖k+p‖ →
        let M := C n * (2 / t) ^ (1 / 2 : ℝ) * Real.log (2 + 2/t) *
          ((2 / t) * Real.sqrt (Real.log (2 + 2/t)) * ‖u‖) ^ n
        (ContDiffAt ℝ ∞ (fun l => whiteWickPairSymbol c cut a l p) k ∧
          ‖directionalJet u n (fun l => whiteWickPairSymbol c cut a l p) k‖ ≤ M) ∧
        (ContDiffAt ℝ ∞ (whiteWickPairSymbol c cut a k) p ∧
          ‖directionalJet u n (whiteWickPairSymbol c cut a k) p‖ ≤ M) := by
  obtain ⟨C, hC, hB⟩ := translatedLiteral_jet_le c cut
  refine ⟨C, hC, fun n k p u a t ht hkp => ?_⟩
  have hFirst (k p : Space3) (a : Spins 3) (hkp : t ≤ ‖k+p‖) :
      ContDiffAt ℝ ∞ (fun l => whiteWickPairSymbol c cut a l p) k ∧
      ‖directionalJet u n (fun l => whiteWickPairSymbol c cut a l p) k‖ ≤
        C n * (2 / t) ^ (1 / 2 : ℝ) * Real.log (2 + 2/t) *
          ((2 / t) * Real.sqrt (Real.log (2 + 2/t)) * ‖u‖) ^ n := by
    let F := fun l : Space3 => actualSymbol c cut (translatedTriple (l,p)) a
    obtain ⟨hs, hb⟩ := hB n (k+p) p u a ht hkp
    refine ⟨ContDiffAt.comp (f := fun l : Space3 => l+p) (g := F) k hs
      (contDiffAt_id.add contDiffAt_const), ?_⟩
    have ha := directionalJet_affine (ContinuousLinearMap.id ℝ Space3)
      p u k n (f := F) (by simpa only [ContinuousLinearMap.id_apply, add_comm p k] using hs)
    simp only [ContinuousLinearMap.id_apply, add_comm p] at ha
    exact (congrArg norm ha).trans_le hb
  refine ⟨hFirst k p a hkp, ?_⟩
  rw [show whiteWickPairSymbol c cut a k =
    fun l => whiteWickPairSymbol c cut (a ∘ Equiv.swap 1 2) l k from
      funext (whiteWickPairSymbol_swap c cut a k)]
  exact hFirst p k _ (by simpa only [add_comm p k] using hkp)

/-- The physical support window of a nonzero coefficient with incoming
radius at least t. The same window holds for either outgoing slot. -/
theorem oneDate_whiteWick_outgoingBand (c : Constants) (cut : ShearCut) (a : Spins 3)
    {t : ℝ} (ht : 0 < t) (k p : Space3) (hkp : t ≤ ‖k+p‖)
    (h : whiteWickPairSymbol c cut a k p ≠ 0) :
    let band := {q : Space3 | t / (2 * Real.sqrt (Real.log (2 + 2/t))) < ‖q‖ ∧ ‖q‖ < 2}
    k ∈ band ∧ p ∈ band := by
  have hne : cut.weight (translatedTriple (k + p,p)) ≠ 0 :=
    fun he => h (actualSymbol_zero_of_cut_zero c cut he a)
  have hi : t ≤ ‖translatedTriple (k + p,p) 0‖ := by
    simpa only [translatedPair, Matrix.cons_val_zero, norm_neg] using hkp
  constructor
  · simpa [translatedPair] using
      dyadicWeight_frequency_band ht hi hne 1
  · simpa [translatedPair] using
      dyadicWeight_frequency_band ht hi hne 2

end QG.Scalar.Laboratory
