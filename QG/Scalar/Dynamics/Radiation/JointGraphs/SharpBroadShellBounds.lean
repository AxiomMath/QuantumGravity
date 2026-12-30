import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellBounds

/-! Uniform charge and centre prices on the broad shells of a signed path. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open QG.Canonical.RadialDelay (Windows)
open private subpower_zero_add from QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement
open private outgoing_subpower_of_comp from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingIdealWord
open private radialSubpower_const from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ}

/-- A single subpower coefficient at each order controls all the registered
shells and every time in the signed segment. -/
theorem broad_shell_bounds {W : Windows} {j₀ : ℕ} {w : SplittingWindows N c}
    (h : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w) {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop)
    (hPay : ∀ᶠ t in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage t) ≤ t)
    {t : ℝ} {y : ℕ → ℝ → Amp}
    (hy : ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
      SmoothEnergy (y n s) ∧ Amplitude (toAmp c (y n s)))
    (hD : BroadExtra c L t y) :
    ∃ A : ℕ → ℕ → ℝ, (∀ p, subpower atTop (fun n => Real.log (L n)) (A p) 0) ∧
      ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t, ∀ p, BroadShellBounds w (L n) (y n s) p (A p n) := by
  obtain ⟨D,hCost,hExtra⟩ := hD
  let logL (n : ℕ) := Real.log (L n)
  let stage (n : ℕ) := (W.stage (L n^32) : ℝ)
  let order (p : ℕ) := p+p+1+3
  let K (p : ℕ) := c.length^2 * (2/Real.sqrt c.hbar) * 2^((p+1)+2)
  let charge (p n : ℕ) := K p * |D ((p+1)+2) n|
  let cut (p n : ℕ) := (288 * stage n)^(order p) * |D (order p) n|
  let low (n : ℕ) := Real.sqrt 6 * |D 0 n|
  let A (p n : ℕ) := 1 + 2*stage n + charge p n + cut p n + low n
  have hLog : Tendsto logL atTop atTop := Real.tendsto_log_atTop.comp hL
  have hConst (a : ℝ) : subpower atTop logL (fun _ => a) 0 :=
    outgoing_subpower_of_comp hLog (radialSubpower_const a)
  have hAbs (m : ℕ) : subpower atTop logL (fun n => |D m n|) 0 := by
    simpa only [subpower, abs_abs] using hCost m
  have hAdd {F G : ℕ → ℝ} (hF : subpower atTop logL F 0) (hG : subpower atTop logL G 0) :
      subpower atTop logL (fun n => F n + G n) 0 := by
    intro ε hε
    filter_upwards [subpower_zero_add hLog hF hG ε hε] with n hn
    exact (abs_add_le _ _).trans ((le_abs_self _).trans hn)
  have hPow {F : ℕ → ℝ} (hF : subpower atTop logL F 0) (m : ℕ) :
      subpower atTop logL (fun n => F n ^ m) 0 := by
    induction m with
    | zero => simpa only [pow_zero] using hConst 1
    | succ m ih => simpa only [pow_succ] using closing_pair_subpower_mul hLog ih hF
  have hStage : subpower atTop logL stage 0 := broad_stage_log W hL hPay
  have hK (p : ℕ) : 0 ≤ K p := by dsimp only [K]; positivity
  have hStage₀ (n : ℕ) : 0 ≤ stage n := Nat.cast_nonneg _
  have hBounds (p n : ℕ) : 1 ≤ A p n ∧ 2*stage n ≤ A p n ∧ charge p n ≤ A p n ∧
      cut p n ≤ A p n ∧ low n ≤ A p n := by
    have hCharge₀ : 0 ≤ charge p n := mul_nonneg (hK p) (abs_nonneg _)
    have hCut₀ : 0 ≤ cut p n := by dsimp only [cut]; positivity [hStage₀ n]
    have hLow₀ : 0 ≤ low n := by dsimp only [low]; positivity
    dsimp only [A]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [hStage₀ n,hCharge₀,hCut₀,hLow₀]
  refine ⟨A,?_,?_⟩
  · intro p
    have hTwice := closing_pair_subpower_mul hLog (hConst 2) hStage
    have hCharge := closing_pair_subpower_mul hLog (hConst (K p)) (hAbs ((p+1)+2))
    have hCut := closing_pair_subpower_mul hLog
      (hPow (closing_pair_subpower_mul hLog (hConst 288) hStage) (order p)) (hAbs (order p))
    have hLow := closing_pair_subpower_mul hLog (hConst (Real.sqrt 6)) (hAbs 0)
    exact hAdd (hAdd (hAdd (hAdd (hConst 1) hTwice) hCharge) hCut) hLow
  · filter_upwards [hy,hExtra,hL.eventually_gt_atTop 0] with n hSmooth hExtra hL₀
    intro s hs p
    obtain ⟨hEnergy,hAmp⟩ := hSmooth s hs
    have hPath := hExtra s hs
    obtain ⟨hOne,hTwice,hCharge,hCut,hLow⟩ := hBounds p n
    refine ⟨hOne,?_,?_⟩
    · intro B u
      refine (broad_charge_label c (p+1) hEnergy hAmp (L n) B u).2.2.trans ?_
      exact (mul_le_mul_of_nonneg_left ((hPath ((p+1)+2)).1.trans (le_abs_self _)) (hK p)).trans hCharge
    · intro i hi radius d
      obtain ⟨hIndex,hWidth⟩ := broad_stage_dominate h i hi
      have hIndexA : w.J i ≤ A p n := (hIndex.trans (by linarith only [hStage₀ n] :
        stage n ≤ 2*stage n)).trans hTwice
      refine ⟨hIndexA,hWidth.trans hTwice,?_,?_⟩
      · have hAmpPos := broad_positive_valid c hEnergy hAmp (order p)
        refine (broad_center_cut w i (order p) hL₀ hAmp hAmpPos).trans ?_
        have hWidth₀ := zero_le_one.trans (idealColourCut_stage w i).1
        have hScale : 144 * wickVertexDyadicStageLength (w.J i) ≤ 288 * stage n := by
          linarith only [hWidth]
        have hPower := pow_le_pow_left₀ (mul_nonneg (by norm_num) hWidth₀) hScale (order p)
        have hPosNorm := (hPath (order p)).2.1
        rw [mul_assoc]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul hPower (hPosNorm.trans (le_abs_self _))
          (Real.sqrt_nonneg _) (pow_nonneg (by positivity [hStage₀ n]) _)) hL₀.le).trans ?_
        exact mul_le_mul_of_nonneg_left hCut hL₀.le
      · have hInverseAmp := (hPath 0).2.2.1
        have hInverseNorm := (hPath 0).2.2.2.trans (le_abs_self _)
        refine (broad_center_low w i hL₀ hAmp hInverseAmp).trans ?_
        have hRoot : Real.sqrt (6*L n/radius) = Real.sqrt 6 * Real.sqrt (L n/radius) := by
          rw [mul_div_assoc, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 6)]
        rw [hRoot]
        refine (mul_le_mul_of_nonneg_left hInverseNorm (by positivity)).trans ?_
        calc
          _ = L n * Real.sqrt (L n/radius) * low n := by dsimp only [low]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hLow (by positivity)

end QG.Scalar.Dynamics.Radiation
