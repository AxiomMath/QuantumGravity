import QG.Scalar.Dynamics.Einstein.Opening.OpeningArc
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellBounds
import QG.Scalar.Laboratory.Newton.Flow.NewtonInverseFrequency

/-! Frequency moments of the retained opening arc on the signed segment. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open QG.Scalar.Laboratory (newton_energy_label)
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private weightAmp_real_smul ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private labelWeight_nonneg weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private inv_sqrt_le_labelWeight from QG.Scalar.Laboratory.Newton.Flow.NewtonInverseFrequency

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- On the signed segment the arc has polynomial moments and an admissible
inverse half weight, bounded simultaneously in all orders by log-subpower prices. -/
theorem OpeningArc.extra {c : Constants} {N : ℕ}
    {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {δ a : ℝ} {j : ℕ → ℕ} {z : Bool} {L b : ℕ → ℝ}
    {x : ℕ → Amp} {f : ℕ → ℝ → Amp}
    (h : OpeningArc C w δ a j z L x f) (hx : MiddleInput b x)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0)) {t : ℝ} (ht : |t| ≤ 1) :
    BroadExtra c L t (fun n s => toEnergy c (f n s)) := by
  let W (n m : ℕ) (s : ℝ) := normAmp (weightAmp (labelWeight m) (f n s))
  have hZero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hTime : uIcc (0 : ℝ) t ⊆ Icc (-1 : ℝ) 1 := uIcc_subset_Icc hZero (abs_le.mp ht)
  have hMax : ∀ᶠ n in atTop, ∀ m : ℕ, ∃ q ∈ Icc (-1 : ℝ) 1,
      ∀ s ∈ Icc (-1 : ℝ) 1, W n m s ≤ W n m q := by
    filter_upwards [h.motion] with n hMotion m
    obtain ⟨hLn, _, _, _, hDeriv⟩ := hMotion
    have hPos := zero_lt_one.trans_le hLn
    let F (s : ℝ) := ampLp (weightAmp (labelWeight m) (L n • f n s))
    have hCont : ContinuousOn F (Icc (-1 : ℝ) 1) :=
      fun s hs => ((hDeriv s hs).2 m).continuousAt.continuousWithinAt
    have hNorm (s : ℝ) : ‖F s‖ = L n * W n m s := by
      dsimp only [F, W]
      rw [weightAmp_real_smul, ampLp_real_smul (h.weighted n s m),
        norm_smul, Real.norm_of_nonneg hPos.le, ampLp_norm (h.weighted n s m)]
    obtain ⟨q, hq, hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hZero⟩ hCont.norm
    refine ⟨q, hq, fun s hs => le_of_mul_le_mul_left ?_ hPos⟩
    have hBound : ‖F s‖ ≤ ‖F q‖ := hMax hs
    simpa only [hNorm] using hBound
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hMax
  have hChoice (n m : ℕ) : ∃ q ∈ Icc (-1 : ℝ) 1, n₀ ≤ n →
      ∀ s ∈ Icc (-1 : ℝ) 1, W n m s ≤ W n m q := by
    by_cases hn : n₀ ≤ n
    · obtain ⟨q, hq, hBound⟩ := hn₀ n hn m
      exact ⟨q, hq, fun _ => hBound⟩
    · exact ⟨0, hZero, fun hn' => (hn hn').elim⟩
  choose q hq hBound using hChoice
  let A (m n : ℕ) := W n m (q n m)
  have hA (m n : ℕ) : 0 ≤ A m n := Real.sqrt_nonneg _
  have hSmall (m : ℕ) : Tendsto (A m) atTop (𝓝 0) := by
    obtain ⟨K, _, hSize⟩ := hx.size m
    apply squeeze_zero' (Eventually.of_forall (hA m)) ?_
      (by simpa only [mul_zero] using hb.const_mul (2*K))
    filter_upwards [h.growth m, hSize] with n hGrowth hIn
    exact (hGrowth _ (hq n m)).trans
      ((mul_le_mul_of_nonneg_left hIn (by norm_num)).trans_eq (mul_assoc _ _ _).symm)
  let D (m n : ℕ) := Real.sqrt c.hbar * A (m+1) n + A m n + A 0 n
  refine ⟨D, ?_, ?_⟩
  · intro m ε hε
    have hD : Tendsto (D m) atTop (𝓝 0) := by
      simpa only [D, mul_zero, add_zero] using
        (((hSmall (m+1)).const_mul (Real.sqrt c.hbar)).add (hSmall m)).add (hSmall 0)
    filter_upwards [hD.eventually_le_const zero_lt_one,
      (Real.tendsto_log_atTop.comp hL).eventually_ge_atTop 1] with n hn hLog
    rw [abs_of_nonneg (add_nonneg
      (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hA (m+1) n)) (hA m n)) (hA 0 n)), zero_add]
    exact hn.trans (Real.one_le_rpow hLog hε.le)
  · filter_upwards [eventually_ge_atTop n₀] with n hn s hs m
    have hLabel (k : ℕ) : W n k s ≤ A k n := hBound n k hn s (hTime hs)
    have hRound := toAmp_toEnergy c (f n s)
    have hBudget {v : Space3 → ℝ} {k : ℕ} (hv : Measurable v)
        (hDom : ∀ p, |v p| ≤ (1 : ℝ) * |labelWeight k p|) :
        Amplitude (weightAmp v (toAmp c (toEnergy c (f n s)))) ∧
        normAmp (weightAmp v (toAmp c (toEnergy c (f n s)))) ≤ A k n := by
      obtain ⟨hValid, hPrice⟩ :=
        weightAmp_budget (h.valid n s) hv (h.weighted n s k) zero_le_one hDom
      have hEq : weightAmp v (toAmp c (toEnergy c (f n s))) =ᵐ[volume] weightAmp v (f n s) :=
        hRound.mono fun p hp => by simp only [weightAmp, hp]
      have hPrice' : normAmp (weightAmp v (f n s)) ≤ W n k s := by
        simpa only [one_mul] using hPrice
      exact ⟨(amplitude_congr hEq).mpr hValid,
        (normAmp_congr hEq).trans_le (hPrice'.trans (hLabel k))⟩
    have hPoly := hBudget (k := m) (v := fun k => (1 + ‖k‖)^m) (by fun_prop) (fun k => by
      rw [one_mul, abs_of_nonneg (by positivity : 0 ≤ (1 + ‖k‖)^m),
        abs_of_nonneg (labelWeight_nonneg m k), labelWeight]
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)))
    have hInfra := hBudget (k := 0) (v := fun k => ‖k‖ ^ (-(1/2) : ℝ)) (by fun_prop) (fun k => by
      rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        abs_of_nonneg (labelWeight_nonneg 0 k)]
      simpa only [Real.sqrt_eq_rpow, Real.rpow_neg (norm_nonneg k)] using inv_sqrt_le_labelWeight k)
    have hEnergy : xNorm m (toEnergy c (f n s)) ≤ Real.sqrt c.hbar * A (m+1) n :=
      (newton_energy_label c m (h.valid n s) (h.weighted n s (m+1))).2.trans
        (mul_le_mul_of_nonneg_left (hLabel (m+1)) (Real.sqrt_nonneg _))
    have hEnergyNonneg : 0 ≤ Real.sqrt c.hbar * A (m+1) n :=
      mul_nonneg (Real.sqrt_nonneg _) (hA (m+1) n)
    refine ⟨hEnergy.trans ?_, hPoly.2.trans ?_, hInfra.1, hInfra.2.trans ?_⟩ <;>
      dsimp only [D] <;> linarith only [hA m n, hA 0 n, hEnergyNonneg]

end QG.Scalar.Dynamics.Einstein
