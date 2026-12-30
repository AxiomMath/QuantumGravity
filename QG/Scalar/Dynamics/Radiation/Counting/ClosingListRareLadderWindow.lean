import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareTransfer

/-! The least signed dyadic enlargement and the small-strength graph limit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private graphBound_smul_rare graphBound_radius_rare graphBound_zero_rare
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion

variable {c : Constants} {x : Realized c}

/-- The least dyadic endpoint at or above the inverse-power floor. -/
def closingList_doublings (L b : ℕ → ℝ) (M : ℝ) (n : ℕ) : ℕ :=
  open Classical in
  if h : ∃ k : ℕ, (L n)^(-M) ≤ (2 : ℝ)^k*|b n| then Nat.find h else 0

/-- Enlarge by a nonnegative integral power of two, preserving the sign. -/
def closingList_doubledStrength (L b : ℕ → ℝ) (M : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ)^(closingList_doublings L b M n)*b n

private theorem closingList_doubling_window (L b : ℕ → ℝ) (M : ℝ) {n : ℕ} (hb : b n ≠ 0) :
    (L n)^(-M) ≤ |closingList_doubledStrength L b M n| ∧
      (closingList_doublings L b M n ≠ 0 →
        |closingList_doubledStrength L b M n| < 2*(L n)^(-M) ∧ |b n| < (L n)^(-M)) := by
  classical
  have hb₀ := abs_pos.mpr hb
  have hExists : ∃ k : ℕ, (L n)^(-M) ≤ (2 : ℝ)^k*|b n| := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (((L n)^(-M))/|b n|) (by norm_num : (1:ℝ) < 2)
    exact ⟨k, ((div_lt_iff₀ hb₀).mp hk).le⟩
  have hIndex : closingList_doublings L b M n = Nat.find hExists := by
    simp only [closingList_doublings, dite_eq_left hExists]
  have hAbs : |closingList_doubledStrength L b M n| = (2 : ℝ)^(Nat.find hExists)*|b n| := by
    rw [closingList_doubledStrength, hIndex, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^_)]
  refine ⟨hAbs ▸ Nat.find_spec hExists, ?_⟩
  intro hn
  rw [hIndex] at hn
  have hBefore := lt_of_not_ge (Nat.find_min hExists (show Nat.find hExists-1 < Nat.find hExists by omega))
  have hStart := lt_of_not_ge (Nat.find_min hExists (Nat.pos_of_ne_zero hn))
  refine ⟨?_, by simpa only [pow_zero, one_mul] using hStart⟩
  rw [hAbs]
  calc
    _ = 2*((2 : ℝ)^(Nat.find hExists-1)*|b n|) := by
      conv_lhs => rw [show Nat.find hExists = (Nat.find hExists-1)+1 by omega, pow_succ]
      ring
    _ < _ := mul_lt_mul_of_pos_left hBefore (by norm_num)

/-- The enlarged sequence has the same quiet count limit and differs
from the original by o(1/L). Its rare scale has the required floor. -/
theorem closingList_doubledStrength_limits {L b : ℕ → ℝ} (hsmall : SmallSignal L b)
    (hs : Tendsto (countScale L b) atTop (𝓝 0)) {M : ℝ} (hM : 1 < M) :
    let b' := closingList_doubledStrength L b M
    SmallSignal L b' ∧ Tendsto (countScale L b') atTop (𝓝 0) ∧
      Tendsto (fun n => L n*(b' n-b n)) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, (L n)^(-M) ≤ closingRareScale L b' n) := by
  let b' := closingList_doubledStrength L b M
  have hb : ∀ᶠ n in atTop, b n ≠ 0 :=
    hsmall.2.eventually (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))
  have hb' : ∀ᶠ n in atTop, b' n ≠ 0 := hb.mono fun n hn =>
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hn
  have hShift : Tendsto (fun n => L n*(b' n-b n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n => 3*(L n)^(-(M-1)))
    · filter_upwards [hb, hsmall.1.eventually_gt_atTop (0 : ℝ)] with n hn hL
      by_cases hN : closingList_doublings L b M n = 0
      · simp only [b', closingList_doubledStrength, hN, pow_zero, one_mul, sub_self, mul_zero, norm_zero]
        positivity
      · obtain ⟨hEnd, hStart⟩ := (closingList_doubling_window L b M hn).2 hN
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hL]
        calc
          _ ≤ L n*(|b' n|+|b n|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hL.le
          _ ≤ L n*(3*(L n)^(-M)) := mul_le_mul_of_nonneg_left (by dsimp only [b']; linarith) hL.le
          _ = 3*(L n)^(-(M-1)) := by
            rw [mul_left_comm]
            congr 1
            conv_lhs => arg 1; rw [← Real.rpow_one (L n)]
            rw [← Real.rpow_add hL]
            congr 1
            ring
    · have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hM)).comp hsmall.1).const_mul 3
      simpa only [Function.comp_apply, mul_zero] using h
  have hDiff : Tendsto (fun n => b' n-b n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n => ‖L n*(b' n-b n)‖)
    · filter_upwards [hsmall.1.eventually (eventually_ge_atTop (1 : ℝ))] with n hL
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hL)]
      exact le_mul_of_one_le_left (abs_nonneg _) hL
    · simpa only [norm_zero] using hShift.norm
  have hbT : Tendsto b atTop (𝓝 0) := hsmall.2.mono_right nhdsWithin_le_nhds
  have hb'T : Tendsto b' atTop (𝓝 0) := by
    simpa only [sub_add_cancel, add_zero] using hDiff.add hbT
  have hsmall' : SmallSignal L b' := by
    refine ⟨hsmall.1, tendsto_nhdsWithin_iff.mpr ⟨hb'T, ?_⟩⟩
    exact hb'
  have hCount : Tendsto (countScale L b') atTop (𝓝 0) := by
    have h := hs.add (hShift.mul (hb'T.add hbT))
    have hEq (n : ℕ) : countScale L b' n =
        countScale L b n + (L n*(b' n-b n))*(b' n+b n) := by simp only [countScale]; ring
    rw [zero_mul, add_zero] at h
    exact h.congr (fun n => (hEq n).symm)
  refine ⟨hsmall', hCount, hShift, ?_⟩
  exact hb.mono fun n hn => (closingList_doubling_window L b M hn).1.trans
    (le_add_of_nonneg_right (abs_nonneg _))

/-- The Taylor and order-two bounds on the actual unphased exit imply an
o(1) sub-half graph difference of the original and enlarged quotients. -/
theorem closingList_doubledStrength_graph (w : Field x) (d : History) {L b : ℕ → ℝ}
    (hsmall : SmallSignal L b) {M C D K : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hM : 2*C+2 < M)
    (hTaylor : ∀ᶠ n in atTop, ∃ u : x.H.E, ∀ t : ℝ, |t| ≤ 2*(L n)^(-M) →
      ‖closingSpectralRun w d (L n) t x.F.o-x.F.o-(t : ℂ) • u‖ ≤ D*(L n)^C*t^2)
    (hExit : ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ 2*(L n)^(-M) →
      x.F.energy.graphBound 2 (closingSpectralRun w d (L n) t x.F.o) K) :
    ∀ p ∈ Ico (0 : ℝ) (1/2), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      let A := fun t => closingSpectralRun w d (L n) t x.F.o
      let Q := closingList_exitQuotient A x.F.o
      x.F.energy.graphBound p (Q (b n)-Q (closingList_doubledStrength L b M n)) ε := by
  intro p hp ε hε
  let r := (2 : ℝ)^(-(1-p))
  let J := ‖x.F.o‖
  let B := (3*D+(3/2)*(K+J))*r/(1-r)*2^(1-p)
  have hr₀ : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hp.2])
  have hJ : 0 ≤ J := norm_nonneg _
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) hr₀) (sub_pos.mpr hr₁).le) (by positivity)
  have hVac : x.F.energy.graphBound 2 x.F.o J := by
    exact ⟨x.F.o, by rw [← x.Q.vacuum]; exact vacuum_power x 2, le_rfl⟩
  have hExpo : 0 < M*(1-p)-C := by
    have hM₀ : 0 < M := by linarith
    nlinarith [mul_pos hM₀ (sub_pos.mpr hp.2)]
  have hRate : Tendsto (fun n => B*(L n)^(-(M*(1-p)-C))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using ((tendsto_rpow_neg_atTop hExpo).comp hsmall.1).const_mul B
  have hb : ∀ᶠ n in atTop, b n ≠ 0 :=
    hsmall.2.eventually (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))
  filter_upwards [hTaylor, hExit, hb, hsmall.1.eventually (eventually_ge_atTop (1 : ℝ)),
    hRate.eventually (gt_mem_nhds hε)] with n hT hG hbn hL hRate
  obtain ⟨u, hT⟩ := hT
  let N := closingList_doublings L b M n
  let A := fun t => closingSpectralRun w d (L n) t x.F.o
  let Q := closingList_exitQuotient A x.F.o
  change x.F.energy.graphBound p (Q (b n)-Q ((2 : ℝ)^N*b n)) ε
  by_cases hN : N = 0
  · simpa only [hN, pow_zero, one_mul, sub_self] using graphBound_zero_rare (x := x) p hε.le
  have hL₀ := zero_lt_one.trans_le hL
  have hEnd := ((closingList_doubling_window L b M hbn).2 hN).1
  have hLad (k : ℕ) (hk : k ≤ N) : |(2 : ℝ)^k*b n| ≤ 2*(L n)^(-M) := by
    refine le_trans ?_ hEnd.le
    change |(2 : ℝ)^k*b n| ≤ |(2 : ℝ)^N*b n|
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^k),
      abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^N)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (abs_nonneg _)
  have hBd := closingList_exitQuotient_ladder A hbn hp
    (show 0 ≤ D*(L n)^C by positivity) hK hJ N hVac
    (fun k hk => hT _ (hLad k hk)) (fun k hk => hG _ (hLad k hk))
  have hNeg := graphBound_smul_rare (x := x) (-1) hBd
  rw [norm_neg, norm_one, one_mul, neg_one_smul, neg_sub] at hNeg
  refine graphBound_radius_rare hNeg (le_trans ?_ hRate.le)
  have hLc : 1 ≤ (L n)^C := Real.one_le_rpow hL hC
  have hR : 0 ≤ r/(1-r) := div_nonneg hr₀ (sub_pos.mpr hr₁).le
  change (3*(D*(L n)^C)+(3/2)*(K+J))*r/(1-r)*|(2 : ℝ)^N*b n|^(1-p)
      ≤ B*(L n)^(-(M*(1-p)-C))
  calc
    _ ≤ ((3*D+(3/2)*(K+J))*(L n)^C)*(r/(1-r))*(2*(L n)^(-M))^(1-p) := by
      rw [mul_div_assoc]
      apply mul_le_mul (mul_le_mul_of_nonneg_right ?_ hR)
      · exact Real.rpow_le_rpow (abs_nonneg _) (hLad N le_rfl) (by linarith [hp.2])
      · exact Real.rpow_nonneg (abs_nonneg _) _
      · positivity
      have h := le_mul_of_one_le_right (show 0 ≤ (3/2)*(K+J) by positivity) hLc
      nlinarith
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Real.rpow_nonneg hL₀.le _),
        ← Real.rpow_mul hL₀.le]
      dsimp only [B]
      calc
        _ = ((3*D+(3/2)*(K+J))*r/(1-r)*2^(1-p))*((L n)^C*(L n)^(-M*(1-p))) := by ring
        _ = _ := by rw [← Real.rpow_add hL₀]; congr 2; ring

end QG.Scalar.Dynamics.Radiation
