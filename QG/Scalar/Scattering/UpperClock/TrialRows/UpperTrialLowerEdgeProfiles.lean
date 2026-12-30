import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLowerEdge

/-! The two lower ramps share the original upper taper. -/

noncomputable section
open MeasureTheory Metric Set
open scoped ContDiff

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion

/-- The part of the original taper above the lower ramp. Its continuous
extension through low frequencies equals one there. -/
def trialUpperEdge (F : Profiles) (j : ℕ) (w : ℝ) : ℝ :=
  let b := 8 * Real.log (bandScale j)
  Real.cos (F.turn ((Real.log (max 1 w) - b) / b))

/-- Move just the lower ramp by the positive factor `q`. The exterior
profiles retain `q = 1`; the signed correction also uses `q = 2`. -/
def trialThetaAtLowerEdge (F : Profiles) (j : ℕ) (q w : ℝ) : ℝ :=
  F.step (w * Real.exp ((j : ℝ)^4) / q) * trialUpperEdge F j w

private theorem trialEdge_bandScale {j : ℕ} (hj : 3 ≤ j) : 1 < bandScale j := by
  unfold bandScale
  exact Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < j)) _)

private theorem trialUpperEdge_b_pos {j : ℕ} (hj : 3 ≤ j) :
    0 < 8 * Real.log (bandScale j) := mul_pos (by norm_num) (Real.log_pos (trialEdge_bandScale hj))

private theorem trialUpperEdge_one (F : Profiles) {j : ℕ} (hj : 3 ≤ j) {w : ℝ}
    (hw : w ≤ 1) : trialUpperEdge F j w = 1 := by
  unfold trialUpperEdge
  dsimp only
  rw [max_eq_left hw, Real.log_one, zero_sub, neg_div_self (trialUpperEdge_b_pos hj).ne',
    F.turnLower _ (by norm_num), Real.cos_zero]

theorem trialThetaAtLowerEdge_one (F : Profiles) {j : ℕ} (hj : 3 ≤ j) (w : ℝ) :
    trialThetaAtLowerEdge F j 1 w = theta F j w := by
  have hb := trialUpperEdge_b_pos hj
  unfold trialThetaAtLowerEdge theta
  rw [div_one]
  by_cases hw : w ≤ 0
  · rw [ite_eq_left hw, F.stepLower _ ((mul_nonpos_of_nonpos_of_nonneg hw (Real.exp_pos _).le).trans zero_le_one),
      zero_mul]
  rw [ite_eq_right hw]
  dsimp only
  by_cases h1 : w ≤ 1
  · have hl := Real.log_nonpos (lt_of_not_ge hw).le h1
    rw [trialUpperEdge_one F hj h1, F.turnLower _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le),
      Real.cos_zero]
  · rw [trialUpperEdge, max_eq_right (le_of_not_ge h1)]

theorem trialThetaAtLowerEdge_continuous (F : Profiles) (j : ℕ) (q : ℝ) :
    Continuous (trialThetaAtLowerEdge F j q) := by
  have hmax : Continuous (fun w : ℝ => max 1 w) := continuous_const.max continuous_id
  have hlog : Continuous (fun w : ℝ => Real.log (max 1 w)) :=
    continuous_iff_continuousAt.mpr fun w =>
      (Real.continuousAt_log ((zero_lt_one.trans_le (le_max_left 1 w)).ne')).comp hmax.continuousAt
  unfold trialThetaAtLowerEdge trialUpperEdge
  exact (((F.stepSmooth 0).continuous.comp ((continuous_id.mul continuous_const).div_const q))).mul
    (Real.continuous_cos.comp ((F.turnSmooth 0).continuous.comp
      ((hlog.sub continuous_const).div_const _)))

theorem trialThetaAtLowerEdge_range (F : Profiles) (j : ℕ) (q w : ℝ) :
    trialThetaAtLowerEdge F j q w ∈ Icc (0 : ℝ) 1 := by
  have h := F.turnRange ((Real.log (max 1 w) - 8 * Real.log (bandScale j)) /
    (8 * Real.log (bandScale j)))
  have hc : 0 ≤ trialUpperEdge F j w :=
    Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr (by positivity)).trans h.1, h.2⟩
  have hc' : trialUpperEdge F j w ≤ 1 := Real.cos_le_one _
  have hs := F.stepRange (w * Real.exp ((j : ℝ)^4) / q)
  exact ⟨mul_nonneg hs.1 hc, (mul_le_mul hs.2 hc' hc zero_le_one).trans_eq (one_mul 1)⟩

/-- Moving the lower edge inward to the second copy leaves the common
closed annulus valid for both sets of changed Wick legs. -/
theorem trialThetaAtLowerEdge_support (F : Profiles) {j : ℕ} (hj : 3 ≤ j) {q : ℝ}
    (hq : 1 ≤ q) :
    tsupport (trialThetaAtLowerEdge F j q) ⊆ Icc (Real.exp (-(j : ℝ)^4)) (bandScale j^16) := by
  have hP := trialEdge_bandScale hj
  have hb := trialUpperEdge_b_pos hj
  have hq₀ := zero_lt_one.trans_le hq
  apply closure_minimal _ isClosed_Icc
  intro w hw
  change trialThetaAtLowerEdge F j q w ≠ 0 at hw
  constructor
  · by_contra! h
    have h' : w * Real.exp ((j : ℝ)^4) ≤ 1 := by
      calc
        _ ≤ Real.exp (-(j : ℝ)^4) * Real.exp ((j : ℝ)^4) :=
          mul_le_mul_of_nonneg_right h.le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    exact hw (by rw [trialThetaAtLowerEdge, F.stepLower _ ((div_le_iff₀ hq₀).mpr
      (by simpa only [one_mul] using h'.trans hq)), zero_mul])
  · by_contra! h
    have hB : 1 ≤ bandScale j^16 := one_le_pow₀ hP.le
    have hlog := Real.log_le_log (zero_lt_one.trans_le hB) h.le
    rw [Real.log_pow] at hlog
    norm_num at hlog
    have ht : 1 ≤ (Real.log w - 8 * Real.log (bandScale j)) / (8 * Real.log (bandScale j)) :=
      (le_div_iff₀ hb).mpr (by linarith)
    exact hw (by rw [trialThetaAtLowerEdge, trialUpperEdge, max_eq_right (hB.trans h.le),
      F.turnUpper _ ht, Real.cos_pi_div_two, mul_zero])

/-- At either lower edge the entire deleted band is on the plateau of
the upper taper. Thus the actual taper and its square have exactly the
pure lower-edge loss used in the signed cancellation. -/
theorem trialThetaAtLowerEdge_loss (F : Profiles) {j : ℕ} (hj : 3 ≤ j) {q : ℝ}
    (hq : q ∈ Icc (1 : ℝ) 2) (m : ℕ) (w : ℝ) :
    trialUpperEdge F j w ^ m - trialThetaAtLowerEdge F j q w ^ m =
      1 - F.step (w * Real.exp ((j : ℝ)^4) / q) ^ m := by
  by_cases hw : w ≤ 1
  · rw [trialThetaAtLowerEdge, trialUpperEdge_one F hj hw, one_pow, mul_one]
  have hj' : 3 ≤ (j : ℝ) := by exact_mod_cast hj
  have he : 4 ≤ Real.exp ((j : ℝ)^4) := by
    have hs : (3 : ℝ)^4 ≤ (j : ℝ)^4 := pow_le_pow_left₀ (by norm_num) hj' _
    linarith [Real.add_one_le_exp ((j : ℝ)^4)]
  have hq₀ : 0 < q := zero_lt_one.trans_le hq.1
  have hm : 2*q ≤ w * Real.exp ((j : ℝ)^4) := by
    calc
      _ ≤ 4 := by linarith [hq.2]
      _ ≤ _ := he.trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_of_not_ge hw))
  have hs := F.stepUpper _ ((le_div_iff₀ hq₀).mpr hm)
  rw [trialThetaAtLowerEdge, hs, one_mul, one_pow, sub_self, sub_self]

/-- The larger localization profile moves its lower edge with the same
copy, while its upper ramp remains the original one. -/
def trialPrimeThetaAtLowerEdge (j : ℕ) (q w : ℝ) : ℝ :=
  Real.smoothTransition (4 * (w / (q * Real.exp (-(j : ℝ)^4))) - 3) *
    Real.smoothTransition (3 - 2 * (w / bandScale j ^ 16))

theorem trialPrimeThetaAtLowerEdge_one (j : ℕ) (w : ℝ) :
    trialPrimeThetaAtLowerEdge j 1 w = trialPrimeTheta j w := by
  simp only [trialPrimeThetaAtLowerEdge, trialPrimeTheta, one_mul]

theorem trialPrimeThetaAtLowerEdge_continuous (j : ℕ) (q : ℝ) :
    Continuous (trialPrimeThetaAtLowerEdge j q) := by
  unfold trialPrimeThetaAtLowerEdge
  exact (Real.smoothTransition.continuous.comp (by fun_prop)).mul
    (Real.smoothTransition.continuous.comp (by fun_prop))

theorem trialPrimeThetaAtLowerEdge_range (j : ℕ) (q w : ℝ) :
    trialPrimeThetaAtLowerEdge j q w ∈ Icc (0 : ℝ) 1 := by
  unfold trialPrimeThetaAtLowerEdge
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩

theorem trialPrimeThetaAtLowerEdge_core (j : ℕ) {q w : ℝ} (hq : 0 < q)
    (hw : w ∈ Icc (q * Real.exp (-(j : ℝ)^4)) (bandScale j ^ 16)) :
    trialPrimeThetaAtLowerEdge j q w = 1 := by
  have hl : 1 ≤ w / (q * Real.exp (-(j : ℝ)^4)) :=
    (le_div_iff₀ (mul_pos hq (Real.exp_pos _))).mpr (by simpa only [one_mul] using hw.1)
  have hu : w / bandScale j ^ 16 ≤ 1 :=
    (div_le_iff₀ (by unfold bandScale; positivity)).mpr (by simpa only [one_mul] using hw.2)
  rw [trialPrimeThetaAtLowerEdge, Real.smoothTransition.one_of_one_le (by linarith [hl]),
    Real.smoothTransition.one_of_one_le (by linarith [hu]), one_mul]

theorem trialPrimeThetaAtLowerEdge_support (j : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    tsupport (trialPrimeThetaAtLowerEdge j q) ⊆
      Ioo (Real.exp (-(j : ℝ)^4)/2) (2 * bandScale j ^ 16) := by
  let l := Real.exp (-(j : ℝ)^4)
  let u := bandScale j ^ 16
  have hl : 0 < l := Real.exp_pos _
  have hqL : l ≤ q*l := le_mul_of_one_le_left hl.le hq
  have hL : 0 < q*l := hl.trans_le hqL
  have hu : 0 < u := by unfold u bandScale; positivity
  have h : tsupport (trialPrimeThetaAtLowerEdge j q) ⊆ Icc ((3/4)*(q*l)) ((3/2)*u) := by
    apply closure_minimal _ isClosed_Icc
    intro w hw
    change trialPrimeThetaAtLowerEdge j q w ≠ 0 at hw
    constructor
    · by_contra! he
      have he' := (div_lt_iff₀ hL).mpr he
      exact hw (by rw [trialPrimeThetaAtLowerEdge, Real.smoothTransition.zero_of_nonpos
        (by change 4 * (w / (q*l)) - 3 ≤ 0; linarith), zero_mul])
    · by_contra! he
      have he' := (lt_div_iff₀ hu).mpr he
      have hz : 3 - 2 * (w / bandScale j^16) ≤ 0 := by
        change 3 - 2 * (w/u) ≤ 0
        linarith
      exact hw (by rw [trialPrimeThetaAtLowerEdge, Real.smoothTransition.zero_of_nonpos hz, mul_zero])
  intro w hw
  have hlow : l/2 < (3/4)*(q*l) := by linarith [mul_le_mul_of_nonneg_left hqL (by norm_num : 0 ≤ (3/4 : ℝ))]
  exact ⟨hlow.trans_le (h hw).1, (h hw).2.trans_lt (by change (3/2)*u < 2*u; linarith)⟩

end QG.Scalar.Scattering
