import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickShell
import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices

/-! At any fixed Taylor depth all active shells lie in a common
laboratory annulus. Its enlargement and the number of indices grow
more slowly than every positive power of the dilation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private affineLog_subpower from QG.Scalar.Fields.Returns.Gap.RareReturnGapSchedule
open private radialSubpower_const radialSubpower_mul radialSubpower_rpow
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

variable {c : Constants} {N : ℕ} {L : ℝ}

def pulseWidth (L : ℝ) : ℝ := 1000 + 1000 * Real.log L

theorem pulseWidth_subpower : subpower atTop id pulseWidth 0 :=
  affineLog_subpower (by norm_num) (by norm_num)

theorem pulseWidth_one (hL : 1 ≤ L) : 1 ≤ pulseWidth L := by
  unfold pulseWidth
  linarith [Real.log_nonneg hL]

theorem pulseWidth_pow (q : ℕ) : subpower atTop id (fun L => pulseWidth L ^ q) 0 := by
  simp only [← Real.rpow_natCast]
  exact radialSubpower_rpow (Nat.cast_nonneg q) pulseWidth_subpower
    ((eventually_ge_atTop (1:ℝ)).mono fun _ h => zero_le_one.trans (pulseWidth_one h))

theorem pulseWidth_eventually (q : ℕ) :
    ∀ᶠ L in atTop, 6 * pulseWidth L ^ q ≤ L := by
  have h := radialSubpower_mul (radialSubpower_const 6) (pulseWidth_pow q)
  filter_upwards [h 1 zero_lt_one] with L hL
  simpa only [id_eq,zero_add,Real.rpow_one] using (le_abs_self _).trans hL

def pulseRegion (L : ℝ) (q : ℕ) : Set Space3 :=
  {k | ‖k‖ ∈ Icc (1/(L * pulseWidth L^q)) (pulseWidth L^q / L)}

theorem pulseRegion_measurable (L : ℝ) (q : ℕ) : MeasurableSet (pulseRegion L q) :=
  measurableSet_Icc.preimage measurable_norm

theorem pulseRegion_mono (hL : 1 ≤ L) : Monotone (pulseRegion L) := by
  intro i j hij k hk
  have hl := zero_lt_one.trans_le hL
  have hw := pulseWidth_one hL
  have h := pow_le_pow_right₀ hw hij
  exact ⟨(one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h hl.le)).trans hk.1,
    hk.2.trans (div_le_div_of_nonneg_right h hl.le)⟩

private theorem pulseWidth_stage (w : SplittingWindows N c) (hL : 1 ≤ L)
    (n : ℕ) (h : idealColourCutRadius w n ≤ L^2) :
    (n:ℝ) + 1 ≤ pulseWidth L ∧
      144 * wickVertexDyadicStageLength (w.J n) ≤ pulseWidth L := by
  have hl := Real.log_nonneg hL
  have hr := idealColourCut_radius_one w n
  have hlog := Real.log_le_log (zero_lt_one.trans_le hr) h
  rw [idealColourCutRadius, Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at hlog
  have h₂ : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  constructor
  · unfold pulseWidth
    linarith [mul_le_mul_of_nonneg_left h₂ (add_nonneg (Nat.cast_nonneg w.d) (Nat.cast_nonneg n)),
      (Nat.cast_nonneg w.d : (0:ℝ) ≤ w.d)]
  have hlog' := Real.log_le_log (show 0 < 1 + idealColourCutRadius w n by linarith)
    (show 1 + idealColourCutRadius w n ≤ 2 * L^2 by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat] at hlog'
  have hj := (w.stage n).1
  have hj' : w.J n ≤ 1 + Real.log (1 + idealColourCutRadius w n) := (w.stage n).2
  have hlogJ := Real.log_nonneg (show 1 ≤ w.J n by linarith)
  unfold pulseWidth wickVertexDyadicStageLength
  linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (show 0 < w.J n by linarith),
    Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log (w.J n) by linarith)]

/-- All slots of one projected contact lie in the enlarged annulus
as soon as any one of them meets the initial annulus. -/
theorem pulseRegion_shell (w : SplittingWindows N c) {q : ℕ}
    (hL : 1 ≤ L) (hSize : 6 * pulseWidth L^q ≤ L) {n : ℕ}
    (h : (idealColourLocalRegion w n ∩ pulseRegion L q).Nonempty) :
    (n:ℝ)+1 ≤ pulseWidth L ∧
    wickVertexDyadicStageLength (w.J n) ≤ pulseWidth L ∧
    idealColourCutRadius w n / L ≤ pulseWidth L^(q+1) ∧
    L / idealColourCutRadius w n ≤ pulseWidth L^(q+1) ∧
    idealColourLocalRegion w n ⊆ pulseRegion L (q+1) := by
  let r := idealColourCutRadius w n
  let a := wickVertexDyadicStageLength (w.J n)
  let B := pulseWidth L
  let D := B^q
  have hl := zero_lt_one.trans_le hL
  have hb : 1 ≤ B := pulseWidth_one hL
  have hd : 1 ≤ D := one_le_pow₀ hb
  have hr : 1 ≤ r := idealColourCut_radius_one w n
  have ha : 1 ≤ a := (idealColourCut_stage w n).1
  obtain ⟨k,hk,hk'⟩ := h
  have h₁ : 1/(L*D) ≤ 6/r := hk'.1.trans hk.2
  have h₂ : 1/(24*r*a) ≤ D/L := hk.1.trans hk'.2
  have hrD : r ≤ 6*D*L := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h₁
    linarith
  have hrL : r ≤ L^2 :=
    hrD.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hSize hl.le)
  obtain ⟨hn,hℓ⟩ := pulseWidth_stage w hL n hrL
  change 144*a ≤ B at hℓ
  have hLr : L ≤ 24*a*D*r := by
    rw [div_le_div_iff₀ (by positivity) hl] at h₂
    linarith
  have hup : 6*L ≤ D*B*r := calc
    _ ≤ 6*(24*a*D*r) := by gcongr
    _ = D*(144*a)*r := by ring
    _ ≤ _ := by gcongr
  have hlo : 24*r*a ≤ L*(D*B) := calc
    _ ≤ 24*(6*D*L)*a := by gcongr
    _ = L*(D*(144*a)) := by ring
    _ ≤ _ := by gcongr
  rw [pow_succ]
  refine ⟨hn,by change a ≤ B; linarith, (div_le_iff₀ hl).mpr ?_,
    (div_le_iff₀ (by positivity)).mpr ?_,?_⟩
  · change r ≤ D*B*L
    refine hrD.trans ?_
    rw [mul_comm 6]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hl.le
  · change L ≤ D*B*r
    linarith
  · intro z hz
    change ‖z‖ ∈ Icc (1/(L*pulseWidth L^(q+1))) (pulseWidth L^(q+1)/L)
    rw [pow_succ]
    exact ⟨(one_div_le_one_div_of_le (by positivity) hlo).trans hz.1,
      hz.2.trans ((div_le_div_iff₀ (by positivity) hl).mpr hup)⟩

end QG.Scalar.Dynamics.Radiation
