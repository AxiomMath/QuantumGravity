import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLowDebit
import QG.Scalar.BlackHoles.Records.Histories.Mesh

/-! Volume V, `sp:V:walk-drift`. The mass loss at each sparse visit has a fixed lower bound
in units of the contact length. Only its probability of failure needs the design-dependent
trace exponent. Apply the trace comparison after testing the Gaussian law to keep these
scales distinct. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal Topology

namespace QG.Scalar.Evaporation.TerminalSparseDebit

open QG.Scalar.Microscopic
open private debitRate_pos debitWeight conditionalDebitMoment_le gaussianDebitMoment_le
  sparseMonopole_subset transition_eq_zero_of_index_gt from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLowDebit

set_option autoImplicit false

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- The fixed transmitting monopole interval, independent of the
live key, stage, capacity price and upper optical frequency. -/
def sparseDebit (ρ : ℝ) : ℝ :=
  min (stationaryDebitRate (1 / 20) (1 / 4) / (40 * Real.pi)) (ρ / 4) / 2

theorem sparseDebit_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < sparseDebit ρ :=
  half_pos (lt_min (div_pos (debitRate_pos (by norm_num) (by norm_num)) (by positivity)) (by positivity))

theorem sparseDebit_mono : Monotone sparseDebit :=
  fun _ _ h => div_le_div_of_nonneg_right (min_le_min le_rfl
    (div_le_div_of_nonneg_right h (by norm_num))) (by norm_num)

private theorem weight_on_bad_word {m : ℕ} {α : IdleLaw.Word} {D : ℝ}
    (hs : 0 ≤ spacing s) (hα : index α ≤ m) (hbad : stationarySquaredDebit s m α < D) :
    1 ≤ ENNReal.ofReal (Real.exp D) * debitWeight (s := s) m α := by
  have hmass : mass s (m - index α) + mass s (index α) = mass s m := by
    simp only [IdleLaw.mass, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hα]
  have hn : 0 ≤ mass s (m - index α) := mul_nonneg (Nat.cast_nonneg _) hs
  have hi : 0 ≤ mass s (index α) := mul_nonneg (Nat.cast_nonneg _) hs
  have hdebit : mass s m * mass s (index α) ≤ stationarySquaredDebit s m α := by
    rw [stationarySquaredDebit, ← hmass]
    nlinarith only [mul_nonneg hn hi]
  rw [debitWeight, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by linarith only [hdebit.trans hbad.le]))

/-- Only the Gaussian moment is multiplied by the exponential Markov
weight. The full trace error is additive on the original word event. -/
private theorem trace_after_markov (g : Gates F d) (hs : 0 < spacing s)
    {m : ℕ} (hm : 0 < m) {ε : ℝ} (htrace : traceLaw g m ε) (D : ℝ) :
    (∑' α : IdleLaw.Word, if stationarySquaredDebit s m α < D
      then ENNReal.ofReal (transition g m α) else 0) ≤
      ENNReal.ofReal (Real.exp D) *
        (∑' α, debitWeight (s := s) m α * ENNReal.ofReal (gaussianWordMass g m α)) +
        ENNReal.ofReal (2 * ε) := by
  unfold traceLaw at htrace
  simp_rw [← gaussianWordMass_eq_canonical] at htrace
  refine le_trans ?_ (add_le_add le_rfl htrace)
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro α
  split
  next hbad =>
    by_cases hα : index α ≤ m
    · have hq : 0 ≤ gaussianWordMass g m α :=
        integral_nonneg (fun u => conditional_nonneg g hs hm u α)
      refine le_trans (b := ENNReal.ofReal (gaussianWordMass g m α) +
        ENNReal.ofReal |transition g m α - gaussianWordMass g m α|) ?_ (add_le_add ?_ le_rfl)
      · rw [← ENNReal.ofReal_add hq (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by linarith only [le_abs_self (transition g m α - gaussianWordMass g m α)])
      · rw [← mul_assoc]
        exact le_mul_of_one_le_left' (weight_on_bad_word hs.le hα hbad)
    · rw [transition_eq_zero_of_index_gt g (lt_of_not_ge hα), ENNReal.ofReal_zero]
      exact zero_le
  next => exact zero_le

/-- Fixed squared-debit allowance on the original thinned transition,
even when the design constant in the trace loss is very large. -/
theorem sparseDebit_of_trace (g : Gates F d) {ρ : ℝ} (hρ : 0 < ρ) (hrate : ρ ≤ d.rate)
    (hM : 0 < s.2.1) (hL : 40 * Real.pi ≤ length₂ s) {m : ℕ} (hr : lowRange d m)
    {ε : ℝ} (htrace : traceLaw g m ε) :
    (∑' α : IdleLaw.Word, if stationarySquaredDebit s m α < sparseDebit ρ * length₂ s
      then ENNReal.ofReal (transition g m α) else 0) ≤
        ENNReal.ofReal (3 * Real.exp (-sparseDebit ρ * length₂ s)) + ENNReal.ofReal (2 * ε) := by
  let L := length₂ s
  let b := stationaryDebitRate (1 / 20) (1 / 4)
  have hb : 0 < b := debitRate_pos (by norm_num) (by norm_num)
  have hLp : 0 < L := (by positivity : 0 < 40 * Real.pi).trans_le hL
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hM hLp)
  have hroot : Real.sqrt L ≤ mass s m :=
    (le_mul_of_one_le_left (Real.sqrt_nonneg _) d.allowed.2.2.2.2.2.2.1.le).trans hr.1.le
  have hm : 0 < m := by
    have hpos := (Real.sqrt_pos.mpr hLp).trans_le hroot
    by_contra! hn
    simp [IdleLaw.mass, Nat.eq_zero_of_le_zero hn] at hpos
  obtain ⟨J, hJ, hcount, hdata⟩ := sparseMonopole_subset g hM hL hr
  have hg := gaussianDebitMoment_le g hs hm (Real.exp_nonneg _)
    (fun _ hu => conditionalDebitMoment_le g hs hm (by norm_num : (0 : ℝ) < 1 / 20)
      (by norm_num : (0 : ℝ) < 1 / 4) hu J hJ hdata)
  have hmain : 2 * sparseDebit ρ * L ≤ (J.card : ℝ) * b := by
    have h : 2 * sparseDebit ρ ≤ b / (40 * Real.pi) := by
      change 2 * (min (b / (40 * Real.pi)) (ρ / 4) / 2) ≤ _
      linarith only [min_le_left (b / (40 * Real.pi)) (ρ / 4)]
    calc
      _ ≤ b / (40 * Real.pi) * L := mul_le_mul_of_nonneg_right h hLp.le
      _ = L / (40 * Real.pi) * b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount hb.le
  have hgauss : 2 * sparseDebit ρ * L ≤ d.rate * mass s m ^ 2 / 4 := by
    have h : 2 * sparseDebit ρ ≤ ρ / 4 := by
      unfold sparseDebit
      linarith only [min_le_right (stationaryDebitRate (1 / 20) (1 / 4) / (40 * Real.pi)) (ρ / 4)]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
    rw [Real.sq_sqrt hLp.le] at hsq
    linarith only [mul_le_mul_of_nonneg_right h hLp.le,
      mul_le_mul hrate hsq hLp.le (hρ.le.trans hrate)]
  refine (trace_after_markov g hs hm htrace _).trans
    (add_le_add ((mul_le_mul_right hg _).trans ?_) le_rfl)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_add, ← Real.exp_add, mul_left_comm _ (2 : ℝ), ← Real.exp_add]
  have h₁ : Real.exp (sparseDebit ρ * L + -(J.card : ℝ) * b) ≤ Real.exp (-sparseDebit ρ * L) :=
    Real.exp_le_exp.mpr (by linarith only [hmain])
  have h₂ : Real.exp (sparseDebit ρ * L + -(d.rate * mass s m ^ 2 / 4)) ≤ Real.exp (-sparseDebit ρ * L) :=
    Real.exp_le_exp.mpr (by linarith only [hgauss])
  linarith only [h₁, h₂]

/-- The only design dependence is in the failure exponent.
The resulting threshold can be used in `sparseVisitAfterMain`
at every stage, including as x₀ decreases to zero. -/
theorem sparseDebit_uniform (ρ a x₀ H K : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hx : 0 < x₀)
    (hH : 0 ≤ H) (hK : 0 ≤ K) :
    ∃ C₀ : ℝ, ∀ Cmax : ℝ, 0 < Cmax → ∃ M₀ decay : ℝ, 0 < decay ∧
      ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
        ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ H → (d.list.card : ℝ) ≤ K →
        C₀ ≤ d.C → d.C ≤ Cmax → ∀ {F : Barrier} (g : Gates F d) (m : ℕ), lowRange d m →
        (∑' α : IdleLaw.Word, if stationarySquaredDebit s m α < sparseDebit ρ * length₂ s
          then ENNReal.ofReal (transition g m α) else 0) ≤ ENNReal.ofReal (Real.exp (-decay * length₂ s)) := by
  obtain ⟨C₀, htrace⟩ := stationaryTrace_uniform_largeMass ρ a x₀ H K hρ ha hx hH hK
  refine ⟨C₀, fun Cmax hCmax => ?_⟩
  obtain ⟨Mtrace, ht⟩ := htrace Cmax
  let decay := min (sparseDebit ρ) Cmax⁻¹ / 2
  have hd : 0 < decay := half_pos (lt_min (sparseDebit_pos hρ) (by positivity))
  have h₁ : 2 * decay ≤ sparseDebit ρ := by
    dsimp only [decay]
    linarith only [min_le_left (sparseDebit ρ) Cmax⁻¹]
  have h₂ : 2 * decay ≤ Cmax⁻¹ := by
    dsimp only [decay]
    linarith only [min_le_right (sparseDebit ρ) Cmax⁻¹]
  have hlim : Tendsto (fun M : ℝ => Real.log M ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Real.tendsto_log_atTop
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℝ)).and (hlim.eventually_ge_atTop (max (40 * Real.pi) (Real.log 5 / decay))))
  refine ⟨max Mtrace M₀, decay, hd, ?_⟩
  intro s hs d hr hlo hx₀ hhi hcard hC₀ hC F g m hlow
  obtain ⟨hM, hscale⟩ := hM₀ s.2.1 ((le_max_right _ _).trans hs)
  have hL : 40 * Real.pi ≤ length₂ s := (le_max_left _ _).trans hscale
  have hlog : Real.log 5 ≤ decay * length₂ s :=
    (div_le_iff₀ hd).mp ((le_max_right _ _).trans hscale) |>.trans_eq (mul_comm _ _)
  have htrace := ht ((le_max_left _ _).trans hs) d hr hlo hx₀ hhi hcard hC₀ hC g m (Or.inr hlow)
  have hCpos := zero_lt_one.trans d.allowed.2.2.2.2.2.2.1
  have hL₀ : 0 ≤ length₂ s := sq_nonneg _
  have hgauss : Real.exp (-sparseDebit ρ * length₂ s) ≤ Real.exp (-(2 * decay) * length₂ s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h₁) hL₀)
  have herr : Real.exp (-length₂ s / d.C) ≤ Real.exp (-(2 * decay) * length₂ s) := by
    have ht' := mul_le_mul_of_nonneg_right (h₂.trans (inv_anti₀ hCpos hC)) hL₀
    rw [div_eq_mul_inv, mul_comm _ d.C⁻¹, mul_neg, neg_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg ht')
  refine (sparseDebit_of_trace g hρ hr (zero_lt_one.trans_le hM) hL hlow htrace).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 5 * Real.exp (-(2 * decay) * length₂ s) := by linarith only [hgauss, herr]
    _ = Real.exp (Real.log 5 + -(2 * decay) * length₂ s) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 5)]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hlog])

open QG.Scalar.Records (refiningMesh)
open private meshReciprocal meshReciprocal_tendsto from QG.Scalar.BlackHoles.Records.Histories.Mesh

/-- The sparse part of the normalized terminal date on the literal
stationary design tends to zero before taking the dyad diagonal. -/
theorem sparseDuration_tendsto :
    Tendsto (fun k => (meshReciprocal k / 2) ^ 2 / sparseDebit (refiningMesh k).rate)
      atTop (𝓝 0) := by
  have hρ : Tendsto (fun k => (refiningMesh k).rate) atTop (𝓝 (4 * Real.pi)) :=
    QG.Scalar.Records.refiningMesh_refines.2.2.2.2.2.2
  have hd : Tendsto (fun k => sparseDebit (refiningMesh k).rate)
      atTop (𝓝 (sparseDebit (4 * Real.pi))) :=
    (tendsto_const_nhds.min (hρ.div_const 4)).div_const 2
  have ht := ((meshReciprocal_tendsto.div_const 2).pow 2).div hd (sparseDebit_pos (by positivity)).ne'
  rw [zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] at ht
  exact ht

end QG.Scalar.Evaporation.TerminalSparseDebit
