import QG.Scalar.BlackHoles.Microscopic.Emission.MainWordBlockInterval

/-! Compact fixed-design constants for the original last-block window. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Evaporation.TerminalWalkScore
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.MainWordBlock

open MainMassReference MainWordAffineWindow MainGeometricSmallWindow

/-- An original terminal-score window on a block started in the main
range. The lower margin covers all retained debits of that block. The
same cutoff supplies the likelihood replacement and actual lost mass. -/
theorem eventually_mainScoreWindow (F : Barrier) (modes : Finset ModeIndex)
    (xlo xhi a H ρ rateMax K : ℝ) (hxlo : 0 < xlo) (hxhi : xlo ≤ xhi)
    (ha : 0 < a) (hH : a ≤ H) (hρ : 0 < ρ) (hrate : ρ ≤ rateMax) (hK : 0 ≤ K) :
    ∃ M₀ C A B μlo μhi slopeMin : ℝ, 0 < C ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 < μlo ∧ 0 < slopeMin ∧
      ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
        a ≤ d.low → d.high ≤ H → xlo ≤ d.x₀ → ρ ≤ d.rate → d.rate ≤ rateMax →
        d.list ⊆ modes → (d.list.card : ℝ) ≤ K → 2 * (2 * Real.pi / length₂ s) ≤ d.high - d.low →
        ∀ (g : Gates F d) (n m : ℕ), 0 < n → IdleLaw.mass s m ≤ 2 * s.2.1 →
          IdleLaw.mass s m / s.2.1 ≤ xhi →
          d.x₀ * s.2.1 + (n : ℝ) * (H * C * length₂ s / s.2.1) ≤ IdleLaw.mass s m →
          ∀ (width shift : ℝ), 0 ≤ width →
          let δ := (n : ℝ) * (2 * A + B * n) * (length₂ s ^ 2 / s.2.1 ^ 2)
          let W := width + δ + d.rate * ((n : ℝ) * (H * C * length₂ s / s.2.1)) ^ 2 + Real.log 2
          (∑' w, if |shift + pathSurprisal g n m w - Real.log (dimension d (terminalLevel n m w))| ≤ width
              then ENNReal.ofReal (pathWeight g n m w) else 0) ≤
            ENNReal.ofReal ((2 * W / slopeMin + 1) * (atomConstant μlo μhi / Real.sqrt (n : ℝ))) +
              ENNReal.ofReal (Real.exp δ - 1) + (n : ℝ≥0∞) * ENNReal.ofReal (11 * Real.exp (-4 * length₂ s)) := by
  obtain ⟨C, hC, M₁, hO⟩ := eventually_clippedPath_omitted ρ a xlo H K hρ ha hxlo (ha.le.trans hH) hK
  obtain ⟨M₂, A, B, hA, hB, hR⟩ := eventually_clippedMainBlock F modes xlo xhi a H ρ rateMax K C
    hxlo hxhi ha hH hρ hrate hK hC.le
  let p := xlo * a
  let q := xhi * H
  let μlo := (16 * p ^ 2 / (1 + 16 * q ^ 2)) / (Real.exp (2 * rateMax * q) - 1)
  let μhi := 1 / (Real.exp (2 * ρ * p) - 1)
  let slopeMin := 2 * ρ * p
  have hp : 0 < p := mul_pos hxlo ha
  have hq : 0 < q := mul_pos (hxlo.trans_le hxhi) (ha.trans_le hH)
  have hrateMax : 0 < rateMax := hρ.trans_le hrate
  have hμlo : 0 < μlo := by
    unfold μlo
    exact div_pos (by positivity) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  have hslopeMin : 0 < slopeMin := by unfold slopeMin; positivity
  refine ⟨max (max M₁ M₂) (Real.exp 1), C, A, B, μlo, μhi, slopeMin,
    hC, hA, hB, hμlo, hslopeMin, ?_⟩
  intro s hM₀ d hlo hhi hdx hrateLo hrateHi hmodes hcard hwidth g n m hn hmu hmx hmargin width shift hwidth₀
  have hM₁ : Real.exp 1 ≤ s.2.1 := (le_max_right _ _).trans hM₀
  have hM : 0 < s.2.1 := (Real.exp_pos 1).trans_le hM₁
  have hlog : 1 ≤ Real.log s.2.1 := (Real.le_log_iff_exp_le hM).mpr hM₁
  have hL : 0 < length₂ s := sq_pos_of_pos (zero_lt_one.trans_le hlog)
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hM hL)
  let cap := H * C * length₂ s / s.2.1
  have hcap : 0 ≤ cap := div_nonneg (mul_nonneg (mul_nonneg (ha.le.trans hH) hC.le) hL.le) hM.le
  have hm : main d m := ⟨(le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hcap)).trans hmargin, hmu⟩
  have hx : IdleLaw.mass s m / s.2.1 ∈ Icc xlo xhi :=
    ⟨(le_div_iff₀ hM).mpr ((mul_le_mul_of_nonneg_right hdx hM.le).trans hm.1), hmx⟩
  have hm₀ : 0 < m := by
    have he := (mul_pos hxlo hM).trans_le ((le_div_iff₀ hM).mp hx.1)
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz, IdleLaw.mass] at he
  obtain ⟨k, hk⟩ := exists_mainMonopoleBin d hM hL hwidth
  let j : g.slots.I m := ⟨(monopole, k), by rw [← mainBins_eq_allocated g.slots hM hL hm]; exact hk⟩
  obtain ⟨_, _, hmean, hslope⟩ := frozenMainMonopole_floors ha hxlo hρ hM hL hlo hhi hrateLo hrateHi g hm hx j rfl
  obtain ⟨hsurprise, hvar⟩ := hR ((le_max_right M₁ M₂).trans ((le_max_left _ _).trans hM₀))
    d hlo hhi hdx hrateLo hrateHi hmodes hcard g n m hm hx
  let δ := (n : ℝ) * (2 * A + B * n) * (length₂ s ^ 2 / s.2.1 ^ 2)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hv := actualScoreWindow_le g hs hm₀ hn j hμlo hmean hslopeMin hslope
    (Clipped d xlo xhi C) (cap := cap) (δ := δ) hδ hwidth₀
    (fun _ _ h => ⟨h.2.2.2.2, mainDebit_le hM hL (ha.le.trans hH) hhi h.2.2.1 h.2.2.2.1⟩)
    (fun w hw => (hsurprise w hw).2.2)
    (fun event => by simpa only [frozenPathWeight_total g hs hm₀, mul_one] using hvar event) shift
  have ho := hO ((le_max_left M₁ M₂).trans ((le_max_left _ _).trans hM₀))
    d hrateLo hlo hdx hhi hcard g n m xhi hmu hmx hmargin
  exact hv.trans (add_le_add le_rfl ho)

end QG.Scalar.Microscopic.MainWordBlock
