import QG.Scalar.Laboratory.Communication.Controllers.OutputPrice
import QG.Canonical.Timing
import QG.Scalar.Laboratory.Controls.LabReachedComparison

/-! One fixed-order price for the actual bare and opened states of the
main delivery and all supplementary shots. -/

noncomputable section

open Filter
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab QG.Canonical
open private QG.Scalar.Laboratory.lab_terminal_second_le from QG.Scalar.Laboratory.Controls.LabReachedComparison
open private QG.Scalar.Laboratory.link_bounds from QG.Scalar.Laboratory.Controls.Calendar
open private QG.Scalar.Fields.tubeRatio_subpower_const QG.Scalar.Fields.tubeRatio_subpower_mul
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]

/-- One norm cap for the main letter register and every supplementary
register, including the option type used by the record offer. -/
def deliveryPrice (m j : ℕ) : ℝ := 36 * costPricePolynomial m j

theorem deliveryPrice_nonneg (m j : ℕ) : 0 ≤ deliveryPrice m j :=
  mul_nonneg (by norm_num) (costPricePolynomial_nonneg m j)

theorem deliveryPrice_subpower (m : ℕ) : subpower atTop physicalS (deliveryPrice m) 0 :=
  QG.Scalar.Fields.tubeRatio_subpower_mul (QG.Scalar.Fields.tubeRatio_subpower_const 36)
    (costPricePolynomial_subpower m)

private theorem cap_le_delivery {m j : ℕ} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 36) :
    ENNReal.ofReal ((r * costPricePolynomial m j)^2) ≤ ENNReal.ofReal ((deliveryPrice m j)^2) :=
  ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hr (costPricePolynomial_nonneg m j))
    (mul_le_mul_of_nonneg_right hr' (costPricePolynomial_nonneg m j)) _)

private theorem bare_cap_le_delivery (m j : ℕ) :
    ENNReal.ofReal ((costPricePolynomial m j)^2) ≤ ENNReal.ofReal ((deliveryPrice m j)^2) := by
  simpa only [one_mul] using cap_le_delivery (m := m) (j := j) (r := 1) zero_le_one (by norm_num)

private theorem register_cap_le_delivery {β : Type} [Fintype β] {m j : ℕ}
    (hβ : Fintype.card β ≤ 17) :
    ENNReal.ofReal ((2 * ((Fintype.card β : ℝ) + 1) * costPricePolynomial m j)^2) ≤
      ENNReal.ofReal ((deliveryPrice m j)^2) := by
  have h : (Fintype.card β : ℝ) ≤ 17 := by exact_mod_cast hβ
  exact cap_le_delivery (by positivity) (by linarith)

private theorem letter_card : Fintype.card ScalarModel.Lab.Letter ≤ 17 := by
  norm_num [ScalarModel.Lab.Letter, Fintype.card_prod, Fintype.card_fin]

private theorem flag_card : Fintype.card ScalarModel.Lab.Flag ≤ 17 := by
  norm_num [ScalarModel.Lab.Flag, ScalarModel.Lab.Letter, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]

variable {patterns : CellPatterns.Library} {T : Installation w ι} {j n q m : ℕ} {C δ : ℝ}
  {shots : Timing.Check → Bool → ℝ → Timing.TrialShot x}

/-- On the original main preparation and each admitted input, use the
reduced states of the checked history for the whole first and second
resolution windows. -/
theorem main_prices (h : Timing.Delivery patterns T j n q C δ shots)
    (hj : 2 ≤ j) (hn : 4 ≤ n) (hm : m ≤ q) (s : Program) (t : ℝ)
    (ht : |t - offer s (physicalS j) n| ≤ 0.01 * cell (physicalS j) n) :
    terminal s (physicalS j) n .second + window (physicalS j) n ≤ 4 * physicalS j ∧
    (∀ a ∈ Set.Icc (-physicalS j) t, ∃ σ,
      Reduced (waitMap x ((a+physicalS j)*c.length)) (T.install s) σ ∧
        (∑' i, priceSq x m (x.J.symm (σ.vec i))) ≤ ENNReal.ofReal ((deliveryPrice m j)^2)) ∧
    ∀ input ∈ allowed, ∀ a ∈ Set.Icc t (terminal s (physicalS j) n .second + window (physicalS j) n),
      ∃ σ, Reduced ((T.openAt s t).localOutput (a-t)) input σ ∧
        (∑' i, priceSq x m (x.J.symm (σ.vec i))) ≤ ENNReal.ofReal ((deliveryPrice m j)^2) := by
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  obtain ⟨U, _, _, _, _, _, _, _, _, _, _, _, _, valid⟩ := h.2.2.1.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, acts⟩ := valid s
  obtain ⟨_, _, _, hChecked, hBefore, _, E, hOperated, _⟩ := acts t ht
  have hDebit := (h.2.2.2 s t ht).1
  refine ⟨QG.Scalar.Laboratory.lab_terminal_second_le s hS hn, ?_, ?_⟩
  · intro a ha
    obtain ⟨σ, hReduced, _⟩ := hChecked.1 a ha
    exact ⟨σ, hReduced, (before_priceSq_le U hj hm hBefore ha hReduced).trans
      (bare_cap_le_delivery m j)⟩
  · intro input hInput a ha
    obtain ⟨σ, hReduced, _⟩ := hChecked.2 input hInput a ha
    exact ⟨σ, hReduced, (programDebit_output_priceSq_le U hj hm hOperated ha hDebit hReduced).trans
      (register_cap_le_delivery letter_card)⟩

private theorem trial_stop_le (z : Timing.Check) (hn : 4 ≤ n) :
    z.whenRead (physicalS j) n .second + window (physicalS j) n ≤ 4 * physicalS j := by
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  by_cases hz : z.port = .standby
  · simp only [Timing.Check.whenRead, hz, ite_true, window, cell]
    linarith [(QG.Scalar.Laboratory.link_bounds hS hn).2]
  · simpa only [Timing.Check.whenRead, hz, ite_false] using
      QG.Scalar.Laboratory.lab_terminal_second_le z.site hS hn

private theorem portTest_prices {β : Type} [Fintype β] {d steps : ℕ}
    {U : Timing.StockBand T.modes j δ} {Z : Aperture w j d}
    {z : Timing.Check} {grid : Timing.TrialGrid T.modes} {direct : Bool}
    {ρ τ σ : State x.H} {axes : Set ι} {zero : β} {inputs : Set (State (Register β))}
    {press : β → (ι → ℕ) → ι → ℕ} {shot : ℝ → Timing.TrialShot x}
    {y : Means ι} {g : List (Step ι)} {l : List (ℝ × ℝ)}
    {H : Timing.Circle U.D (physicalS j) δ y g l} {P : Timing.Trajectory H}
    {want : Use → Pull (Register β) (Register ScalarModel.Lab.Report)}
    {read : Use → Channel x.H (Register ScalarModel.Lab.Report) → Prop} {test : Use → Prop}
    (hj : 2 ≤ j) (hn : 4 ≤ n) (hm : m ≤ q) (hβ : Fintype.card β ≤ 17)
    (h : Timing.portTest T z direct ρ j n δ grid axes press zero inputs shot
      (fun t o => Timing.trialHistory U Z steps n q P z grid direct ρ τ σ t o inputs) want read test)
    (t : ℝ) (ht : |t-z.whenOffered (physicalS j) n direct| ≤ 0.01 * cell (physicalS j) n) :
    (shot t).stop ≤ 4 * physicalS j ∧
    (∀ a ∈ Set.Icc (-physicalS j) t, ∃ σ',
      Reduced (waitMap x ((a+physicalS j)*c.length)) (shot t).start σ' ∧
        (∑' i, priceSq x m (x.J.symm (σ'.vec i))) ≤ ENNReal.ofReal ((deliveryPrice m j)^2)) ∧
    ∀ input ∈ (shot t).admitted, ∀ a ∈ Set.Icc t (shot t).stop,
      ∃ σ', Reduced ((shot t).field (a-t)) input σ' ∧
        (∑' i, priceSq x m (x.J.symm (σ'.vec i))) ≤ ENNReal.ofReal ((deliveryPrice m j)^2) := by
  obtain ⟨o, hShot, hOffer, hHistory, _⟩ := h t ht
  obtain ⟨hBefore, hEnclosed, _, E, hOperated, _⟩ := hHistory
  rw [hShot]
  refine ⟨trial_stop_le z hn, ?_, ?_⟩
  · intro a ha
    obtain ⟨σ', hReduced, _⟩ := hEnclosed.1 a ha
    exact ⟨σ', hReduced, (before_priceSq_le U hj hm hBefore ha hReduced).trans
      (bare_cap_le_delivery m j)⟩
  · intro input hInput a ha
    obtain ⟨σ', hReduced, _⟩ := hEnclosed.2 input hInput a ha
    exact ⟨σ', hReduced, (offerAt_output_priceSq_le U hj hm hOperated ha hOffer hReduced).trans
      (register_cap_le_delivery hβ)⟩

/-- Every admissible alternative uses the actual shot of the delivery
calibration, including its own preparation, input promise and stop. -/
theorem trial_prices (h : Timing.Delivery patterns T j n q C δ shots)
    (hj : 2 ≤ j) (hn : 4 ≤ n) (hm : m ≤ q) (z : Timing.Check) (hz : z.local)
    (direct : Bool) (hDirect : z.alternative direct) (t : ℝ)
    (ht : |t-z.whenOffered (physicalS j) n direct| ≤ 0.01 * cell (physicalS j) n) :
    let shot := shots z direct t
    shot.stop ≤ 4 * physicalS j ∧
    (∀ a ∈ Set.Icc (-physicalS j) t, ∃ σ,
      Reduced (waitMap x ((a+physicalS j)*c.length)) shot.start σ ∧
        (∑' i, priceSq x m (x.J.symm (σ.vec i))) ≤ ENNReal.ofReal ((deliveryPrice m j)^2)) ∧
    ∀ input ∈ shot.admitted, ∀ a ∈ Set.Icc t shot.stop,
      ∃ σ, Reduced (shot.field (a-t)) input σ ∧
        (∑' i, priceSq x m (x.J.symm (σ.vec i))) ≤ ENNReal.ofReal ((deliveryPrice m j)^2) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, calibrated, _⟩ := h.2.2.1.2
  obtain ⟨_, all⟩ := calibrated
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, tested⟩ := all z hz
  unfold Timing.extraTests at tested
  cases hp : z.port with
  | standby =>
    simp only [hp] at tested
    exact portTest_prices hj hn hm letter_card (tested direct) t ht
  | paired =>
    simp only [hp] at tested
    exact portTest_prices hj hn hm letter_card (tested direct) t ht
  | memory last =>
    have he : direct = true := by simpa only [Timing.Check.alternative, hp] using hDirect
    subst direct
    simp only [hp] at tested
    exact portTest_prices hj hn hm letter_card tested t ht
  | record last =>
    have he : direct = true := by simpa only [Timing.Check.alternative, hp] using hDirect
    subst direct
    simp only [hp] at tested
    exact portTest_prices hj hn hm flag_card tested t ht

end QG.Scalar.Measurements.Laboratory
