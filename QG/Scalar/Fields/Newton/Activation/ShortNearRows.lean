import QG.Scalar.Fields.Newton.Activation.ShortSignedRate
import QG.Scalar.Fields.Newton.Activation.ShortInactiveExpansion

/-! Uniform joint prices on the five possible signed rows of one
positive-energy launch, with its moving label on the same clock. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (amplitude_norm_of_X x_sub)
open QG.Scalar.Geometry (xNorm_add_le)
open QG.Scalar.Laboratory (newtonSignedValue newtonWindowCost)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests ChosenTrial)
open private near_dyad_tail from QG.Scalar.Fields.Transfers.NewtonNearOrdinary
open private validStage from QG.Scalar.Fields.Newton.Spin.NewtonWickCost

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

variable {c : Constants} {p : Amp} {f : ℝ → Amp}

/-- The moving label has fixed smooth bounds at each fixed order.
The starting and final labels for a colour may differ at every scale. -/
structure ShortLabels (c : Constants) (p : Amp) (f : ℝ → Amp) : Prop where
  regular : ∀ᶠ L in atTop, Amplitude (f L) ∧
    (∀ k, Amplitude (weightAmp (labelWeight k) (f L))) ∧ X 2 (toEnergy c (f L))
  bounded : ∀ k, ∃ B : ℝ, ∀ᶠ L in atTop, normAmp (weightAmp (labelWeight k) (f L)) ≤ B
  close : Tendsto (fun L => xNorm 2 (toEnergy c (f L) - p)) atTop (𝓝 0)

theorem ShortLabels.small (h : ShortLabels c p f) (k : ℕ) :
    ∀ᶠ L in atTop, normAmp (weightAmp (labelWeight k) (f L)) ≤ L^(1/4:ℝ) := by
  obtain ⟨B,hB⟩ := h.bounded k
  filter_upwards [hB,(tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually_ge_atTop B]
    with L hN hL
  exact hN.trans hL

theorem ShortLabels.near (h : ShortLabels c p f) (hp : X 2 p) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ L in atTop, normAmp (toEnergy c (f L) - p) ≤ r := by
  filter_upwards [h.regular,h.close.eventually_le_const hr] with L hF hClose
  exact (amplitude_norm_of_X (x_sub hF.2.2 hp)).2.trans hClose

/-- At every fixed order the near dyads pay both branches of the
physical row, with the same price independently of the row index. -/
theorem short_near_rows {A : CollisionData} (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost : ℕ → ℝ}
    (windows : WindowTests E (newtonWindowCost cost (shortSignedRate c C₀ ℓ S.blocks.a b))
      S.design.windows S.blocks.trialPower)
    (hp : X 2 p) (hpos : 0 < normAmp p) (hSmall : xNorm 2 p ≤ Real.sqrt (c.mass*S.blocks.a)/8)
    (h : ShortLabels c p f) (q : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L in atTop, let e := normAmp (toEnergy c (f L))^2
      ∀ i : ℕ, L*e/4 ≤ c.mass*S.blocks.a*scale i → c.mass*S.blocks.a*scale i ≤ 4*(L*e) →
        ShortJets q completedSectors c L (f L) (L⁻¹ • trial.stages.rows S.design i)
          (fun _ => newtonSignedValue S.design trial.stages (f L) L i) (L^δ) := by
  have ha : 0 < S.blocks.a := S.fit.region.a_pos
  have hma : 0 < c.mass*S.blocks.a := trial.bounds.scale_pos
  have margin : newtonTaylorBudget c * Real.sqrt S.blocks.a ≤ min 1 trial.stages.b₀ :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans trial.margin
  have hQ : ∀ y ∈ ({p} : Set Amp), Amplitude y ∧ 0 < normAmp y := by
    rintro y (rfl : y = p)
    exact ⟨(amplitude_norm_of_X hp).1,hpos⟩
  have hc : IsCompact (ampLp '' ({p} : Set Amp)) := by
    rw [image_singleton]
    exact isCompact_singleton
  obtain ⟨lo,hlo,hi,hhi,r,hr,range⟩ := newton_energy_range hQ hc
  obtain ⟨ρ,hρ,active⟩ :=
    (short_active_expansion q c ha trial.positive b ℓ (shortRawPrice c ℓ S.blocks.a b q)).choose_spec.2
      (σ := S.core.fullSignedComparisonData) S.design (A := S.fit.region) trial.stages
      trial.controls margin hQ hc
  let H := 4*hi/(c.mass*S.blocks.a)
  let G := 4*(c.mass*S.blocks.a)/lo
  let Y := Real.sqrt (c.mass*S.blocks.a)/8
  have hY : 0 < Y := div_pos (Real.sqrt_pos.mpr hma) (by norm_num)
  have hH : 0 < H := div_pos (by positivity) hma
  obtain ⟨B,hB⟩ := h.bounded (q+2)
  obtain ⟨j₀,hj₀⟩ := exists_nat_ge B
  obtain ⟨N,_,inactive⟩ :=
    short_inactive_expansion q j₀ (σ := S.core.fullSignedComparisonData) S.design
      (A := S.fit.region) trial.stages hlo hH
  obtain ⟨R,hR⟩ := h.bounded (shortOrder q)
  have hScale : Tendsto scale atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have stage := S.design.windows.unbounded.comp hScale
  have grow := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp stage
  have ready : ∀ᶠ i in atTop, S.blocks.trialPower ≤ i ∧
      let j := S.design.windows.stage (scale i)
      max 3 (q+1) ≤ j ∧ 1 ≤ ℓ j ∧ G ≤ (j:ℝ) ∧ H ≤ (j:ℝ) ∧ R ≤ (j:ℝ) :=
    (eventually_ge_atTop _).and ((stage.eventually_ge_atTop _).and
      (((trial.width.comp stage).eventually_ge_atTop 1).and ((grow.eventually_ge_atTop G).and
        ((grow.eventually_ge_atTop H).and (grow.eventually_ge_atTop R)))))
  filter_upwards [h.regular,h.close.eventually_le_const hY,h.near hp hr,h.near hp hρ,
    hB,hR,h.small (4*(q+2+4)+1),active,inactive,(tendsto_rpow_atTop hδ).eventually_ge_atTop N,
    near_dyad_tail (B := hi) hlo hma ready,short_near_rate (hi := hi) windows hma hlo hδ,
    eventually_ge_atTop (1:ℝ)]
    with L hF hClose hNear hDist h₀ hN hGate use skip hSize hTail hRate hL
  intro e i left right
  let j := S.design.windows.stage (scale i)
  obtain ⟨hf,hw,he⟩ := hF
  have hL₀ := zero_lt_one.trans_le hL
  have hE := (amplitude_norm_of_X he).1
  have hRange := range p rfl hE hNear
  obtain ⟨⟨hi',hj,hWidth,lower,upper,label⟩,hHi⟩ := hTail e hRange i ⟨left,right⟩
  rcases le_or_gt (2 * (c.mass*S.blocks.a) * scale i) (L*e) with hOut | hIn
  · exact ((skip hf hw hE (h₀.trans (hj₀.trans (le_add_of_nonneg_right zero_le_one)))
      hRange.1 i hHi hOut).mono hSize).congr rfl
  have hCap : xNorm 2 (toEnergy c (f L)) ≤ Real.sqrt (c.mass*S.blocks.a)/4 := by
    have ht := xNorm_add_le (x_sub he hp) hp
    rw [sub_add_cancel] at ht
    exact ht.trans ((add_le_add hClose hSmall).trans_eq (by unfold Y; ring))
  have hLo : L ≤ (j+1 : ℝ) * scale i := by
    have hGl : L ≤ G * scale i := by
      unfold G
      rw [div_mul_eq_mul_div,le_div_iff₀ hlo]
      exact (mul_le_mul_of_nonneg_left hRange.1 hL₀.le).trans (by linarith only [left])
    exact hGl.trans (mul_le_mul_of_nonneg_right (lower.trans (le_add_of_nonneg_right zero_le_one))
      (by unfold scale; positivity))
  have hHi' : scale i ≤ (j+1 : ℝ) * L :=
    hHi.trans (mul_le_mul_of_nonneg_right (upper.trans (le_add_of_nonneg_right zero_le_one)) hL₀.le)
  have hLabel : normAmp (weightAmp (labelWeight (shortOrder q)) (f L)) ≤ j+1 :=
    hN.trans (label.trans (le_add_of_nonneg_right zero_le_one))
  have raw : ShortRawStage q c S.blocks.a b ℓ j L (scale i) (f L)
      (shortRawPrice c ℓ S.blocks.a b q j) := by
    intro hj' ha' hb hbj hℓ hr'
    have valid : 0 < S.blocks.a ∧ validStage (fun k => (b k : ℝ)) ℓ j := ⟨ha',hj',hb,hbj,hℓ⟩
    rw [shortRawPrice,dite_eq_left valid]
    exact (short_raw_stage q c ha' b ℓ j hj' hb hbj hℓ).choose_spec.2 hL hr' hLo hHi'
      hf hw hE hLabel right hIn.le hj' ha' hb hbj hℓ hr'
  have hJet := use p rfl hf hw he hCap hDist hGate i hi' hj hWidth hLo hHi' hLabel
    ((div_le_iff₀' (by norm_num : (0:ℝ)<4)).mpr right) hIn.le raw
  have hPaid := (short_row_price_le c C₀ ℓ S.blocks.a b
    ((Nat.le_succ q).trans (le_trans (le_max_right _ _) hj))).trans (hRate e hRange i left right)
  rw [shortRowPrice,dite_eq_left (show 0 < S.blocks.a ∧ 0 < C₀ from ⟨ha,trial.positive⟩)] at hPaid
  exact (hJet.mono hPaid).congr rfl

end QG.Scalar.Fields
