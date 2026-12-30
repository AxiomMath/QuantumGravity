import QG.Scalar.Dynamics.Radiation.Counting.PulseJetStep

/-! The second variation of both signed shears includes the
translation by the incoming first variation. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields
open private normAmp_real_smul normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private innerPulseImpulseEdge_support from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealImpulsePrices

variable {c : Constants} {L b G F K T : ℝ} {a u v X : Amp} {q p j : ℕ}

theorem pulse_edge_norm (hL : 0 < L) (ha : Amplitude a) (hj : j = 2 ∨ j = 8) :
    normAmp (innerPulseImpulseEdge T a L j) = L*normAmp a := by
  have hu := pulseLab_valid hL ha
  rcases hj with rfl | rfl
  · exact pulseLab_norm hL ha
  · change normAmp (-freeFlight (L*T) (pulseLab L a)) = _
    have hf := freeFlight_valid (L*T) hu
    rw [← ampLp_norm (amplitude_neg hf),ampLp_neg hf,norm_neg,ampLp_norm hf,
      normAmp_flight,pulseLab_norm hL ha]

set_option maxHeartbeats 900000 in
theorem PulseJet.kick (A : Shear c)
    (h : PulseJet L b G q u v X) (hL : 1 ≤ L) (hG : 0 ≤ G)
    (hK : 0 ≤ K) (hF : 1 ≤ F) (hx : normAmp X ≤ F*L*|b|)
    (hp : q ≤ p) (hp' : 2 ≤ p)
    {e : Amp} (he : Amplitude e) (hes : ∀ k ∉ pulseRegion L 2, e k = 0)
    (heN : normAmp e ≤ F*L)
    (hPrice : let g := b • e
      normAmp (idealImpulseDrift A g X) ≤ K/L*normAmp g*(normAmp g + normAmp X) ∧
        (∀ᵐ k ∂volume, k ∉ pulseRegion L 2 → idealImpulseDrift A g X k = 0) ∧
        ∀ {Y : Amp}, Amplitude Y →
          normAmp (idealImpulseDrift A g X - idealImpulseDrift A g Y) ≤
            K/L*normAmp g*normAmp (X-Y)) :
    ∃ Y : Amp, Y =ᵐ[volume] b • e + (X + idealImpulseDrift A (b • e) X) ∧
      PulseJet L b (G+(K*F*(2*F)+K*F*G)) p (e+u) (v + idealImpulseDrift A e u) Y := by
  have hl := zero_lt_one.trans_le hL
  let g := b • e
  let d := idealImpulseDrift A g X
  let z := idealImpulseDrift A e u
  let Y := (pulseRegion L p).indicator (g + (X + d))
  have hg : Amplitude g := line_valid he _
  have hd : Amplitude d := config_valid _
  have hz : Amplitude z := config_valid _
  have hY : Amplitude Y :=
    amplitude_indicator (amplitude_add hg (amplitude_add h.valid hd)) (pulseRegion_measurable L p)
  have hgN : normAmp g ≤ F*L*|b| := by
    rw [show g = b • e from rfl,normAmp_real_smul _ he,mul_comm |b|]
    gcongr
  obtain ⟨hN,hS,hLip⟩ := hPrice
  have heq : Y =ᵐ[volume] g + (X + d) := by
    filter_upwards [hS] with k hk
    by_cases hkp : k ∈ pulseRegion L p
    · exact indicator_of_mem hkp _
    have h₂ := mt (@pulseRegion_mono L hL 2 p hp' k) hkp
    have hq := mt (@pulseRegion_mono L hL q p hp k) hkp
    unfold Y
    rw [indicator_of_notMem hkp]
    simp only [Pi.add_apply,g,Pi.smul_apply,hes k h₂,smul_zero,h.support k hq,
      show d k = 0 from hk h₂,zero_add]
  refine ⟨Y,heq,h.step he hd hz hY (fun _ hk => indicator_of_notMem hk _) heq ?_ ?_⟩
  · refine hN.trans ?_
    calc
      _ ≤ K/L*(F*L*|b|)*(F*L*|b| + F*L*|b|) := by
        gcongr
        unfold normAmp
        positivity
      _ = K*F*(2*F)*L*b^2 := by
        rw [← sq_abs b]
        field_simp
        ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · rw [← normAmp_ae_eq ((EventuallyEq.rfl (f := d)).sub
        (idealImpulseDrift_real_smul A he h.linear b))]
    refine (hLip (line_valid h.linear b)).trans ?_
    calc
      _ ≤ K/L*(F*L*|b|)*(G*L*b^2) := by
        gcongr
        · exact Real.sqrt_nonneg _
        · exact h.firstError
      _ = K*F*G*L*|b|^3 := by rw [← sq_abs b]; field_simp
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

theorem pulse_edge_support {δ M : ℝ} (hL : 0 < L)
    (h : ∀ k : Space3, δ/L ≤ ‖k‖ → ‖k‖ ≤ M/L → k ∈ pulseRegion L 2)
    (ha : Amplitude a) (hs : ∀ k, ‖k‖ ∉ Icc δ M → a k = 0) (hj : j = 2 ∨ j = 8) :
    let e := innerPulseImpulseEdge T a L j
    (∀ k ∉ pulseRegion L 2, e k = 0) ∧
      (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → (b • e) k = 0) := by
  intro e
  have he := (innerPulseImpulseEdge_support (T := T) hL ha hs hj).1
  exact ⟨fun k hk => he k (fun hh => hk (h k hh.1 hh.2)), Eventually.of_forall fun k hk => by
    rw [Pi.smul_apply,show e k = 0 from he k hk,smul_zero]⟩

end QG.Scalar.Dynamics.Radiation
