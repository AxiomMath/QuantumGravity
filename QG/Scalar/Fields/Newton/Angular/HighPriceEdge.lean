import QG.Scalar.Fields.Newton.Readings.HighPhasePrice
import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeJets
import QG.Scalar.Laboratory.Newton.Densities.NewtonGramLow
import QG.Scalar.Laboratory.Newton.Densities.NewtonIncrementPair
import QG.Scalar.Laboratory.Newton.Flow.NewtonMassLow
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEdge

/-! Strong derivative and low-frequency estimates for the undilated physical edge. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Scattering Canonical.CellRegion Canonical.BH.RegularFlow Geometry.Dirichlet
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

private theorem high_price_of_edge_jets {f : E → ℝ} {r B K : ℝ}
    (hr : 0 ≤ r) (hPair : NewtonKernelPair f)
    (hJets : ∀ z : E, ‖z‖ ≤ r → NewtonKernelJets 1 z f B B B)
    (hLow : ∀ {u : ℝ}, u ∈ Ioc (0 : ℝ) 1 → ∀ {y v : Amp}, X 2 y →
      Amplitude (weightAmp newtonInverseFrequency y) →
      X 2 v → (∀ k, u ≤ ‖k‖ → v k = 0) → ‖newtonPoint y‖ ≤ r →
      |fderiv ℝ f (newtonPoint y) (newtonPoint v)| ≤ K * newtonLowPrice u y v) :
    HighPhasePrice {z : E | ‖z‖ ≤ r} f := by
  have hZero := hJets 0 (by simpa only [norm_zero] using hr)
  let C := max B K
  have hBC : B ≤ C := le_max_left _ _
  have hKC : K ≤ C := le_max_right _ _
  refine ⟨hPair, hZero.gradient.smooth, C, hZero.value.nonneg.trans hBC, ?_, ?_⟩
  · intro z hz
    have h := hJets z hz
    have hD : ‖fderiv ℝ (newtonGradient f) z‖ ≤ B := by
      simpa only [norm_iteratedFDeriv_one] using h.gradient.bound 1 le_rfl
    exact ⟨(Real.norm_eq_abs (f z)).symm.trans_le (h.value.value.trans hBC),
      h.gradient.value.trans hBC, hD.trans hBC⟩
  · intro u hu y v hy hyW hv hSupport hY
    exact ⟨(hPair (newtonPoint y)).differentiableAt,
      (hLow hu hy hyW hv hSupport hY).trans
        (mul_le_mul_of_nonneg_right hKC (newton_low_price_nonneg u y v))⟩

/-- A single positive radius works for the mass and both removal Grams of
the actual lower edge, with the low price allowed to depend on the reserve bound. -/
theorem high_price_edge (c : Constants) :
    ∃ r > (0 : ℝ), ∀ {a : ℝ} {j : ℕ} (hj : 3 ≤ j) {b ℓ : ℝ}
      (hb : 0 < b) (hbj : b ≤ (j : ℝ)^18) (hℓ : 1 ≤ ℓ),
      trialOrderedStageBeta a j ≤ r → ∀ {q : ℝ}, 1 ≤ q →
        let w (z : E) := newtonPhysicalEdge c a hj hb hbj (zero_lt_one.trans_le hℓ) z q
        let Z := {z : E | ‖z‖ ≤ r}
        HighPhasePrice Z (fun z => (w z).1) ∧
        HighPhasePrice Z (fun z => (w z).2.1) ∧ HighPhasePrice Z (fun z => (w z).2.2) := by
  obtain ⟨rPair, _, hrPair, _, massPrice⟩ := newton_edge_mass_price c
  obtain ⟨rJets, _, hrJets, _, massJetsAll⟩ := newton_edge_mass_jets c
  obtain ⟨Dmass, _, massJets⟩ := massJetsAll 1
  obtain ⟨rMass, Kmass, hrMass, _, massLow⟩ := newton_mass_low c
  obtain ⟨rGram, Kgram, hrGram, hKgram, gramLow⟩ := newton_gram_low c
  obtain ⟨_, _, gramPrice⟩ := newton_edge_weighted_price
  obtain ⟨_, _, gramJetsAll⟩ := newton_edge_gram_jets
  obtain ⟨Dgram, _, gramJets⟩ := gramJetsAll 1
  let r := min rPair (min rJets (min rMass (min rGram (1 / 12))))
  have hr : 0 < r := lt_min hrPair (lt_min hrJets (lt_min hrMass (lt_min hrGram (by norm_num))))
  have hRadii : r ≤ min rPair (min rJets (min rMass (min rGram (1 / 12)))) := le_rfl
  simp only [le_min_iff] at hRadii
  obtain ⟨hPairRadius, hJetRadius, hMassRadius, hGramRadius, hGramJetRadius⟩ := hRadii
  refine ⟨r, hr, ?_⟩
  intro a j hj b ℓ hb hbj hℓ hβ q hq
  let hℓ₀ := zero_lt_one.trans_le hℓ
  let T := newtonEdgeOperators c trialProfiles j hj hq ℓ hℓ₀
  let β := trialOrderedStageBeta a j
  let mass := trialEinsteinCenterMass T c (j^4 - 2) β
  have hβ₀ : 0 ≤ β := by unfold β trialOrderedStageBeta; positivity
  have hMassPair : NewtonKernelPair mass := by
    intro z
    have h := newton_mass_increments c trialProfiles j hj hq ℓ hℓ₀ hℓ β
    refine newton_increment_pair h hrPair (fun n x hx => ?_) (j^4 - 2) z
    obtain ⟨v, hv, _⟩ :=
      (massPrice trialProfiles j hj hq ℓ hℓ₀ hℓ n hβ₀ (hβ.trans hPairRadius) le_rfl x hx).2.1
    exact ⟨v, hv⟩
  have hMass : HighPhasePrice {z : E | ‖z‖ ≤ r} mass := by
    refine high_price_of_edge_jets (B := Dmass) (K := Kmass) hr.le hMassPair (fun z hz => ?_) ?_
    · exact (massJets trialProfiles j hj hq ℓ hℓ₀ hℓ (j^4 - 2)
        hβ₀ hβ hJetRadius z hz).2
    · intro u hu y v hy hyW hv hSupport hY
      simpa only [newtonLowPrice, mul_assoc] using
        massLow trialProfiles j hj hq ℓ hℓ₀ hℓ hu hy hyW hv hSupport (hY.trans hMassRadius)
          hβ₀ (hβ.trans hMassRadius)
  have gram {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hW : ∀ k, |w k| ≤ M) :
      HighPhasePrice {z : E | ‖z‖ ≤ r} (newtonCenterGram T hw hW) := by
    have hGramPair : NewtonKernelPair (newtonCenterGram T hw hW) := by
      apply NewtonKernelPair.of_exists
      intro z
      obtain ⟨v, hv, _⟩ := (gramPrice c trialProfiles j hj hq ℓ hℓ₀ hℓ hw hW z le_rfl).2.1
      exact ⟨v, hv⟩
    refine high_price_of_edge_jets (B := Dgram * M) (K := Kgram * M)
      hr.le hGramPair (fun z hz => ?_) ?_
    · exact (gramJets c trialProfiles j hj hq ℓ hℓ₀ hℓ hw hW hGramJetRadius z hz).2
    · intro u hu y v hy hyW hv hSupport hY
      let W := normAmp (weightAmp newtonInverseFrequency y)
      have hM : 0 ≤ M := (abs_nonneg _).trans (hW 0)
      calc
        _ ≤ Kgram * M * W * Real.sqrt u * normAmp v :=
          gramLow trialProfiles j hj hq ℓ hℓ₀ hℓ hu hy hyW hv hSupport
            (hY.trans hGramRadius) hw hW
        _ ≤ Kgram * M * (1 + W) * Real.sqrt u * normAmp v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
              (mul_nonneg hKgram.le hM)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
        _ = _ := by unfold newtonLowPrice W; ring
  have hUnit := gram (w := fun _ => 1) (M := 1) measurable_const (fun _ => abs_one.le)
  let reserve (k : Space3) := trialReserveWeight j b (omega c 1 k)
  have hReserveMeas : Measurable reserve :=
    (trialReserveWeight_measurable j b).comp trialOmega_continuous.measurable
  have hReserveBound (k : Space3) : |reserve k| ≤ b⁻¹ := by
    have hk := trialReserveWeight_bound hj hb hbj (omega c 1 k)
    exact (abs_of_nonneg hk.1).trans_le hk.2
  have hReserve := gram hReserveMeas hReserveBound
  simpa only [newtonPhysicalEdge, dite_eq_left hq] using And.intro hMass (And.intro hUnit hReserve)

end QG.Scalar.Fields
