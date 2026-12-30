import QG.Scalar.Fields.Newton.Spin.NewtonEdgePrice
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedEinsteinSetup

/-! The two-edge cost can be specified before the clock mesh and calibration. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
open private trialOrderedGuard from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option maxRecDepth 8192

variable (c : Constants) (a : ℝ) (b ℓ : ℕ → ℝ)

private def validStage (j : ℕ) : Prop :=
  3 ≤ j ∧ 0 < b j ∧ b j ≤ (j:ℝ)^18 ∧ 0 < ℓ j

/-- The symbols on the canonical profiles. Values outside the domain
of the installed stage and its two probes are immaterial. -/
def newtonWickValues (j : ℕ) (f : Amp) (q : ℝ) : ℝ × ℝ × ℝ :=
  if h : validStage b ℓ j ∧ 1 ≤ q ∧ Amplitude f then
    newtonEdgeValue c trialProfiles j h.1.1 (a := a) h.1.2.1 h.1.2.2.1
      (ℓ j) h.1.2.2.2 (trialOrderedEinsteinTerms c j) h.2.1 ⟨f,h.2.2⟩
  else 0

variable (ha : 0 < a) (j : ℕ) (hj : 3 ≤ j) (hb : 0 < b j)
    (hbj : b j ≤ (j:ℝ)^18) (hℓ : 0 < ℓ j)

local notation "prof" => trialProfiles
local notation "β" => trialOrderedGuard a j
local notation "ps" => trialOrderedEinsteinTerms c j
local notation "hwν" => Measurable.comp (trialReserveWeight_measurable j (b j))
  (Continuous.measurable (trialOmega_continuous (c := c)))
local notation "hwνC" => fun k => Eq.trans_le
  (abs_of_nonneg (And.left (trialReserveWeight_bound hj hb hbj (omega c 1 k))))
  (And.right (trialReserveWeight_bound hj hb hbj (omega c 1 k)))

local notation "T[" x "," hq "," hr "]" =>
  trialStageTaylorWickAtLowerEdge x prof j hj ha hq hr (ℓ j) hℓ β ps
local notation "G₀[" x "," hq "," hr "]" =>
  newtonWindowGram x prof j hj ha hq hr (ℓ j) hℓ
    (w := fun _ => 1) measurable_const (W := 1) (fun _ => abs_one.le)
local notation "Gν[" x "," hq "," hr "]" =>
  newtonWindowGram x prof j hj ha hq hr (ℓ j) hℓ hwν hwνC

set_option maxHeartbeats 1400000 in
private theorem wick_price :
    ∃ C ≥ (1:ℝ), ∀ (x : Realized c) (S : Sectors x.H), x.F = S.fock c.hbar →
      ∀ (r : ℝ) (hr : 1 ≤ r) {f : Amp}, Amplitude f → Amplitude (toEnergy c f) →
        normAmp (toEnergy c f)^2 ≤ 4*c.mass*a →
        ∀ {v : x.H.E} {N : ℝ}, (S.fock c.hbar).energy.graphBound 1 v N →
          let u := S.displacement (r • f) v
          let W := newtonCountWindow x.F (trialPhysicalAnnulus_measurable c j 1) j a r 0
          ‖u - W u‖ ≤ N/r → ∀ q, q = 1 ∨ q = 2 → ∀ hq : 1 ≤ q,
            let w := newtonWickValues c a b ℓ j f q
            NewtonWickPrice T[x,hq,hr] w.1 C r N u ∧
            NewtonWickPrice G₀[x,hq,hr] w.2.1 C r N u ∧
            NewtonWickPrice Gν[x,hq,hr] w.2.2 C r N u := by
  obtain ⟨C,hC,h₁⟩ := newton_edge_price c prof j hj ha hb hbj (ℓ j) hℓ ps (q := 1) le_rfl
  obtain ⟨D,_,h₂⟩ := newton_edge_price c prof j hj ha hb hbj (ℓ j) hℓ ps (q := 2) (by norm_num)
  refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
  intro x S hFree r hr f hf hE hRange v N hv u W hTail q hq₂ hq w
  have hValid : validStage b ℓ j ∧ 1 ≤ q ∧ Amplitude f := ⟨⟨hj,hb,hbj,hℓ⟩,hq,hf⟩
  simp only [w, newtonWickValues, dite_eq_left hValid]
  rcases hq₂ with rfl | rfl
  · exact h₁ (le_max_left C D) x S hFree r hr ⟨f,hf⟩ hE hRange hv hTail
  · exact h₂ (le_max_right C D) x S hFree r hr ⟨f,hf⟩ hE hRange hv hTail

/-- Feed this function to the cost argument of
`exists_calibrated_field_selection_controlled` after choosing b and ℓ. -/
def newtonWickCost : ℝ :=
  if h : 0 < a ∧ validStage b ℓ j then
    (wick_price c a b ℓ h.1 j h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose ^ 8192
  else 0

end QG.Scalar.Fields
