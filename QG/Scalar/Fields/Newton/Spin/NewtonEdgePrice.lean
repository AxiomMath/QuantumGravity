import QG.Scalar.Fields.Newton.Spin.NewtonEdgeWick
import QG.Scalar.Fields.Newton.Spin.NewtonWickPrice

/-! Uniform price of the Taylor, unit and reserve columns at one lower edge. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
open private trialOrderedGuard from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option maxRecDepth 8192

variable (c : Constants) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hbj : b ≤ (j:ℝ)^18)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (ps : List TrialRealTaylorTerm)

local notation "β" => trialOrderedGuard a j
local notation "hwν" => Measurable.comp (trialReserveWeight_measurable j b)
  (Continuous.measurable (trialOmega_continuous (c := c)))
local notation "hwνC" => fun k => Eq.trans_le
  (abs_of_nonneg (And.left (trialReserveWeight_bound hj hb hbj (omega c 1 k))))
  (And.right (trialReserveWeight_bound hj hb hbj (omega c 1 k)))

local notation "T[" x "," hq "," hr "]" =>
  trialStageTaylorWickAtLowerEdge x F j hj ha hq hr ℓ hℓ β ps
local notation "G₀[" x "," hq "," hr "]" =>
  newtonWindowGram x F j hj ha hq hr ℓ hℓ
    (w := fun _ => 1) measurable_const (W := 1) (fun _ => abs_one.le)
local notation "Gν[" x "," hq "," hr "]" =>
  newtonWindowGram x F j hj ha hq hr ℓ hℓ hwν hwνC

/-- The actual three symbols at a given lower edge. -/
def newtonEdgeValue {q : ℝ} (hq : 1 ≤ q) (f : {f : Amp // Amplitude f}) : ℝ × ℝ × ℝ :=
  ((newtonEdgeTaylor c F j hj hq ℓ hℓ a ps f).re,
    (newtonEdgeGram c F j hj hq ℓ hℓ (w := fun _ => 1) measurable_const (M := 1)
      (fun _ => abs_one.le) f).re,
    (newtonEdgeGram c F j hj hq ℓ hℓ hwν hwνC f).re)

set_option maxHeartbeats 1000000 in
/-- The same comparison constant works on every realization and every
admissible normalized amplitude, before fixing the physical radius. -/
theorem newton_edge_price {q : ℝ} (hq : 1 ≤ q) :
    ∃ K ≥ (1:ℝ), ∀ {C : ℝ}, K ≤ C →
      ∀ (x : Realized c) (S : Sectors x.H), x.F = S.fock c.hbar →
      ∀ (r : ℝ) (hr : 1 ≤ r) (f : {f : Amp // Amplitude f}),
        Amplitude (toEnergy c f.val) → normAmp (toEnergy c f.val)^2 ≤ 4*c.mass*a →
        ∀ {v : x.H.E} {N : ℝ}, (S.fock c.hbar).energy.graphBound 1 v N →
          let u := S.displacement (r • f.val) v
          let W := newtonCountWindow x.F (trialPhysicalAnnulus_measurable c j 1) j a r 0
          let w := newtonEdgeValue c F j hj (a := a) hb hbj ℓ hℓ ps hq f
          ‖u - W u‖ ≤ N/r →
            NewtonWickPrice T[x,hq,hr] w.1 C r N u ∧
            NewtonWickPrice G₀[x,hq,hr] w.2.1 C r N u ∧
            NewtonWickPrice Gν[x,hq,hr] w.2.2 C r N u := by
  obtain ⟨hG,hS⟩ := newton_edge_gram c F j hj hq ℓ hℓ
    (w := fun _ => 1) measurable_const (M := 1) (fun _ => abs_one.le)
    ha (fun _ => ⟨zero_le_one,le_rfl⟩)
  obtain ⟨hR,hR'⟩ := newton_edge_gram c F j hj hq ℓ hℓ hwν hwνC
    ha (fun k => trialReserveWeight_bound hj hb hbj (omega c 1 k))
  obtain ⟨M,hM,hT⟩ := (newton_edge_taylor c F j hj hq ℓ hℓ ha ps).price
    (fun x _ hr => (trialStageTaylorWickAtLowerEdge_spec x F j hj ha hq hr ℓ hℓ β ps
      (trialPhysicalLogCutoff c)).1)
  obtain ⟨G,_,hG₀⟩ := hG.price hS
  obtain ⟨D,_,hGν⟩ := hR.price hR'
  refine ⟨max M (max G D),hM.trans (le_max_left _ _),?_⟩
  intro C hC x S hFree r hr f hf hE v N hv u W w hTail
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hC
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  exact ⟨hT h₁ x S hFree r hr f hf hE hv hTail, hG₀ h₃ x S hFree r hr f hf hE hv hTail,
    hGν h₄ x S hFree r hr f hf hE hv hTail⟩

end QG.Scalar.Fields
