import QG.Scalar.Fields.Newton.Spin.NewtonWickCost
import QG.Scalar.Fields.Newton.Spin.NewtonRawTransport
import QG.Scalar.Fields.Newton.Activation.NewtonGramSoft

/-! The six physical comparisons on the active mass support. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion QG.Spectral
open private wick_price validStage from QG.Scalar.Fields.Newton.Spin.NewtonWickCost

set_option autoImplicit false
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hFree : x.F = S.fock c.hbar) {a : ℝ} (ha : 0 < a) (b ℓ : ℕ → ℝ)

set_option maxHeartbeats 1300000 in
include hFree in
/-- At an active near radius the paid stage price gives all six raw
column bounds. The choice of the six values is independent of the input. -/
theorem newton_wick_columns {A B b₁ : ℝ} (hA : 0 < A) (hB : 1 ≤ B) (hb₁ : 0 < b₁) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) → Amplitude (toEnergy c f) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      let e := normAmp (toEnergy c f)^2
      b₁ ≤ e → ∀ (j : ℕ) (hj : 3 ≤ j) (hb : 0 < b j) (hbj : b j ≤ (j:ℝ)^18)
        (hℓ : 0 < ℓ j) {r : ℝ} (hr : 1 ≤ r), L ≤ A*r → r ≤ B*L →
        newtonWickCost c a b ℓ j ≤ r → movingOrderedWaitTaylorMassProfile c a (L/r*e) ≠ 0 →
        ∀ {v : x.H.E} {N : ℝ}, (S.fock c.hbar).energy.graphBound 16 v N →
          let u := S.scaling L (S.displacement (L • f) v)
          NewtonGramColumns x trialProfiles hj ha hb hbj hℓ (trialOrderedEinsteinTerms c j) hr
            (newtonWickValues c a b ℓ j (newtonShellLabel f L r)) u (L^(-1+5/4096:ℝ)*N) := by
  filter_upwards [newton_raw_transport S hFree hA hB ha hb₁, eventually_gt_atTop (0:ℝ)]
    with L hRaw hL
  intro f hf hfW hE h₁₇ e he j hj hb hbj hℓ r hr hLo hHi hCost hMass v N hv u
  have hValid : 0 < a ∧ validStage b ℓ j := ⟨ha,hj,hb,hbj,hℓ⟩
  rw [newtonWickCost, dite_eq_left hValid] at hCost
  have hPrice := (wick_price c a b ℓ ha j hj hb hbj hℓ).choose_spec
  have hr₀ := zero_lt_one.trans_le hr
  obtain ⟨hGraph,hTail,hCut⟩ := hRaw hf hfW hE h₁₇ he j hr₀ hLo hHi
    (zero_lt_one.trans_le hPrice.1) hCost hMass hv
  obtain ⟨hf',hE',hEq⟩ := newton_shell_label_spec hL hr₀ hf hE
  have hRange : normAmp (toEnergy c (newtonShellLabel f L r))^2 ≤ 4*c.mass*a := by
    rw [hEq]
    have hm := (movingOrderedWaitTaylorMassProfile_support c ha hMass).2
    have hpos : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
    linarith only [hm, mul_pos hpos ha]
  intro q hq₂ hq
  obtain ⟨ht,h₀,hν⟩ := hPrice.2 x S hFree r hr hf' hE' hRange hGraph hTail q hq₂ hq
  have hT := hCut ht.1 ht.2.1 ht.2.2
  have hOne := hCut h₀.1 h₀.2.1 h₀.2.2
  have hReserve := hCut hν.1 hν.2.1 hν.2.2
  exact ⟨hT,hOne,hReserve⟩

end QG.Scalar.Fields
