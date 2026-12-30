import QG.Scalar.Fields.Newton.Spin.ShortEdgeJet
import QG.Scalar.Fields.Newton.Activation.ShortRawStage

/-! The Taylor and Gram jets on the two canonical lower edges give a single stage price. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
open private trialOrderedGuard from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private trialOrderedOneGram trialOrderedReserveGram
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramWord
open private validStage from QG.Scalar.Fields.Newton.Spin.NewtonWickCost

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable (q : ℕ) (c : Constants) {a : ℝ} (ha : 0 < a) (b : ℕ → ℕ) (ℓ : ℕ → ℝ)
  (j : ℕ) (hj : 3 ≤ j) (hb : 0 < (b j : ℝ)) (hbj : (b j : ℝ) ≤ (j : ℝ)^18)
  (hℓ : 0 < ℓ j)

local notation "x" => RadialRegistration.base c
local notation "ps" => trialOrderedEinsteinTerms c j
local notation "hwν" => Measurable.comp (trialReserveWeight_measurable j (b j : ℝ))
  (Continuous.measurable (trialOmega_continuous (c := c)))
local notation "hwνC" => fun k => Eq.trans_le
  (abs_of_nonneg (And.left (trialReserveWeight_bound hj hb hbj (omega c 1 k))))
  (And.right (trialReserveWeight_bound hj hb hbj (omega c 1 k)))

local notation "T[" hq "," hr "]" =>
  trialStageTaylorWickAtLowerEdge x trialProfiles j hj ha hq hr (ℓ j) hℓ
    (trialOrderedGuard a j) ps
local notation "G₀[" hq "," hr "]" =>
  newtonWindowGram x trialProfiles j hj ha hq hr (ℓ j) hℓ
    (w := fun _ => 1) measurable_const (W := 1) (fun _ => abs_one.le)
local notation "Gν[" hq "," hr "]" =>
  newtonWindowGram x trialProfiles j hj ha hq hr (ℓ j) hℓ hwν hwνC
local notation "t[" hq "]" => newtonEdgeTaylor c trialProfiles j hj hq (ℓ j) hℓ a ps
local notation "g₀[" hq "]" =>
  newtonEdgeGram c trialProfiles j hj hq (ℓ j) hℓ
    (w := fun _ => 1) measurable_const (M := 1) (fun _ => abs_one.le)
local notation "gν[" hq "]" => newtonEdgeGram c trialProfiles j hj hq (ℓ j) hℓ hwν hwνC

set_option maxHeartbeats 2000000 in
include hj ha hb hbj hℓ in
/-- The six physical short jets have a single price at the fixed stage,
uniform in the two scales and incident label. -/
theorem short_raw_stage :
    ∃ C ≥ (1 : ℝ), ∀ {L r : ℝ}, 1 ≤ L → 1 ≤ r →
      L ≤ (j+1 : ℝ)*r → r ≤ (j+1 : ℝ)*L →
      ∀ {f : Amp}, Amplitude f → (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
        Amplitude (toEnergy c f) → normAmp (weightAmp (labelWeight (shortOrder q)) f) ≤ j+1 →
        let e := normAmp (toEnergy c f)^2
        c.mass*a*r ≤ 4*(L*e) → L*e ≤ 2*(c.mass*a)*r →
        ShortRawStage q c a b ℓ j L r f C := by
  have hTaylor {s : ℝ} (hq : 1 ≤ s) : ShortWickJet q c j a (fun _ hr => T[hq,hr]) t[hq] :=
    short_edge_taylor_jet q c trialProfiles j hj hq (ℓ j) hℓ ha ps
  have hUnit {s : ℝ} (hq : 1 ≤ s) : ShortWickJet q c j a (fun _ hr => G₀[hq,hr]) g₀[hq] :=
    short_edge_gram_jet q c trialProfiles j hj hq (ℓ j) hℓ ha measurable_const
      (fun _ => abs_one.le) (fun _ => ⟨zero_le_one,le_rfl⟩)
  have hReserve {s : ℝ} (hq : 1 ≤ s) : ShortWickJet q c j a (fun _ hr => Gν[hq,hr]) gν[hq] :=
    short_edge_gram_jet q c trialProfiles j hj hq (ℓ j) hℓ ha hwν hwνC
      (fun k => trialReserveWeight_bound hj hb hbj (omega c 1 k))
  have hOne : 1 ≤ (1 : ℝ) := le_rfl
  have hTwo : 1 ≤ (2 : ℝ) := by norm_num
  obtain ⟨T₁, _, jetT₁⟩ := hTaylor hOne
  obtain ⟨G₁, _, jetG₁⟩ := hUnit hOne
  obtain ⟨R₁, _, jetR₁⟩ := hReserve hOne
  obtain ⟨T₂, _, jetT₂⟩ := hTaylor hTwo
  obtain ⟨G₂, _, jetG₂⟩ := hUnit hTwo
  obtain ⟨R₂, _, jetR₂⟩ := hReserve hTwo
  let C₁ := max T₁ (max G₁ R₁)
  let C₂ := max T₂ (max G₂ R₂)
  let C := max 1 (max C₁ C₂)
  have hC₁ : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_right 1 _)
  have hC₂ : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_right 1 _)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro L r hL hr hLo hRo f hf hw hE hR e hNear hUpper
  dsimp only [ShortRawStage, ShortRawJets]
  intro _ _ _ _ _ _ edge hEdge hq
  have values (y : Amp) :
      newtonWickValues c a (fun k => (b k : ℝ)) ℓ j (newtonShellLabel y L r) edge =
        (newtonShellValue t[hq] L r y, newtonShellValue g₀[hq] L r y,
          newtonShellValue gν[hq] L r y) := by
    by_cases hy : Amplitude (newtonShellLabel y L r)
    · have h : validStage (fun k => (b k : ℝ)) ℓ j ∧ 1 ≤ edge ∧
          Amplitude (newtonShellLabel y L r) := ⟨⟨hj, hb, hbj, hℓ⟩, hq, hy⟩
      simp only [newtonWickValues, newtonShellValue, dite_eq_left h, dite_eq_left hy,
        newtonEdgeValue]
    · have h : ¬(validStage (fun k => (b k : ℝ)) ℓ j ∧ 1 ≤ edge ∧
          Amplitude (newtonShellLabel y L r)) := fun hv => hy hv.2.2
      simp only [newtonWickValues, newtonShellValue, dite_eq_right h, dite_eq_right hy]
      rfl
  have hT : (fun y => (newtonWickValues c a (fun k => (b k : ℝ)) ℓ j
      (newtonShellLabel y L r) edge).1) = newtonShellValue t[hq] L r :=
    funext fun y => congrArg Prod.fst (values y)
  have hG : (fun y => (newtonWickValues c a (fun k => (b k : ℝ)) ℓ j
      (newtonShellLabel y L r) edge).2.1) = newtonShellValue g₀[hq] L r :=
    funext fun y => congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) (values y)
  have hReserveValue : (fun y => (newtonWickValues c a (fun k => (b k : ℝ)) ℓ j
      (newtonShellLabel y L r) edge).2.2) = newtonShellValue gν[hq] L r :=
    funext fun y => congrArg (fun w : ℝ × ℝ × ℝ => w.2.2) (values y)
  rw [hT, hG, hReserveValue]
  simp only [trialStagePhysicalTaylorWick, trialOrderedOneGram, trialOrderedReserveGram,
    trialStagePhysicalWeightedGram_eq_newtonWindowGram]
  rcases hEdge with rfl | rfl
  · exact ⟨(jetT₁ hL hr hLo hRo hf hw hE hR hNear hUpper).mono
        ((le_max_left _ _).trans hC₁),
      (jetG₁ hL hr hLo hRo hf hw hE hR hNear hUpper).mono
        ((le_max_left G₁ R₁).trans ((le_max_right _ _).trans hC₁)),
      (jetR₁ hL hr hLo hRo hf hw hE hR hNear hUpper).mono
        ((le_max_right G₁ R₁).trans ((le_max_right _ _).trans hC₁))⟩
  · exact ⟨(jetT₂ hL hr hLo hRo hf hw hE hR hNear hUpper).mono
        ((le_max_left _ _).trans hC₂),
      (jetG₂ hL hr hLo hRo hf hw hE hR hNear hUpper).mono
        ((le_max_left G₂ R₂).trans ((le_max_right _ _).trans hC₂)),
      (jetR₂ hL hr hLo hRo hf hw hE hR hNear hUpper).mono
        ((le_max_right G₂ R₂).trans ((le_max_right _ _).trans hC₂))⟩

end QG.Scalar.Fields
