import QG.Scalar.Fields.Newton.Spin.HighEdgeJet
import QG.Scalar.Fields.Newton.Spin.HighRawStage

/-! A common stage price for the Taylor and Gram jets on both canonical lower edges. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
open private trialOrderedGuard from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private trialOrderedOneGram trialOrderedReserveGram
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramWord
open private validStage from QG.Scalar.Fields.Newton.Spin.NewtonWickCost
open private high_raw_band_mono from QG.Scalar.Fields.Newton.Spin.HighRawStage

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem high_wick_raw {c : Constants} {j : ℕ} {a : ℝ}
    {T : ∀ r : ℝ, 1 ≤ r → Op completedHilbert} {t : {g : Amp // Amplitude g} → ℂ}
    (h : HighWickJet c j a T t) :
    ∃ B : ℕ → ℝ, (∀ p, 1 ≤ B p) ∧ ∀ {L r : ℝ}, 1 ≤ L → ∀ hr : 1 ≤ r,
      L ≤ ((j:ℝ)+1)^7*r → r ≤ ((j:ℝ)+1)*L →
      ∀ {f : ℝ → Amp}, (∀ s, Amplitude (f s)) →
        (∀ s m, Amplitude (weightAmp (labelWeight m) (f s))) →
        Continuous (fun s => ampLp (f s)) → (∀ s, Amplitude (toEnergy c (f s))) →
        (∀ s, L*normAmp (toEnergy c (f s))^2 ≤ 2*(c.mass*a)*r) →
        let P : Op completedHilbert := (RadialRegistration.base c).F.energy.P (Iic (c.mass*(4*a*r)))
        HighRawJet c a L r f (P * carry (completedSectors.scaling r) (T r hr) * P)
          (newtonShellValue t L r) B := by
  obtain ⟨d, hd, C, _, N, hJet⟩ := h
  let B (p : ℕ) := max (max d (N:ℝ)) (C p)
  have hdB : d ≤ B 0 := (le_max_left _ _).trans (le_max_left _ _)
  have hNB : (N:ℝ) ≤ B 0 := (le_max_right _ _).trans (le_max_left _ _)
  have hCB (p : ℕ) : C p ≤ B p := le_max_right _ _
  refine ⟨B, fun p => hd.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro L r hL hr hLR hRL f hf hW hCont hE hEnergy P
  obtain ⟨Z, hZ, hTZ, hCurve⟩ := hJet hL hr hLR hRL
  obtain ⟨A, hA, hVar, hSecond, hZero, hAt⟩ := hCurve hf hW hCont hE hEnergy
  refine ⟨N, hNB, Z, hZ.trans (hCB 0), hTZ, A,
    fun q => high_raw_band_mono (hA q) hdB (hCB 0), hVar, hSecond, hZero, ?_⟩
  intro s V
  obtain ⟨hValue, h₀, ⟨D, hLine, hD⟩, hAct⟩ := hAt s
  exact ⟨hValue.trans (hCB 0), h₀, ⟨D, hLine.mono (hCB 321),
    fun p => (hD p).trans (hCB p)⟩, hAct⟩

variable (c : Constants) {a : ℝ} (ha : 0 < a) (b : ℕ → ℕ) (ℓ : ℕ → ℝ)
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

include hj ha hb hbj hℓ in
/-- The six physical jets have one price at a valid stage, uniform in the
two scales and the moving incident curve. -/
theorem high_raw_stage :
    ∃ B : ℕ → ℝ, (∀ p, 1 ≤ B p) ∧ ∀ {L r : ℝ}, 1 ≤ L → 1 ≤ r →
      L ≤ ((j:ℝ)+1)^7*r → r ≤ ((j:ℝ)+1)*L →
      ∀ {f : ℝ → Amp}, (∀ s, Amplitude (f s)) →
        (∀ s m, Amplitude (weightAmp (labelWeight m) (f s))) →
        Continuous (fun s => ampLp (f s)) → (∀ s, Amplitude (toEnergy c (f s))) →
        (∀ s, L*normAmp (toEnergy c (f s))^2 ≤ 2*(c.mass*a)*r) →
        HighRawStage c a b ℓ j L r f B := by
  have hTaylor {s : ℝ} (hq : 1 ≤ s) : HighWickJet c j a (fun _ hr => T[hq,hr]) t[hq] :=
    high_edge_taylor_jet c trialProfiles j hj hq (ℓ j) hℓ ha ps
  have hUnit {s : ℝ} (hq : 1 ≤ s) : HighWickJet c j a (fun _ hr => G₀[hq,hr]) g₀[hq] :=
    high_edge_gram_jet c trialProfiles j hj hq (ℓ j) hℓ ha measurable_const
      (fun _ => abs_one.le) (fun _ => ⟨zero_le_one, le_rfl⟩)
  have hReserve {s : ℝ} (hq : 1 ≤ s) : HighWickJet c j a (fun _ hr => Gν[hq,hr]) gν[hq] :=
    high_edge_gram_jet c trialProfiles j hj hq (ℓ j) hℓ ha hwν hwνC
      (fun k => trialReserveWeight_bound hj hb hbj (omega c 1 k))
  have hOne : 1 ≤ (1:ℝ) := le_rfl
  have hTwo : 1 ≤ (2:ℝ) := by norm_num
  obtain ⟨T₁, hT₁, jetT₁⟩ := high_wick_raw (hTaylor hOne)
  obtain ⟨G₁, _, jetG₁⟩ := high_wick_raw (hUnit hOne)
  obtain ⟨R₁, _, jetR₁⟩ := high_wick_raw (hReserve hOne)
  obtain ⟨T₂, _, jetT₂⟩ := high_wick_raw (hTaylor hTwo)
  obtain ⟨G₂, _, jetG₂⟩ := high_wick_raw (hUnit hTwo)
  obtain ⟨R₂, _, jetR₂⟩ := high_wick_raw (hReserve hTwo)
  let C₁ (p : ℕ) := max (T₁ p) (max (G₁ p) (R₁ p))
  let C₂ (p : ℕ) := max (T₂ p) (max (G₂ p) (R₂ p))
  let B (p : ℕ) := max (C₁ p) (C₂ p)
  have hC₁ (p : ℕ) : C₁ p ≤ B p := le_max_left _ _
  have hC₂ (p : ℕ) : C₂ p ≤ B p := le_max_right _ _
  refine ⟨B, fun p => (hT₁ p).trans ((le_max_left _ _).trans (hC₁ p)), ?_⟩
  intro L r hL hr hLo hRo f hf hW hCont hE hEnergy
  dsimp only [HighRawStage, HighRawJets]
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
  · exact ⟨(jetT₁ hL hr hLo hRo hf hW hCont hE hEnergy).mono
        (fun p => (le_max_left _ _).trans (hC₁ p)),
      (jetG₁ hL hr hLo hRo hf hW hCont hE hEnergy).mono
        (fun p => (le_max_left _ _).trans ((le_max_right _ _).trans (hC₁ p))),
      (jetR₁ hL hr hLo hRo hf hW hCont hE hEnergy).mono
        (fun p => (le_max_right _ _).trans ((le_max_right _ _).trans (hC₁ p)))⟩
  · exact ⟨(jetT₂ hL hr hLo hRo hf hW hCont hE hEnergy).mono
        (fun p => (le_max_left _ _).trans (hC₂ p)),
      (jetG₂ hL hr hLo hRo hf hW hCont hE hEnergy).mono
        (fun p => (le_max_left _ _).trans ((le_max_right _ _).trans (hC₂ p))),
      (jetR₂ hL hr hLo hRo hf hW hCont hE hEnergy).mono
        (fun p => (le_max_right _ _).trans ((le_max_right _ _).trans (hC₂ p)))⟩

end QG.Scalar.Fields
