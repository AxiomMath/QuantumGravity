import QG.Scalar.Fields.Newton.Activation.NewtonSoftExpansion
import QG.Scalar.Fields.Newton.Activation.NewtonNearMargin
import QG.Scalar.Fields.Newton.Spin.NewtonWickDyad
import QG.Scalar.Fields.Newton.Activation.HighTrialSchedule

/-! The actual two-edge middle at every near radius below the upper
mass threshold. The price is fixed before the registered spectrum. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale trialProfiles)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-- The two Taylor and four Gram tests at a fixed stage on the
original profiles, with the physical shell dilation on their values. -/
def NewtonRawStage (c : Constants) (a : ℝ) (b : ℕ → ℕ) (ℓ : ℕ → ℝ)
    (j : ℕ) (L r : ℝ) (f : Amp) (C : ℝ) : Prop :=
  ∀ (hj : 3 ≤ j) (ha : 0 < a) (hb : 0 < (b j : ℝ)) (hbj : (b j : ℝ) ≤ (j : ℝ)^18)
    (hℓ : 0 < ℓ j) (hr : 1 ≤ r),
    NewtonRawJets c trialProfiles hj ha hb hbj hℓ (trialOrderedEinsteinTerms c j) hr L f
      (fun y => newtonWickValues c a (fun k => b k) ℓ j (newtonShellLabel y L r)) C

/-- The margin, the five smooth readings on each edge, both polynomial
substitutions and the signed correction all follow from the raw tests.
The bound is independent of the design and the polynomial witnesses. -/
theorem newton_middle_expansion (c : Constants) {a C₀ : ℝ} (ha : 0 < a) (hC : 0 < C₀)
    (b : ℕ → ℕ) (ℓ C : ℕ → ℝ) :
    ∃ B : ℕ → ℝ, (∀ j, 1 ≤ B j) ∧ ∀ {σ : Comparison completedHilbert} {M : UpperMesh}
      (d : Design c M) {m : ℕ}
      {A : CellRegion.Data (RadialRegistration.before c σ) d.windows a m}
      (P : EinsteinStages A (fun j => (b j : ℝ)) ℓ C₀), P.controls →
      newtonTaylorBudget c * Real.sqrt a ≤ min 1 P.b₀ →
      ∀ (i : ℕ) (hi : m ≤ i),
      let j : {j : ℕ // P.first ≤ j} := ⟨d.windows.stage (scale i), (P.onset i hi).choose⟩
      4 ≤ j.val → 1 ≤ ℓ j → ∀ {L : ℝ}, 1 ≤ L → L ≤ (j.val + 1 : ℝ) * scale i →
      ∀ {f : Amp}, Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
      X 2 (toEnergy c f) → xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*a) / 4 →
      normAmp (weightAmp (labelWeight 322) f) ≤ j.val + 1 →
      c.mass*a*scale i / 4 ≤ L * normAmp (toEnergy c f)^2 →
      L * normAmp (toEnergy c f)^2 ≤ 2 * (c.mass*a) * scale i →
      NewtonRawStage c a b ℓ j L (scale i) f (C j) →
      NewtonSignedJet completedSectors c L f (newtonGramMiddle d P i)
        (fun y => newtonGramSoftValue (P.words j) y L (scale i)
          (newtonDyadWick d a (fun k => b k) ℓ y L i)) (B j) := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  let b₀ := c.mass^3/230400
  have hb₀ : 0 < b₀ := by unfold b₀; positivity
  let valid (j : ℕ) := 4 ≤ j ∧ 0 < (b j : ℝ) ∧ (b j : ℝ) ≤ (j:ℝ)^18
  have stage (j : ℕ) (h : valid j) := newton_soft_expansion c ha
    (by positivity : (0 : ℝ) < j + 1) hb₀ hC j ((by decide : 3 ≤ 4).trans h.1) h.1
    h.2.1 h.2.2 (C j) (j + 1)
  classical
  let B := fun j => if h : valid j then (stage j h).choose else 1
  refine ⟨B, fun j => ?_, ?_⟩
  · dsimp only [B]
    split
    · rename_i h
      exact (stage j h).choose_spec.1
    · exact le_rfl
  intro σ M d m A P hP hSmall i hi j hj hℓ L hL hLo f hf hw he hY hR hNear hUpper raw
  have h : valid j := ⟨hj, P.lower j j.property, P.upper j j.property⟩
  have paid := (P.onset i hi).choose_spec
  have hr : 1 ≤ scale i := (P.words j).onset_le.trans paid
  have hPos := zero_lt_one.trans_le hr
  let w := fun y => newtonDyadWick d a (fun k => b k) ℓ y L i
  have margin (q : ℝ) (_ : q = 1 ∨ q = 2) : |(w f q).1| ≤ (P.b₀*a^3)/2 :=
    newton_wick_margin_near ha hSmall (fun k => b k) ℓ j hℓ (zero_lt_one.trans_le hL)
      hPos hf he hY hNear hUpper q
  have hRaw : NewtonRawJets c A.profiles (P.start.trans j.property) A.a_pos
      (P.lower j j.property) (P.upper j j.property) (P.widths j j.property)
      (trialOrderedEinsteinTerms c j) hr L f w (C j) := by
    rw [high_trial_inner P]
    exact raw (P.start.trans j.property) ha (P.lower j j.property) (P.upper j j.property)
      (P.widths j j.property) hr
  have test := (stage j h).choose_spec.2
  rw [newtonGramMiddle, trialOrderedGramDyadic, dite_eq_left hi,
    show B j = (stage j h).choose from dite_eq_left h]
  generalize (stage j h).choose = D at test ⊢
  rw [show b₀ = P.b₀ from hP.b₀_eq.symm] at test
  refine test σ A.profiles hr (P.widths j j.property) (trialOrderedEinsteinTerms c j) (P.words j) (hP j) paid hL hLo
    hf hw (amplitude_norm_of_X he).1 hR ?_ w margin hRaw
  linarith only [hUpper, mul_pos (mul_pos hm ha) hPos]

end QG.Scalar.Fields
