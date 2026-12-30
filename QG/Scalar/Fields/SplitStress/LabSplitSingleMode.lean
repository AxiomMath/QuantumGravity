import QG.Scalar.Fields.SplitStress.LabSplitFubini
import QG.Scalar.Fields.SplitStress.LabSplitPhases
import QG.Scalar.Fields.SplitStress.LabSplitSingleLimit
import QG.Scalar.Fields.SplitStress.LabSplitWickModePrice
import QG.Scalar.Fields.SplitStress.LabSplitWickPhase

/-! The linear contraction of one of the two open Wick slots.
The second spin of the pair is tested by the physical linear leg. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal
open private legConj_norm legConj_continuous from QG.Scalar.Fields.SplitStress.LabSplitFubini
open private normalization_pos from QG.Scalar.Fields.SplitStress.LabSplitPhases

set_option autoImplicit false

/-- Contract the second leg with its opposite orientation. The first
leg retains its momentum, spin and creation or annihilation flag. -/
def labSplitSingleMode (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (h : Mat3)
    (i j : Index) (s : Spins 3) (e b : Bool) (g : Space3 → ℂ) (p : MomentumPair) : ℂ :=
  labSplitWickMode c K h j s g e b p *
    labSplitLegConj (!b) (labSplitY c h i p.2 (s 2) * g p.2)

/-- The open coefficient before the common time-space average. -/
def labSplitSingleOpen (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (h : Mat3)
    (i j : Index) (s : Spins 3) (e b : Bool) (g : Space3 → ℂ) (k : Space3) : ℂ :=
  ∫ l, labSplitSingleMode c K h i j s e b g (k, l)

/-- Pointwise convergence on the remaining leg, with constants independent
of the smoothing, the strip, the signs and the two axes. -/
theorem labSplitSingleOpen_limit {c : Constants} {cut : ShearCut}
    {K : Shell 3 → Spins 3 → ℂ} {C : ℝ} (hC : 0 < C)
    (hK : ∀ s, Measurable fun k => K k s)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0) :
    ∃ A ≥ (0 : ℝ), ∀ (R : Smoothing) (h : Mat3), h.PosDef →
      (∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16) →
      ∀ (i j : Index) (s : Spins 3) (e b : Bool),
        let F := labSplitSingleOpen c K h i j s e b
        (∀ n, Measurable (F (labSplitProbeProfile R n))) ∧
        (∀ k, Tendsto (fun n => F (labSplitProbeProfile R n) k) atTop
          (𝓝 (F (fun _ => (labSplitFourierNormalization : ℂ)) k))) ∧
        (∀ n k, ‖F (labSplitProbeProfile R n) k‖ ≤ A * ‖k‖ ^ (5 / 2 : ℝ) ∧
          (2 < ‖k‖ → F (labSplitProbeProfile R n) k = 0)) ∧
        (∀ n k, Integrable (fun l => labSplitSingleMode c K h i j s e b
          (labSplitProbeProfile R n) (k, l)) volume) := by
  obtain ⟨D, hD, hMode⟩ := labSplitWickMode_price (c := c) hC hlog hzero
  obtain ⟨B, hB, hY⟩ := labSplitY_norm_le c
  obtain ⟨P, hP, hLimit⟩ := labSplitSingleLimit
  let A := D * B * labSplitFourierNormalization
  have hN := normalization_pos
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨P * A, mul_nonneg hP hA, ?_⟩
  intro R h hh hClose i j s e b F
  let mode := labSplitSingleMode c K h i j s e b
  let g := labSplitProbeProfile R
  have hg (n : ℕ) (k : Space3) : ‖g n k‖ ≤ labSplitFourierNormalization :=
    labSplitFourierProfile_norm_le R _
  refine hLimit hA (F := fun n => mode (g n))
    (G := mode (fun _ => (labSplitFourierNormalization : ℂ))) ?_ ?_ ?_
  · intro n
    have hProfile := labSplitProbeProfile_measurable R n
    exact (labSplitWickMode_measurable c K h j s _ e b (hK s) hProfile).mul
      ((legConj_continuous (!b)).measurable.comp
        (((labSplitY_measurable c h i (s 2)).mul hProfile).comp measurable_snd))
  · intro p
    exact (labSplitWickMode_tendsto c K h j s R e b p).mul
      (((legConj_continuous (!b)).tendsto _).comp
        ((labSplitFourierProfile_tendsto R p.2).const_mul (labSplitY c h i p.2 (s 2))))
  · intro n k l hz
    have hm : labSplitWickMode c K h j s (g n) e b (k, l) ≠ 0 :=
      left_ne_zero_of_mul hz
    obtain ⟨_, hk, hl, hPrice⟩ := (hMode h hh hClose j s (g n) (hg n) e b k l hm).1
    refine ⟨hk, hl, ?_⟩
    change ‖labSplitSingleMode c K h i j s e b (g n) (k, l)‖ ≤ _
    rw [labSplitSingleMode, norm_mul, legConj_norm, norm_mul]
    refine (mul_le_mul hPrice (mul_le_mul (hY h hh hClose i l (s 2)) (hg n l)
      (norm_nonneg _) (by positivity)) (by positivity) ((norm_nonneg _).trans hPrice)).trans_eq ?_
    unfold A
    ring

end QG.Scalar.Fields
