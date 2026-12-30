import QG.Scalar.Fields.Probes.Moments.ResponseMomentStone
import QG.Scalar.Fields.Probes.Moments.ResponseCutSuffix

/-! Consume the two reached graph prices on the literal marked suffix. -/

noncomputable section

namespace QG.Scalar.Fields
open ScalarModel QG.Boson Recognition QG.Spectral
open private responseActualMarkLetters from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private response_labLetter_cases response_list_uniform from QG.Scalar.Fields.Probes.Moments.ResponseCutSuffix
open private response_labSuffix from QG.Scalar.Fields.Probes.Moments.ResponseLabInsertion

variable {c : Constants} {x : Realized c}

/-- For a fixed marked experiment, all literal signed kicks have a single
    bound on the simultaneous half-energy and clipped-moment graphs. -/
theorem response_lab_moment_stones (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (s : TestsAtMarks)
    {L : ℝ} (hL : 0 < L) :
    ∃ C ≥ (0 : ℝ), ∀ f, Sum.inr f ∈ s.flatMap (responseActualMarkLetters w L) →
      ∀ u z y : x.H.E,
        Graph ((S.fock c.hbar).energy.power (1 / 2)) (x.J.symm u) z →
        ResponseMomentGraph S 2 (x.J.symm u) y →
        ∃ d, Graph (w.Φ f).operator u d ∧ ‖d‖ ≤ C * (‖z‖ + ‖y‖) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hStone⟩ := response_physical_stone_incoming_moment w a S B hx
  let P (i : ResponseLetter x) (C : ℝ) : Prop :=
    match i with
    | .inl _ => True
    | .inr f => ∀ u z y : x.H.E,
      Graph ((S.fock c.hbar).energy.power (1 / 2)) (x.J.symm u) z →
      ResponseMomentGraph S 2 (x.J.symm u) y →
      ∃ d, Graph (w.Φ f).operator u d ∧ ‖d‖ ≤ C * (‖z‖ + ‖y‖)
  have hMono (i : ResponseLetter x) : Monotone (P i) := by
    intro C D hCD hC
    cases i with
    | inl _ => trivial
    | inr f =>
      intro u z y hz hy
      obtain ⟨d, hd, hn⟩ := hC u z y hz hy
      exact ⟨d, hd, hn.trans (mul_le_mul_of_nonneg_right hCD (by positivity))⟩
  obtain ⟨C, hC, hBound⟩ := response_list_uniform _ P 0 hMono (fun i hi => by
    cases i with
    | inl _ => exact ⟨0, le_rfl, trivial⟩
    | inr f =>
      rcases response_labLetter_cases w L s _ hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨z, sign, h⟩
      · cases h
      · cases h
      · cases h
        let f : Amp := if sign then L • dilate L (amplitude c.hbar z)
          else -(L • dilate L (amplitude c.hbar z))
        have hf (m : ℕ) : Amplitude f ∧ Amplitude (weightAmp (labelWeight m) f) := by
          cases sign with
          | true => exact ⟨(response_scaled_label_weight (c := c) z hL L m).1,
              (response_scaled_label_weight (c := c) z hL L m).2.1⟩
          | false =>
            simpa only [f, Bool.false_eq_true, ite_false, neg_smul] using
              And.intro (response_scaled_label_weight (c := c) z hL (-L) m).1
                (response_scaled_label_weight (c := c) z hL (-L) m).2.1
        let D₁ := C₁ * normAmp (weightAmp (labelWeight 0) f)
        let D₂ := C₂ * normAmp (weightAmp responseContractedWeight f)
        let D := max D₁ D₂
        have hD : 0 ≤ D :=
          (mul_nonneg hC₁.le (Real.sqrt_nonneg _)).trans (le_max_left _ _)
        refine ⟨D, hD, fun u z' y hz hy => ?_⟩
        have hfw := response_contracted_amplitude_valid (hf 0).1 (hf 0).2
        obtain ⟨d, hd, hn⟩ := hStone (hf 0).1 (hf 1).2 (hf 0).2 hfw hz hy
        refine ⟨d, hd, hn.trans ?_⟩
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left D₁ D₂) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right D₁ D₂) (norm_nonneg _)))
  exact ⟨C, hC, fun f hf => hBound (.inr f) hf⟩

/-- The clipped moment and half-energy prices on the actual zero-strength
    suffix, uniformly over all incident finite bands. -/
def ResponseFiniteBandMomentSuffixPrice (w : Field x) (s : TestsAtMarks)
    (S : Sectors x.H) (L C : ℝ) : Prop :=
  ∀ (front rear : List (ResponseLetter x)) (f : Amp),
    responseExperimentLetters w L s = front ++ Sum.inr f :: rear →
    ∀ (n : ℕ) (v y : x.H.E), x.F.energy.P (band freq n) v = v →
    Graph (x.F.energy.power (23 / 15)) v y →
    let u := x.J.symm (responseWordUnitary w 0 rear v)
    ∃ z m, Graph ((S.fock c.hbar).energy.power (1 / 2)) u z ∧ ResponseMomentGraph S 2 u m ∧
      ‖z‖ + ‖m‖ ≤ C * ‖y‖

/-- Reached graph prices give a uniform finite-band Stone estimate on the
    original word and hence its strong fixed-dilation slope. -/
theorem response_finiteBandStone_of_momentSuffix (w : Field x) (s : TestsAtMarks)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) {L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (hSuffix : ResponseFiniteBandMomentSuffixPrice w s S L C) :
    ∃ D ≥ (0 : ℝ), ResponseFiniteBandStoneBounds w s L D ∧
      SlopeAt w s L (fun v => deriv (fun b => quantumResponse w s L b v) 0) := by
  obtain ⟨D₀, hD₀, hStone⟩ := response_lab_moment_stones w a S B hx s hL
  have hBound : ResponseFiniteBandStoneBounds w s L (D₀ * C) := by
    intro front rear f he n v z hv hz
    obtain ⟨front', rear', hLab, _⟩ := response_labSuffix w L s he
    have hf : Sum.inr f ∈ s.flatMap (responseActualMarkLetters w L) := by
      rw [hLab]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨y, m, hy, hm, hn⟩ := hSuffix front rear f he n v z hv hz
    obtain ⟨d, hd, hdn⟩ := hStone f hf _ y m hy hm
    exact ⟨d, hd, hdn.trans ((mul_le_mul_of_nonneg_left hn hD₀).trans_eq (by ring))⟩
  exact ⟨D₀ * C, mul_nonneg hD₀ hC, hBound,
    (responseSlope_of_finiteBandInsertions w s hL (mul_nonneg hD₀ hC) hBound).1⟩

end QG.Scalar.Fields
