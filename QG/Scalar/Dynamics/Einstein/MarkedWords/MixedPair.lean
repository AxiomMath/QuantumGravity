import QG.Scalar.Dynamics.Einstein.MarkedWords.SharpKick
import QG.Scalar.Dynamics.Einstein.Fluctuations.HighTaylor
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInsertion
import QG.Scalar.Fields.Probes.Moments.ResponseGraphCore
import QG.Scalar.Fields.Probes.Moments.ResponseRegisteredSlopeWord

/-! Second and mixed generator columns from the reached half-energy and clipped moment. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private midKickLabels mid_letter_cases from QG.Scalar.Dynamics.Einstein.Rotations.MiddleInsertion
open private responseActualMarkLetters from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private response_list_uniform from QG.Scalar.Fields.Probes.Moments.ResponseCutSuffix
open private responseWordInsertionBound_of_suffixes from QG.Scalar.Fields.Probes.Moments.ResponseGraphCore

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem response_sharp_kick_of_mixed (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (s : TestsAtMarks) :
    ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L →
      ∀ g : Amp, Sum.inr g ∈ s.flatMap (responseActualMarkLetters w L) →
      ∀ {u : x.H.E} {M : ℝ}, ResponseCutMixedBound x S u M →
      ∃ d, Graph (w.Φ g).operator u d ∧ ‖d‖ ≤ C * L^(23/15 : ℝ) * M := by
  let P (b : Label) (C : ℝ) : Prop := ∀ {L : ℝ}, 1 ≤ L → ∀ t : ℝ, |t| = L →
    ∀ {u u₁ u₂ : x.H.E}, Graph ((S.fock c.hbar).energy.power (1/2)) (x.J.symm u) u₁ →
    ResponseMomentGraph S 2 (x.J.symm u) u₂ →
    ∃ d, Graph (w.Φ (t • dilate L (amplitude c.hbar b))).operator u d ∧
      ‖d‖ ≤ C * (L^(3/2 : ℝ) * ‖u₁‖ + L^(23/15 : ℝ) * ‖u₂‖)
  have hMono (b : Label) : Monotone (P b) := by
    intro C D hCD hC L hL t ht u u₁ u₂ h₁ h₂
    obtain ⟨d, hd, hdN⟩ := hC hL t ht h₁ h₂
    have hL₀ : 0 ≤ L := zero_le_one.trans hL
    exact ⟨d, hd, hdN.trans (mul_le_mul_of_nonneg_right hCD (by positivity))⟩
  obtain ⟨C, hC, hKick⟩ := response_list_uniform (midKickLabels s) P 1 hMono
    (fun b _ => response_sharp_kick w a S B hx b)
  refine ⟨C, hC, fun {L} hL g hg {u M} hu => ?_⟩
  rcases mid_letter_cases w L s _ hg with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨b, hb, t, ht, he⟩
  · cases he
  · cases he
  · have hL₀ : 0 ≤ L := zero_le_one.trans hL
    have htL := ht.trans (abs_of_nonneg hL₀)
    cases he
    obtain ⟨u₁, u₂, h₁, h₂, hN⟩ := hu
    obtain ⟨d, hd, hdN⟩ := hKick b hb hL t htL h₁ h₂
    have hPow : L^(3/2 : ℝ) ≤ L^(23/15 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    have hMix : L^(3/2 : ℝ) * ‖u₁‖ + L^(23/15 : ℝ) * ‖u₂‖ ≤ L^(23/15 : ℝ) * M := by
      exact (add_le_add (mul_le_mul_of_nonneg_right hPow (norm_nonneg u₁)) le_rfl).trans
        (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hN (Real.rpow_nonneg hL₀ _))
    exact ⟨d, hd, hdN.trans ((mul_le_mul_of_nonneg_left hMix (zero_le_one.trans hC)).trans_eq
      (mul_assoc _ _ _).symm)⟩

/-- The true first generator column at each split, together with its
half-energy and clipped-moment prices at the second and mixed inputs,
gives one pair price for the literal word. -/
theorem response_pair_of_mixed (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (_hF : x.F = S.fock c.hbar)
    (s : TestsAtMarks) :
    ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ (v : x.H.E) {M : ℝ},
      let letters := s.flatMap (responseActualMarkLetters w L)
      (∀ (front rear : List (ResponseLetter x)) (g : Amp),
        letters = front ++ Sum.inr g :: rear →
        ∃ z, Graph (w.Φ g).operator (responseWordUnitary w 0 rear v) z) →
      (∀ (front rear : List (ResponseLetter x)) (g : Amp),
        letters = front ++ Sum.inr g :: rear → ∀ z,
        Graph (w.Φ g).operator (responseWordUnitary w 0 rear v) z →
        ResponseCutMixedBound x S z M ∧
          ∀ (pre suffix : List (ResponseLetter x)) (f : Amp),
            front = pre ++ Sum.inr f :: suffix →
            ResponseCutMixedBound x S (responseWordUnitary w 0 suffix z) M) →
      ResponsePairPrice w v (C * L^(23/15 : ℝ) * M) letters := by
  obtain ⟨C, hC, hKick⟩ := response_sharp_kick_of_mixed w a S B hx s
  refine ⟨C, hC, ?_⟩
  intro L hL v M letters hFirst hMixed front rear g hSplit
  have hg : Sum.inr g ∈ letters := by
    rw [hSplit]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨z, hz⟩ := hFirst front rear g hSplit
  obtain ⟨hzMix, hFront⟩ := hMixed front rear g hSplit z hz
  obtain ⟨d, hd, hdN⟩ := hKick hL g hg hzMix
  refine ⟨z, d, hz, hd, hdN, responseWordInsertionBound_of_suffixes w z front ?_⟩
  intro pre suffix f he
  have hf : Sum.inr f ∈ letters := by
    rw [hSplit, he]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  exact hKick hL f hf (hFront pre suffix f he)

end QG.Scalar.Fields
