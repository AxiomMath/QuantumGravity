import QG.Scalar.Dynamics.Einstein.MarkedWords.MixedReturns
import QG.Scalar.Dynamics.Einstein.MarkedWords.UpperMixed

/-! From upper return estimates on reached columns to full mixed returns. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Canonical QG.Scalar.Scattering
open private responseActualMarkLetters from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private ResponseCutMixedBound.mono from QG.Scalar.Fields.Probes.Moments.ResponseRegisteredSlopeWord

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The mixed return contract with the lower radial pair omitted from each
outer signed wait on the two reached columns. -/
def ResponseUpperReturns (w : Field x) (S : Sectors x.H) (s : TestsAtMarks)
    {p : Packets x} {collision : CollisionData} {f : Factors x}
    (R : RadialProduct.Data p collision f) (δ : ℝ) : Prop :=
  ∀ T ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ L : ℝ, 1 ≤ L →
    ∀ v ∈ responseFiniteBands x.F.energy, (∀ᵐ r ∂x.F.energy.law v, L^δ ≤ r) →
    ∀ y, Graph (x.F.energy.power (46/15)) v y →
      let letters := s.flatMap (responseActualMarkLetters w L)
      let M := K * L^(23/15 : ℝ) * ‖y‖
      let wait (t : ℝ) (u : x.H.E) := x.J (response_wait_without_lower R t (x.J.symm u))
      ∀ (front rear : List (ResponseLetter x)) (g : Amp),
        letters = front ++ Sum.inr g :: rear → ∀ z,
        Graph (w.Φ g).operator (responseWordUnitary w 0 rear v) z →
        (∀ t : ℝ, |t| ≤ T * L → ResponseCutMixedBound x S (wait t z) M) ∧
          (∀ (pre suffix : List (ResponseLetter x)) (U : Unitary x.H x.H),
            front = pre ++ Sum.inl U :: suffix →
            (∃ b ∈ s.map Prod.snd, U = w.W (responseProbe L (amplitude c.hbar b))) →
            ∀ t : ℝ, |t| ≤ T * L → ResponseCutMixedBound x S
              (wait t (U (responseWordUnitary w 0 suffix z) -
                responseWordUnitary w 0 suffix z)) M)

/-- The upper return controls the entering Hilbert norm of each reached
column, so restoring the lower factors only changes the uniform constant. -/
theorem response_mixed_of_upper (w : Field x) (S : Sectors x.H) (s : TestsAtMarks)
    {p : Packets x} {collision : CollisionData} {f : Factors x}
    (h : Assigned x f) (hF : x.F = S.fock c.hbar) (R : RadialProduct.Data p collision f)
    (hEnd : R.EndGraphBounds false) {δ : ℝ} (hUpper : ResponseUpperReturns w S s R δ) :
    ResponseMixedReturns w S s δ := by
  obtain ⟨C, hC, hFull⟩ := response_upper_wait_mixed S hF h R hEnd
  intro T hT
  obtain ⟨K, hK, hReturn⟩ := hUpper T hT
  refine ⟨(1 + C) * K, by positivity, ?_⟩
  intro L hL v hv hSupport y hy letters M front rear g hSplit z hz
  let P := K * L^(23/15 : ℝ) * ‖y‖
  have hLift (t : ℝ) (u : x.H.E)
      (hu : ResponseCutMixedBound x S (x.J (response_wait_without_lower R t (x.J.symm u))) P) :
      ResponseCutMixedBound x S (x.wait t u) M := by
    have hNorm : ‖u‖ ≤ P := by
      simpa only [LinearIsometryEquiv.norm_map] using ResponseCutMixedBound.norm_le hu
    refine ResponseCutMixedBound.mono (hFull t u hu) ?_
    calc
      _ ≤ P + C * P := add_le_add le_rfl (mul_le_mul_of_nonneg_left hNorm hC)
      _ = M := by dsimp only [P, M]; ring
  obtain ⟨hGen, hInc⟩ := hReturn L hL v hv hSupport y hy front rear g hSplit z hz
  refine ⟨fun t ht => hLift t z (hGen t ht), ?_⟩
  intro pre suffix U hFront hProbe t ht
  exact hLift t _ (hInc pre suffix U hFront hProbe t ht)

end QG.Scalar.Fields
