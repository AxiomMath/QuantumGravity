import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSignedPhaseSector
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorPhase

/-! A signed phase attached to one changed group of the measured row. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel
open private trialProductMomentum from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorConservation

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S)
variable {s : ℕ} {v : S → Shell s} (hv : Measurable v)
variable (p : SignedPhasePartition s) (g : Finset (Fin s)) (negative : Bool) (t : ℝ)

include hv in
private theorem changedGroupPhase_measurable :
    Measurable (fun z : S × Space3 =>
      -(t / c.hbar) * signedPhaseChangedEnergy c p g negative (v z.1,z.2)) :=
  ((signedPhaseChangedEnergy_measurable c p g negative).comp
    ((hv.comp measurable_fst).prodMk measurable_snd)).const_mul _

/-- Multiply each coefficient by the phase attaching all changed labels to
the distinguished group. The spectators may already carry spin or count
labels, which enter through their measure and their momenta `v`. -/
def signedPhaseChangedRowMultiplier (j : ℕ) :
    Lp ℂ 2 (τ.prod (volume : Measure (Shell j))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (τ.prod (volume : Measure (Shell j))) :=
  trialSpectatorPhase c τ (changedGroupPhase_measurable c hv p g negative t) j

theorem signedPhaseChangedRowMultiplier_ae {j : ℕ} (hj : 0 < j)
    (u : Lp ℂ 2 (τ.prod (volume : Measure (Shell j)))) :
    (signedPhaseChangedRowMultiplier c τ hv p g negative t j u : S × Shell j → ℂ)
      =ᵐ[τ.prod volume] fun z =>
        signedPhaseFactor c (signedPhaseAttachChanged p g negative j) t (Fin.append (v z.1) z.2) *
          u z := by
  unfold signedPhaseChangedRowMultiplier trialSpectatorPhase
  refine (trialPhaseIsometry_ae _ _ _).trans (Eventually.of_forall fun z => ?_)
  exact congrArg (fun a => a * u z)
    (signedPhaseFactor_attachChanged c hj p g negative t (v z.1) z.2).symm

section Row

variable [SFinite τ] {m n : ℕ} {R C : ℝ} {E : S → ℝ}
variable {K : Shell (m+1) × Shell ((n+1)+1) → ℂ}
variable (hE : Measurable E) (hR : 0 ≤ R) (hmK : Measurable K) (hC : ∀ z, ‖K z‖ ≤ C)
variable (hK : ∀ {z}, K z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

local notation "Pᵢ" => signedPhaseChangedRowMultiplier c τ hv p g negative t ((n+1)+1)
local notation "Pₒ" => signedPhaseChangedRowMultiplier c τ hv p g negative t (m+1)
local notation "row" => spatialTrialSpectatorRow c τ hE hR hmK hC hK

/-- The zero-time measured Wick row and its full Hilbert adjoint carry the
same signed group to the changed occupation, while conserving its total. -/
theorem spatialTrialSpectatorRow_signedPhase :
    (row 0).comp (Pᵢ : _ →L[ℂ] _) = (Pₒ : _ →L[ℂ] _).comp (row 0) ∧
    (row 0).adjoint.comp (Pₒ : _ →L[ℂ] _) = (Pᵢ : _ →L[ℂ] _).comp (row 0).adjoint :=
  ⟨spatialTrialSpectatorRow_phase c τ hE hR hmK hC hK
      (changedGroupPhase_measurable c hv p g negative t) 0,
    spatialTrialSpectatorRow_adjoint_phase c τ hE hR hmK hC hK
      (changedGroupPhase_measurable c hv p g negative t) 0⟩

end Row

end QG.Scalar.Scattering
