import QG.ScalarModel.LabEnclosures
import QG.Scalar.Fields.Energy.Traces.RegularCoherentProjection
import QG.Scalar.Measurements.NullFaces.Operators.FacePrefixOccupation

/-! The finite-aperture projection on the original Fock space. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson QG.Scalar.Geometry.DifferenceProof
open private modeProject_valid modeProject_pair from QG.Scalar.Fields.Energy.Traces.RegularCoherentProjection

variable {c : Constants} (x : Realized c) (P : DS.Modes)

private theorem aperture_project_idem (f : Amp) : P.project (P.project f) = P.project f := by
  change (∑ i, pairAmp (P.b i) (P.project f) • P.b i) = _
  simp only [modeProject_pair]
  rfl

private theorem aperture_project_pair (u f : Amp) (hf : Amplitude f) :
    pairAmp (P.project u) f = pairAmp (P.project u) (P.project f) := by
  calc
    _ = ∑ i, conj (pairAmp (P.b i) u) * pairAmp (P.b i) f := by
      rw [DS.Modes.project, pairSumLeft _ (fun i _ => amplitude_smul _ (P.valid i)) hf]
      simp_rw [pair_smul_left]
    _ = _ := by
      rw [DS.Modes.project, pairSumLeft _ (fun i _ => amplitude_smul _ (P.valid i))
        (modeProject_valid P f)]
      simp_rw [pair_smul_left, modeProject_pair]

private def apertureSpan : Submodule ℂ x.H.E :=
  Submodule.span ℂ (x.F.expVec '' {f : Amp | Amplitude f ∧ P.project f = f})

/-- Orthogonal projection onto the coherent Fock space of precisely the
aperture modes, with vacuum on their complement. -/
def labApertureProjection : Op x.H :=
  (apertureSpan x P).topologicalClosure.starProjection

/-- The original exponential vectors project by the original measured
finite one-particle sum. This fixes the operator, including the vacuum
on the complementary modes. -/
theorem labApertureProjection_expVec {f : Amp} (hf : Amplitude f) :
    labApertureProjection x P (x.F.expVec f) = x.F.expVec (P.project f) := by
  unfold labApertureProjection
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨P.project f, ⟨modeProject_valid P f, aperture_project_idem P f⟩, rfl⟩)
  · rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction (p := fun v _ =>
      ⟪v, x.F.expVec f - x.F.expVec (P.project f)⟫_ℂ = 0)
      ?_ (by simp) (by intro _ _ _ _ h₁ h₂; rw [inner_add_left, h₁, h₂, add_zero])
      (by intro _ _ _ h; rw [inner_smul_left, h, mul_zero]) hv
    rintro _ ⟨u, ⟨hu, he⟩, rfl⟩
    have hp := aperture_project_pair P u f hf
    rw [he] at hp
    rw [inner_sub_right, faceFock_exp_pair x.F hu hf, faceFock_exp_pair x.F hu (modeProject_valid P f), hp, sub_self]

/-- This is the exact aperture clause on the original ordinary Fock space. -/
theorem labApertureProjection_partialFock : partialFock x P.b (labApertureProjection x P) := by
  refine ⟨isSelfAdjoint_starProjection _, ?_, fun g hg => labApertureProjection_expVec x P hg⟩
  exact Submodule.isIdempotentElem_starProjection _

end QG.Scalar.Laboratory
