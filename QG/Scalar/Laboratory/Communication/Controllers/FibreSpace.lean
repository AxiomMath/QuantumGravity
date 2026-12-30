import QG.Scalar.Measurements.Laboratory.LabelAction
import QG.Scalar.Laboratory.Communication.Controllers.FibreGenerators
import QG.Scalar.Laboratory.Communication.Apertures.IncidentPairing
import QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalPolynomialSpan

/-! `sp:III:installation`. At each exhaustion degree first apply the forty-shell selector
to the physical polynomial space. Spatial translates of this finite space generate the
source subspace at that degree. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Scattering.AnnularFrame

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j : ℕ} (D : Labels x j) (n : ℕ)

theorem selector_projection : IsStarProjection D.U :=
  ⟨ContinuousLinearMap.ext (labels_idempotent D),
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (QG.Scalar.Laboratory.labels_selection_symmetric D)⟩

/-- Only finitely many generators are needed before spatial translation. -/
def selectedPolynomials : Submodule ℂ x.H.E :=
  (physicalPolynomialSpan x n).map D.U.toLinearMap

def fibreSpace : Submodule ℂ x.H.E :=
  translatedSpan x (selectedPolynomials D n)

private instance fibreSpace_closed : IsClosed (fibreSpace D n : Set x.H.E) :=
  Submodule.isClosed_topologicalClosure _

def fibreProjection : Op x.H := (fibreSpace D n).starProjection

theorem fibreProjection_isProjection : IsStarProjection (fibreProjection D n) :=
  isStarProjection_starProjection (U := fibreSpace D n)

theorem fibreProjection_finite : finiteFibres x (fibreProjection D n) := by
  let := physicalPolynomialSpan_finite x n
  let : FiniteDimensional ℂ (selectedPolynomials D n) := by
    unfold selectedPolynomials
    infer_instance
  exact finiteFibres_of_translatedSpan x (selectedPolynomials D n) _
    (fibreSpace D n).starProjection_apply_mem

theorem shifted_polynomial_mem (a : Space3) (v : x.H.E) (hv : v ∈ physicalPolynomialSpan x n) :
    shiftOrigin x 1 a (D.U v) ∈ fibreSpace D n :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, D.U v, ⟨v, hv, rfl⟩, rfl⟩)

theorem fibreProjection_selected :
    D.U * fibreProjection D n = fibreProjection D n ∧
    fibreProjection D n * D.U = fibreProjection D n := by
  have h : fibreSpace D n ≤ (D.U - 1).ker := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, _, ⟨v, _, rfl⟩, rfl⟩
      change D.U (shiftOrigin x 1 a (D.U v)) - shiftOrigin x 1 a (D.U v) = 0
      rw [selector_shift, labels_idempotent, sub_self]
    · exact ContinuousLinearMap.isClosed_ker _
  have hLeft : D.U * fibreProjection D n = fibreProjection D n := by
    apply ContinuousLinearMap.ext
    intro v
    exact sub_eq_zero.mp (h ((fibreSpace D n).starProjection_apply_mem v))
  refine ⟨hLeft, ?_⟩
  simpa only [star_mul, (selector_projection D).2.star_eq, (fibreProjection_isProjection D n).2.star_eq]
    using congrArg star hLeft

/-- Semilinear covariance of translates suffices for invariance of the entire
fibre span, including the antiunitary symmetry. -/
theorem fibreSpace_preserves {σ : ℂ →+* ℂ} (T : x.H.E →ₛₗ[σ] x.H.E)
    (hcont : Continuous T)
    (h : ∀ (a : Space3) (v : x.H.E), v ∈ physicalPolynomialSpan x n →
      T (shiftOrigin x 1 a (D.U v)) ∈ fibreSpace D n) :
    ∀ v ∈ fibreSpace D n, T v ∈ fibreSpace D n := by
  have hT : fibreSpace D n ≤ (fibreSpace D n).comap T := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, _, ⟨v, hv, rfl⟩, rfl⟩
      exact h a v hv
    · exact (fibreSpace_closed D n).preimage hcont
  exact fun _ hv => hT hv

end QG.Scalar.Measurements.Laboratory
