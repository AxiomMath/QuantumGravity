import QG.Scalar.Measurements.Area.Modular.AreaAngularLogitGraph
import QG.Scalar.BlackHoles.Records.Outgoing.SolidAngleModes

/-! Angular conjugation in the real scalar, odd and polar harmonic basis. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Records
open scoped ComplexConjugate InnerProductSpace Topology ENNReal

namespace QG.Scalar.Laboratory

/-- All actual angular rows in the original solid-angle measure, with the
scalar, odd and polar indices and the tensor degree restrictions in `ModeIndex`. -/
def areaEnclosureAngularSpan (H : Harmonics) : Submodule ℂ (Lp RealFrameFibre 2 solid) :=
  (Submodule.span ℂ (range (solidModeLp H))).topologicalClosure

private instance (H : Harmonics) : CompleteSpace (areaEnclosureAngularSpan H) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private def angularRow (H : Harmonics) (i : ModeIndex) : areaEnclosureAngularSpan H :=
  ⟨solidModeLp H i, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self i))⟩

private theorem angularRows_orthonormal (H : Harmonics) : Orthonormal ℂ (angularRow H) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  exact (orthonormal_iff_ite.mp (solidModeLp_orthonormal H)) i j

private theorem angularRows_dense (H : Harmonics) :
    ⊤ ≤ (Submodule.span ℂ (range (angularRow H))).topologicalClosure := by
  intro v _
  let S := Submodule.span ℂ (range (angularRow H))
  let A := areaEnclosureAngularSpan H
  change v ∈ closure (S : Set A)
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  change (v : Lp RealFrameFibre 2 solid) ∈ closure (↑(S.map A.subtype) : Set (Lp RealFrameFibre 2 solid))
  have hmap : S.map A.subtype = Submodule.span ℂ (range (solidModeLp H)) := by
    rw [Submodule.map_span, ← range_comp]
    rfl
  rw [hmap]
  exact v.property

/-- The complete basis of the closed physical angular row span. -/
def areaEnclosureAngularBasis (H : Harmonics) : HilbertBasis ModeIndex ℂ (areaEnclosureAngularSpan H) :=
  HilbertBasis.mk (angularRows_orthonormal H) (angularRows_dense H)

theorem areaEnclosureAngularBasis_row (H : Harmonics) (i : ModeIndex) :
    (areaEnclosureAngularBasis H i : Lp RealFrameFibre 2 solid) = solidModeLp H i := by
  unfold areaEnclosureAngularBasis
  rw [HilbertBasis.coe_mk]
  rfl

/-- Ordinary angular conjugation transported from the coefficient space
using the original physical angular rows. -/
def areaEnclosureAngularConj (H : Harmonics) :
    areaEnclosureAngularSpan H ≃ₛₗᵢ[starRingEnd ℂ] areaEnclosureAngularSpan H :=
  let b := areaEnclosureAngularBasis H
  b.repr.trans ((areaAngularConj ModeIndex).trans b.repr.symm)

theorem areaEnclosureAngularConj_coordinate (H : Harmonics)
    (v : areaEnclosureAngularSpan H) (i : ModeIndex) :
    (areaEnclosureAngularBasis H).repr (areaEnclosureAngularConj H v) i =
      conj ((areaEnclosureAngularBasis H).repr v i) := by
  let b := areaEnclosureAngularBasis H
  change b.repr (b.repr.symm (areaAngularConj ModeIndex (b.repr v))) i = conj (b.repr v i)
  rw [b.repr.apply_symm_apply, areaAngularConj_apply]

theorem areaEnclosureAngularConj_involutive (H : Harmonics) :
    Function.Involutive (areaEnclosureAngularConj H) := by
  intro v
  apply (areaEnclosureAngularBasis H).repr.injective
  apply lp.ext
  funext i
  rw [areaEnclosureAngularConj_coordinate, areaEnclosureAngularConj_coordinate, starRingEnd_self_apply]

/-- Each physical angular row is fixed by ordinary conjugation. -/
theorem areaEnclosureAngularConj_basis (H : Harmonics) (i : ModeIndex) :
    areaEnclosureAngularConj H (areaEnclosureAngularBasis H i) = areaEnclosureAngularBasis H i := by
  classical
  let b := areaEnclosureAngularBasis H
  apply b.repr.injective
  apply lp.ext
  funext j
  rw [areaEnclosureAngularConj_coordinate, b.repr_self]
  by_cases h : j = i
  · subst j
    rw [lp.single_apply_self]
    exact map_one (starRingEnd ℂ)
  · rw [lp.single_apply_ne _ _ _ h]
    exact map_zero (starRingEnd ℂ)

/-- The real-linear isometry used when conjugating Bochner Fourier profiles. -/
def areaEnclosureAngularConjReal (H : Harmonics) :
    areaEnclosureAngularSpan H →ₗᵢ[ℝ] areaEnclosureAngularSpan H where
  toFun := areaEnclosureAngularConj H
  map_add' := map_add (areaEnclosureAngularConj H)
  map_smul' r v := by
    change areaEnclosureAngularConj H ((r : ℂ) • v) = (r : ℂ) • areaEnclosureAngularConj H v
    rw [(areaEnclosureAngularConj H).map_smulₛₗ, Complex.conj_ofReal]
  norm_map' := (areaEnclosureAngularConj H).norm_map

theorem areaEnclosureAngularConjReal_complex_smul (H : Harmonics) (z : ℂ)
    (v : areaEnclosureAngularSpan H) :
    areaEnclosureAngularConjReal H (z • v) = conj z • areaEnclosureAngularConjReal H v :=
  (areaEnclosureAngularConj H).map_smulₛₗ z v

end QG.Scalar.Laboratory
