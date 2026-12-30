import QG.Scalar.Integration.Shapes.RegisteredShapePlacement
import QG.Scalar.Integration.Emission.RegisteredPolygonActions

/-! The same-key reflected Gram of the forward raw slots on the original
polygon measure. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.RawCopies

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical Canonical.PolygonView
open Canonical.BH.IdleLaw (polygonMeasure)
open Canonical.EmissionSpace (Residual Placed signed)
open QG.Scalar.Microscopic.PhysicalPolygonPackedNorm (branchSet)
open QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen (ScalarClockBand)
open QG.Scalar.Microscopic.PhysicalPolygonResidualSupport (Windows)
open QG.Scalar.Microscopic.PhysicalAdmittedColours (elementary slot_mate_orthogonal)
open private elementary_mem_generators placed_unique from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColours
open private integral_eq_of_fixed_shape from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonCopyGram
open private mateResidual residual_mate from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedSymmetries
open private placed_mate from QG.Scalar.Integration.Emission.RegisteredPolygonActions
open private closure_span_pairing_left from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

variable {c : Constants} {x : Realized c} {IZ : Iso x.H x.H} {C₀ : ℝ} {N : ℕ}
    (D : RawCopies x IZ C₀ N) (q : D.Key)

/-- Forward elementary placements on the original chart and packed slots. -/
def forward : Set x.H.E :=
  {v | ∃ F, Residual x QG.Scalar.Binding.radiusCalibration (D.s q) (D.μ q) (D.initial q) (D.mesh q).partner
    (D.τ q) (D.C q) F ∧
      ∃ z e j, Placed x (D.chart q) (signed (D.shapes q) (D.mesh q) z e j false) F v}

/-- Every forward elementary placement is a generator at depth zero. -/
theorem forward_subset : D.forward q ⊆ (D.copies q).generators 0 := by
  rintro v ⟨F, hF, z, e, j, hv⟩
  apply elementary_mem_generators (D.copies q) 0
  refine ⟨F, hF, z, (e, j), false, ?_⟩
  rwa [(D.copies q).original]

private theorem forward_pair
    (hw : Windows (D.s q) (D.C q)) (band : ScalarClockBand (D.chart q))
    (keys : ∀ j, MemLp ((D.packed q).key j) 2 volume ∧
      ∀ᵐ ζ ∂(volume : Measure ℝ), ζ ∉ Icc (reserve (D.s q) / 2) (2 * reserve (D.s q)) →
        (D.packed q).key j ζ = 0)
    {u v : x.H.E} (hu : u ∈ D.forward q) (hv : v ∈ D.forward q) :
    ⟪u, x.θ.boundary.symmetry.mate v⟫_ℂ = 0 := by
  obtain ⟨F, hF, z, e, j, hu⟩ := hu
  obtain ⟨G, hG, z', e', j', hv⟩ := hv
  let : IsProbabilityMeasure (D.μ q) := (D.uniform q).1
  have geometry :
      (∀ odd j, AEMeasurable (fun a : Row => (D.chart q).pole a.shape j)
        ((rows (D.μ q) odd).restrict ((D.chart q).domain odd))) ∧
      (∀ z odd, MeasurableSet (branchSet (D.chart q) z odd)) := by
    obtain ⟨ι, countable, P, i, window, eq⟩ := D.physical q
    rw [eq]
    exact ⟨fun _ j => (QG.Scalar.Microscopic.PhysicalPolygonCarrier.pole_measurable P i window (D.uniform q) j).aemeasurable,
      QG.Scalar.Microscopic.PhysicalPolygonCarrier.branchSet_measurable P i window (D.uniform q)⟩
  obtain ⟨pole, sets⟩ := geometry
  let C := D.ordered q
  have hm := placed_mate C.jacobianMeasurable hv
  obtain ⟨u', U, hU, cU, hu'⟩ := ShapeGrid.exists_placed (D.mesh q) hw (D.uniform q)
    pole sets C.jacobianMeasurable (D.readsTT q) band (D.shapes q) z e j false
    (keys j).1 (keys j).2 F hF
  obtain ⟨v', V, hV, cV, hv'⟩ := ShapeGrid.exists_placed (D.mesh q) hw (D.uniform q)
    pole sets C.jacobianMeasurable (D.readsTT q) band (D.shapes q) z' e' j' true
    (keys j').1 (keys j').2 (mateResidual G) (residual_mate hG)
  change ⟪u, mate x v⟫_ℂ = 0
  rw [placed_unique C hu hu', placed_unique C hm hv',
    ShapeGrid.column_inner x (D.chart q) C.jacobianMeasurable pole cU cV]
  let integrand (a : QG.Scalar.Microscopic.PhysicalPolygonRead.Base) :=
    ⟪signed (D.shapes q) (D.mesh q) z e j false a.2.2.1 a.2.2.2 • F (a.1, a.2.1),
      signed (D.shapes q) (D.mesh q) z' e' j' true a.2.2.1 a.2.2.2 • mateResidual G (a.1, a.2.1)⟫_ℂ
  have hEq : (fun a => ⟪U a, V a⟫_ℂ) =ᵐ[polygonMeasure (D.μ q)] integrand := by
    filter_upwards [hU, hV] with a h₁ h₂
    exact congrArg₂ (inner ℂ) h₁ h₂
  rw [L2.inner_def, integral_congr_ae hEq]
  have hh := (L2.integrable_inner (𝕜 := ℂ) U V).congr hEq
  have hzero : Integrable (fun _ : QG.Scalar.Microscopic.PhysicalPolygonRead.Base => (0 : ℂ)) (polygonMeasure (D.μ q)) :=
    integrable_zero _ _ _
  refine (integral_eq_of_fixed_shape hh hzero ?_).trans (integral_zero _ _)
  intro g k ζ
  simp only [integrand, inner_smul_left, inner_smul_right, ← mul_assoc, integral_mul_const]
  have hshape := (slot_mate_orthogonal (D.shapes q) (D.mesh q) z z' e e' j j' ζ ζ).2
  change (∫ y, conj (EmissionRadial.slotWave (D.shapes q) (D.mesh q) z e j ζ y) *
    (D.chart q).timeReverse (EmissionRadial.slotWave (D.shapes q) (D.mesh q) z' e' j' ζ) y) = 0 at hshape
  have hphase : (∫ y, signed (D.shapes q) (D.mesh q) z' e' j' true ζ y *
      conj (signed (D.shapes q) (D.mesh q) z e j false ζ y)) = 0 :=
    (integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)).trans hshape
  rw [hphase, zero_mul, integral_zero]

/-- The closed forward span is orthogonal to its physical mate. -/
theorem forward_apart
    (hw : Windows (D.s q) (D.C q)) (band : ScalarClockBand (D.chart q))
    (keys : ∀ j, MemLp ((D.packed q).key j) 2 volume ∧
      ∀ᵐ ζ ∂(volume : Measure ℝ), ζ ∉ Icc (reserve (D.s q) / 2) (2 * reserve (D.s q)) →
        (D.packed q).key j ζ = 0)
    {u v : x.H.E}
    (hu : u ∈ closure (Submodule.span ℂ (D.forward q) : Set x.H.E))
    (hv : v ∈ closure (Submodule.span ℂ (D.forward q) : Set x.H.E)) :
    ⟪u, x.θ.boundary.symmetry.mate v⟫_ℂ = 0 := by
  let T := x.θ.boundary.symmetry
  have swap (a b : x.H.E) : ⟪a, T.mate b⟫_ℂ = ⟪b, T.mate a⟫_ℂ := by
    simpa only [T.involutive a, inner_conj_symm] using T.anti (T.mate a) b
  apply closure_span_pairing_left hu
  intro w hw'
  change ⟪w, T.mate v⟫_ℂ = 0
  rw [swap]
  exact closure_span_pairing_left hv fun z hz => D.forward_pair q hw band keys hz hw'

end QG.Scalar.Integration.RegisteredEmission.RawCopies
