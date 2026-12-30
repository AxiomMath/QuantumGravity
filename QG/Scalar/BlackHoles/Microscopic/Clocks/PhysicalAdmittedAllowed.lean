import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalPlacedAllowed
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonInstalledGram
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRead

/-! The canonical test on the closed original admitted copy and on the signed read. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical QG.ScalarModel.BH.IdleLaw
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalAdmittedAllowed

open QG.Canonical.BH.IdleLaw (Live Table Feed)
open RadialEmissionBank (PhysicalSources FactorInputs)
open PhysicalAllowedSamples (Sample allowed_iff_supported sample_neg)
open PhysicalAdmittedDepths (space generators Apart Transport mixedLevels)
open PhysicalAdmittedRead (PositiveRead signed admittedRead OutputApart)
open private positive_mem from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRead
open private supportedSpace supportedSpace_closed
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighRestTransfer

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {T : Table B}
  {feed : ∀ s : Live B, Feed p (T.atKey s)} {IZ : Iso x.H x.H}
  {copies : ∀ s : Live B, EmissionSpace.Copies p (T.atKey s).initial
    (feed s).bodies.τ (feed s).bodies.C (T.atKey s).d (T.atKey s).polygonShapes IZ}

/-- The actual declared generator supplies both its residual support and
the exact clock-group identification of its placed wave. -/
theorem generator_allowed {d j : ℕ} {u : x.H.E} (hu : u ∈ generators copies d j) :
    allowed x (r j) u := by
  obtain ⟨s, hj, F, hF, z, g, hRadial, hg⟩ := hu
  rw [← hj]
  exact PhysicalPlacedAllowed.placed_allowed (T.atKey s).polygonChart hF hg

/-- The canonical test is closed under taking the linear span and Hilbert
closure of the original generators at the same dyad. -/
theorem space_allowed {d j : ℕ} {u : x.H.E} (hu : u ∈ space copies d j) :
    allowed x (r j) u := by
  let test : ∀ n, Shell n → Spins n → Prop := fun _ => Sample c (r j)
  have h : space copies d j ≤ supportedSpace x test := by
    apply Submodule.topologicalClosure_minimal _ _ (supportedSpace_closed (x := x) test)
    apply Submodule.span_le.mpr
    intro w hw
    exact (allowed_iff_supported _ _).mp (generator_allowed hw)
  exact (allowed_iff_supported _ _).mpr (h hu)

/-- For the same reflected generator enclosure used by admittedRead,
the signed column satisfies the canonical placement test. -/
theorem signed_allowed_of_mateClosed (P : PositiveRead copies)
    (mateClosed : ∀ j, MapsTo (QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry)
      (space copies 0 j : Set x.H.E) (space copies 0 j)) (j : ℕ) (v : x.H.E) :
    allowed x (r j) (signed P j v) :=
  space_allowed (PhysicalAdmittedRead.signed_mem P mateClosed j v)

/-- The allowed test itself is invariant under the physical mate, so the
signed column needs no further reflection premise for this test alone. -/
theorem signed_allowed (P : PositiveRead copies) (j : ℕ) (v : x.H.E) :
    allowed x (r j) (signed P j v) := by
  let test : ∀ n, Shell n → Spins n → Prop := fun _ => Sample c (r j)
  let M := QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry
  have h₁ : PhysicalAdmittedRead.positive P j v ∈ supportedSpace x test :=
    (allowed_iff_supported _ _).mp (space_allowed (positive_mem P j v))
  have h₂ : M (PhysicalAdmittedRead.positive P j (M v)) ∈ supportedSpace x test := by
    apply PhysicalPolygonInstalledGram.supported_mate (fun _ k σ => (sample_neg _ k σ).mp)
    exact (allowed_iff_supported _ _).mp (space_allowed (positive_mem P j (M v)))
  rw [PhysicalAdmittedRead.signed_apply]
  exact (allowed_iff_supported _ _).mpr ((supportedSpace x test).add_mem h₁ h₂)

/-- The canonical place field uses the literal admitted read. -/
theorem admitted_allowed {S : PhysicalSources x} {E : FactorInputs S}
    {apart : Apart copies} {transport : Transport copies}
    (source : E.source = mixedLevels copies S apart transport)
    (P : PositiveRead copies) (outputApart : OutputApart P) (j : ℕ) (v : x.H.E) :
    allowed x (r j) ((admittedRead P source outputApart).column j v) :=
  signed_allowed P j v

end QG.Scalar.Microscopic.PhysicalAdmittedAllowed
