import QG.Scalar.Integration.Emission.RegisteredPhysicalPolygonRead
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbeddingAssembly

/-! Install the enlarged polygon read in the registered recoil comparison. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (Opening)
open QG.Scalar.Microscopic.PhysicalPolygonRead (Insertion Coefficients baseCharge rowMask jacobianWeight)
open QG.Scalar.Microscopic.PhysicalPolygonRowClosure (rowMaskCLM rowMaskCLM_ae)
open QG.Scalar.Microscopic.PhysicalPolygonSlotGram (SlotProfile)
open QG.Scalar.Microscopic.PhysicalPolygonEmbeddingAssembly (Screen SharedArmGram PackedWave PackedMate)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : ScalarModel.BH.IdleLaw.Setting} {P : Opening B s}

/-- Two charge restrictions in a coefficient Gram are exactly one
intersection on the original polygon measure. -/
theorem polygonRowMask_inner_inter {S T : Set Four} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (u v : Coefficients P) :
    ⟪rowMaskCLM hS u, rowMaskCLM hT v⟫_ℂ = ⟪u, rowMaskCLM (hS.inter hT) v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rowMaskCLM_ae hS u, rowMaskCLM_ae hT v, rowMaskCLM_ae (hS.inter hT) v]
    with a hu hv hST
  rw [hu, hv, hST]
  by_cases hs : baseCharge a ∈ S <;> by_cases ht : baseCharge a ∈ T <;>
    simp [rowMask, hs, ht]

/-- The shared-arm hypothesis needed by the installed embedding can be
verified using one measurable charge restriction at a time. -/
theorem polygonSharedArmGram_of_singleMask (D : Insertion P)
    (h : ∀ z z' : ScalarModel.BH.IdleLaw.Slot, z ≠ z' → arm z = arm z' →
      ∀ (S : Set Four) (hS : MeasurableSet S) (u : (D.space z).E) (v : (D.space z').E),
        ⟪D.read z u, rowMaskCLM hS (D.read z' v)⟫_ℂ = 0) :
    SharedArmGram D := by
  intro z z' hne harm S T hS hT u v
  rw [polygonRowMask_inner_inter hS hT]
  exact h z z' hne harm (S ∩ T) (hS.inter hT) u v

variable
  (admitted : ∀ odd n, Shell (16 + scalarCount odd + n) → Spins (16 + scalarCount odd + n) → Prop)
  (D : Insertion P) (profiles : ∀ z, SlotProfile D admitted z)
  (hJ : ∀ odd, AEMeasurable (jacobianWeight P.polygonChart)
    ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
  (screen : Screen (P := P) admitted)
  (hTag : ∀ odd n p σ, admitted odd n p σ →
    (clockParticles c (r s.1) p σ).card = 16 + scalarCount odd)
  (hPole : ∀ odd j, AEMeasurable (fun a : Row => P.polygonChart.pole a.shape j)
    ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
  (hGram : SharedArmGram D) (hPacked : PackedWave D) (hMate : PackedMate D)

/-- Use the existing packed insertion with the closed coefficient embedding and its
ordered-coordinate reconstruction. -/
def PhysicalPolygonReadData.ofInstalledEmbedding : PhysicalPolygonReadData P where
  insertion := D
  embedding := QG.Scalar.Microscopic.PhysicalPolygonEmbeddingAssembly.embedding admitted D profiles hJ screen hTag
    hPole hGram (QG.Scalar.Microscopic.PhysicalPolygonEmbeddingAssembly.packed_put_of_ordered admitted D profiles hJ
      screen hPacked) hMate
  coordinates := ⟨hJ, QG.Scalar.Microscopic.PhysicalPolygonReconstruction.determines P.polygonChart⟩

/-- The very same canonical read is passed to the existing reached
recoil and balance consumers. -/
theorem PhysicalPolygonReadData.ofInstalledEmbedding_read :
    (PhysicalPolygonReadData.ofInstalledEmbedding admitted D profiles hJ screen hTag hPole
      hGram hPacked hMate).read =
      QG.Scalar.Microscopic.PhysicalPolygonEmbeddingAssembly.polygonRead admitted D profiles hJ screen hTag hPole hGram
        hPacked hMate :=
  rfl

end QG.Scalar.Integration
