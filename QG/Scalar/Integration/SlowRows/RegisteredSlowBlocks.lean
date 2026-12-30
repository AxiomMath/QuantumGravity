import QG.Scalar.Integration.SlowRows.RegisteredSlowSeries
import QG.Scalar.Integration.Splitting.RegisteredSpeciesBlocks

/-! The slow factor of `sp:I:obs:slab`. One maximum-block series supplies the two
compressions at every edge. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering Witness RegisteredSpeciesBlocks
open Canonical.RadialDelay (Windows)
open Canonical.CellFrame (decaysOnFree)
open Scattering.RadialRegistration (base)
open private slab_upper boundary_upper from QG.Scalar.Integration.Splitting.RegisteredSpeciesBlocks

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

theorem install_slow_blocks {c : Constants} {W : Windows} {a B : ℝ} {m : ℕ}
    (A : Canonical.CellRegion.Data (base c) W a m)
    (hB : 0 < B) (hStart : ∀ e ≥ A.carrierStart, B < c.mass * e ∧ (Real.log e)^3 / e ≤ 1)
    {K : ℕ → Op completedHilbert} (h : SlowBlocks c W A.carrierStart K) :
    ∃ Ss : FactorMap (elementaryBoundary c),
      Slow c W A.carrierStart B
        (fun j => slowCompression c K (rareReturn_outerDyadicSlab B j))
        (fun j => slowCompression c K (rareReturn_outerDyadicBoundaryWindow B j)) Ss.map ∧
      OuterBands c B 3 Ss.map ∧ JointOrders (base c).F Ss.map ∧
      (∀ v, Ss.map (A.active v) = A.active v ∧ Ss.map.symm (A.active v) = A.active v) ∧
      ((∀ i, decaysOnFree (base c) (K i)) →
        decaysOnFree (base c) (unitaryOp (H := (base c).H) Ss.map - 1)) ∧
      ∀ out, (∀ i, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (K i)) →
        FieldPair (base c) out Ss.map := by
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  obtain ⟨Ss, hS, hB', hJ', hA⟩ := install_slow A hB hStart
    (fun j => slowCompression c K (rareReturn_outerDyadicSlab B j))
    (fun j => slowCompression c K (rareReturn_outerDyadicBoundaryWindow B j))
    (fun j => h.compress (hI j) (slab_upper B hB j))
    (fun j => h.compress (hJ j) (boundary_upper B hB j))
  exact ⟨Ss, hS, hB', hJ', hA,
    fun hf => hS.free hB (fun j => h.free (hI j) (slab_upper B hB j) hf)
      (fun j => h.free (hJ j) (boundary_upper B hB j) hf),
    fun out hf => hS.fieldPair hB out (fun j => h.field (hI j) (slab_upper B hB j) out hf)
      (fun j => h.field (hJ j) (boundary_upper B hB j) out hf)⟩

end QG.Scalar.Integration.RegisteredSplitting
