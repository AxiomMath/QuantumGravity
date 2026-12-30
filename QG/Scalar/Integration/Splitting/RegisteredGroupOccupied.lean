import QG.Scalar.Integration.Splitting.RegisteredAnchorInstallation
import QG.Scalar.Integration.Splitting.RegisteredGroupRemoval
import QG.Scalar.Integration.SlowRows.RegisteredSlowBlocks

/-! The installed occupied factors preserve the split field families once
the local group actions have no free component. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering Witness
open Canonical.RadialDelay (Windows)
open Canonical.CellFrame (decaysOnFree)
open Scattering.RadialRegistration (base)
open private slab_upper boundary_upper from QG.Scalar.Integration.Splitting.RegisteredSpeciesBlocks

set_option autoImplicit false

/-- Apply the local group-to-field removal to the supplied anchor and
maximum blocks, then use the slab and boundary compressions for the
already installed slow factor. -/
theorem occupied_group_field {c : Constants} {W : Windows} {Ec B : ℝ}
    {H G : ℕ → Op completedHilbert} {Sa Ss : Unitary completedHilbert completedHilbert}
    (hB : 0 < B) (ha : Anchor c W Ec H Sa)
    (hs : Slow c W Ec B
      (fun j => slowCompression c G (rareReturn_outerDyadicSlab B j))
      (fun j => slowCompression c G (rareReturn_outerDyadicBoundaryWindow B j)) Ss)
    (hH : ∀ j, OccupiedBlock c W Ec
      (Ioo (9/20 * (c.mass * r j)) (11/5 * (c.mass * r j))) (H j))
    (hG : SlowBlocks c W Ec G)
    (hfH : ∀ j, decaysOnFree (base c) (H j))
    (hfG : ∀ j, decaysOnFree (base c) (G j))
    (out : Bool)
    (hHt : ∀ j, FieldAction out (fieldFamilies (base c)) (groupFamilies (base c)) (H j))
    (hGt : ∀ j, FieldAction out (fieldFamilies (base c)) (groupFamilies (base c)) (G j)) :
    FieldPair (base c) out (Sa.trans Ss) := by
  have hAnchor (j : ℕ) := group_decay_field (hHt j) (hH j).self (hfH j)
  have hSlow (j : ℕ) := group_decay_field (hGt j) (hG j).self (hfG j)
  exact (ha.fieldPair out hAnchor).trans
    (hs.fieldPair hB out
      (fun j => hG.field ((rareReturn_outerDyadicSlab_laws hB).1 j)
        (slab_upper B hB j) out hSlow)
      (fun j => hG.field ((rareReturn_outerDyadicBoundaryWindow_laws hB).1 j)
        (boundary_upper B hB j) out hSlow))

end QG.Scalar.Integration.RegisteredSplitting
