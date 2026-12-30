import QG.Scalar.Integration.Splitting.RegisteredGroupRelative
import QG.Scalar.Integration.Splitting.RegisteredGroupOccupied
import QG.Scalar.Integration.Splitting.RegisteredGroupEnds
import QG.Scalar.Integration.Splitting.RegisteredPhysicalOuter

/-! Signed actions of the installed outer word on the selected
carrier. The same local free tests that give its free limits remove
all intermediate free components before the registered readings. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering Witness ColourSeries
open RegisteredSpeciesCompression RegisteredSpeciesMotion
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open Canonical.CellFrame (decaysOnFree)
open RegisteredSubtraction (middle)

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {Ec B C a : ℝ}
    {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {D : PairDyads} {ha : 0 < a}
    {K A₀ Ag : Bool → ℕ → ℕ → Op completedHilbert}
    {near L H G : ℕ → Op completedHilbert} {T₀ Tg : Bool → ℕ → Op completedHilbert}
    {U₀ Ug Sa Ss R : FactorMap (elementaryBoundary c)}

/-- The relative colour comparison precedes the two occupied inverses
and the final species inverse. The signed conversion follows from the
same tensor dyad covariance used to install the factor. -/
theorem outerWord_group
    (h₀ : FromRows c s visible first stage K A₀ near T₀ C B U₀.map)
    (hg : FromRows c s visible first stage K Ag near Tg C B Ug.map)
    (hSa : Anchor c W Ec H Sa.map)
    (hSs : Slow c W Ec B
      (fun j => slowCompression c G (rareReturn_outerDyadicSlab B j))
      (fun j => slowCompression c G (rareReturn_outerDyadicBoundaryWindow B j)) Ss.map)
    (hR : RegisteredSpeciesBlocks.Installed D c s stage ha L B first R.map)
    (hB : B ∈ Ioc 0 (c.mass * r visible)) (hC : 0 ≤ C)
    (hK : ∀ i, Hidden c visible (K i) C) (hNear : Position c first near)
    (hTest : ∀ out, HiddenTest c s visible first stage K near B out)
    (hFirst : visible + 7 ≤ first)
    (hSelect : ∀ j ≥ first, ∀ v : completedHilbert.E, let w := middle c visible stage j v
      ∑ i ∈ Finset.Icc (j - 7) (j + 4),
        outerVisibleCarrierProjection completedSectors c visible i stage w = w)
    (tensor : ∀ y j, TransferMotion (.spatial y) c (D j))
    (self : ∀ j, IsSelfAdjoint (L j))
    (hH : ∀ j, OccupiedBlock c W Ec
      (Ioo (9/20 * (c.mass * r j)) (11/5 * (c.mass * r j))) (H j))
    (hG : SlowBlocks c W Ec G)
    (hfN : ∀ j ≥ first, decaysOnFree (base c) (near j))
    (hfL : ∀ j ≥ first, decaysOnFree (base c) (L j))
    (hfH : ∀ j, decaysOnFree (base c) (H j))
    (hfG : ∀ j, decaysOnFree (base c) (G j)) (out : Bool) :
    let act := FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
    let split := FieldAction out (fieldFamilies (base c)) (groupFamilies (base c))
    (∀ i j, visible ≤ j → ∀ n, act (K i n j * groupInput c)) →
    (∀ i j, first ≤ j → ∀ n, act (A₀ i n j * groupInput c)) →
    (∀ i j, first ≤ j → ∀ n, act (Ag i n j * groupInput c)) →
    (∀ j ≥ first, split (near j)) → (∀ j ≥ first, split (L j)) →
    (∀ j, split (H j)) → (∀ j, split (G j)) →
    FieldPair (base c) out (outerWord U₀ Ug Sa Ss R).map := by
  intro act split hHidden hA₀ hAg hn hl hHt hGt
  have hN (j : ℕ) (hj : first ≤ j) : act (near j) :=
    groupFamilies_action (hn j hj) fun v =>
      fieldClose_zero (groupFamilies (base c)) (hfN j hj out v)
  have hColour := h₀.relative_field hg hB hC hK hNear hTest hFirst hSelect out
    hHidden hN hA₀ hAg
  have hOccupied := occupied_group_field hB.1 hSa hSs hH hG hfH hfG out hHt hGt
  have hSpecies := species_group_field hR hB.1 tensor self out hl hfL
  exact (hColour.trans hOccupied.inverse).trans hSpecies.inverse

end QG.Scalar.Integration.RegisteredSplitting
