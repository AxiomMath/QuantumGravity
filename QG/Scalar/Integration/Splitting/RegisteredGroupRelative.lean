import QG.Scalar.Integration.Splitting.RegisteredGroupColours
import QG.Scalar.Integration.Splitting.RegisteredGroupRemoval
import QG.Scalar.Integration.LocalTests.RegisteredHiddenEnds

/-! The relative colour product preserves split field families after cancellation
of the common hidden comparison. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open Canonical.CellFrame (decaysOnFree)
open RegisteredSubtraction (middle)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The two colours have the same free comparison on the collision core.
The relative product therefore removes the singleton part of the group
action at either end. -/
theorem FromRows.relative_field {c : Constants} {s : Schedule} {visible first : ℕ}
    {stage : ℕ → ℕ} {K A₀ Ag : Bool → ℕ → ℕ → Op completedHilbert}
    {near : ℕ → Op completedHilbert} {T₀ Tg : Bool → ℕ → Op completedHilbert}
    {C B : ℝ} {U₀ Ug : Unitary completedHilbert completedHilbert}
    (h₀ : FromRows c s visible first stage K A₀ near T₀ C B U₀)
    (hg : FromRows c s visible first stage K Ag near Tg C B Ug)
    (hB : B ∈ Ioc 0 (c.mass * r visible)) (hC : 0 ≤ C)
    (hK : ∀ i, Hidden c visible (K i) C) (hNear : Position c first near)
    (hTest : ∀ out, HiddenTest c s visible first stage K near B out)
    (hFirst : visible + 7 ≤ first)
    (hSelect : ∀ j ≥ first, ∀ v : completedHilbert.E, let w := middle c visible stage j v
      ∑ i ∈ Finset.Icc (j - 7) (j + 4),
        outerVisibleCarrierProjection completedSectors c visible i stage w = w)
    (out : Bool)
    (hHidden : ∀ i j, visible ≤ j → ∀ n,
      FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
        (K i n j * groupInput c))
    (hn : ∀ j ≥ first, FieldAction out (groupFamilies (base c)) (groupFamilies (base c)) (near j))
    (hA₀ : ∀ i j, first ≤ j → ∀ n,
      FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
        (A₀ i n j * groupInput c))
    (hAg : ∀ i j, first ≤ j → ∀ n,
      FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
        (Ag i n j * groupInput c)) :
    FieldPair (base c) out (U₀.symm.trans Ug) := by
  have hGroup₀ := h₀.groupPair hB.1 hFirst hSelect hHidden hn hA₀
  have hGroupg := hg.groupPair hB.1 hFirst hSelect hHidden hn hAg
  have hInverse₀ : GroupPair (base c) out U₀.symm := ⟨hGroup₀.2, hGroup₀.1⟩
  obtain ⟨V, _, hV⟩ := h₀.ordered.free_comparison hg.ordered (by positivity)
    (fun i => (hK i).double hC) hNear hB hTest
  let Q := U₀.symm.trans Ug
  let I : Unitary (base c).H (base c).H := LinearIsometryEquiv.refl ℂ _
  have hIdentity (sign : Bool) (v : (base c).H.E) (_hv : v ∈ collisionCore (base c)) :
      Tendsto (fun t => I ((base c).F.free t v) - (base c).F.free t v) (times sign) (𝓝 0) := by
    exact (tendsto_const_nhds (x := (0 : (base c).H.E))).congr
      (fun t => (sub_self ((base c).F.free t v)).symm)
  have hFree : decaysOnFree (base c) (unitaryOp (H := (base c).H) Q - 1) := by
    refine outerEscape_free (x := base c) Q U₀ Ug I I I ?_ ?_ hIdentity hIdentity hIdentity
    · ext v
      rfl
    · intro sign v hv
      exact ⟨fun t => V.map.symm ((base c).F.free t v), hV sign v hv⟩
  exact (hInverse₀.trans hGroupg).fieldPair hFree (outerEscape_free_symm (x := base c) Q hFree)


end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
