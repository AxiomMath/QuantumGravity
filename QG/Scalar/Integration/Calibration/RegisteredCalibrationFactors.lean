import QG.Scalar.Fields.Returns.Closing.RareReturnInstalledFactors
import QG.Scalar.Integration.Calibration.RegisteredFreshGraph

/-! The assigned spectral coordinates on both calibration graphs. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness QG.Approximation
open Canonical.BH.Calibration QG.Scalar.Geometry.PriorGaussian
open QG.Spectral (operatorPair)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {F : Factors x}

/-- The seven factor actions after the assigned particle factors cancel. -/
def registeredSpectralProduct (F : Factors x) : Unitary x.H x.H :=
  (((((F.emission.trans F.occupied).trans F.clockRotation.symm).trans F.binding).trans
    F.placement).trans F.regular).trans F.radial

theorem registeredSpectralProduct_eq (hA : Assigned x F) (v : x.H.E) :
    x.energyMap (x.J v) = registeredSpectralProduct F v :=
  Fields.rareReturn_assigned_energy_order hA v

theorem registeredSpectralProduct_control (hA : Assigned x F) :
    GraphControl x.F.energy (registeredSpectralProduct F) := by
  have hU : x.J.trans x.energyMap = registeredSpectralProduct F := by
    ext v
    exact registeredSpectralProduct_eq hA v
  rw [← hU]
  exact hA.2.2.2.1

/-- Recenter the original ordinary columns before the physical Weyl and
the assigned spectral product. -/
theorem calibrationReadFrame_eq_registeredSpectralProduct (hA : Assigned x F)
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (f s : Amp) :
    calibrationReadFrame E S B f s =
      ((x.F.D s).trans (E.W S B f)).trans (registeredSpectralProduct F) := by
  ext v
  exact registeredSpectralProduct_eq hA (E.W S B f (x.F.D s v))

/-- The same exact factorization applies to the input and applied columns,
including ordinary finite-count restrictions made before recentering. -/
theorem calibrationMovedEnergyGraph_iff_registeredSpectralProduct (hA : Assigned x F)
    {w : Field x} {J : ℝ} {p : Prior} {S : ScalarModel.BH.Shape} {δ : ℝ}
    {g : ScalarModel.BH.Geometry S δ} {A : Canonical.BH.Continuation g J} {a : ℝ} {n : ℕ}
    (T : Control p w A a n) (E : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (R : ℝ) (s₀ : Amp) (u : ℕ → x.H.E) (z : lp (fun _ : ℕ => x.H.E) 2) :
    calibrationMovedEnergyGraph T E sectors basis R s₀ u z ↔
      let L := length c R
      let f := R • dilate L (toAmp units (A.y a)) +
        dilate L (R⁻¹ • (multiplier T.diff T.mass • T.velocity))
      let U := ((x.F.D (dilate L s₀)).trans (E.W sectors basis f)).trans
        (registeredSpectralProduct F)
      ∀ j, Graph x.F.energy.operator (U (u j)) (U (z j)) := by
  simp only [calibrationMovedEnergyGraph, calibrationReadFrame_eq_registeredSpectralProduct hA]
  rfl

/-- A fresh spectral graph with both columns in the same coordinates
pairs in the original cut vacuum coordinates after pullback. -/
theorem staticCalibrationGround_eq_pulled (hA : Assigned x F)
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (f : Amp) (z : x.H.E)
    (hz : let U := (E.W S B f).trans (registeredSpectralProduct F)
      Graph x.F.energy.operator (U x.F.o) (U z)) :
    staticCalibrationGround (x := x) E S B f = (⟪x.F.o, z⟫_ℂ).re := by
  let U := (E.W S B f).trans (registeredSpectralProduct F)
  unfold staticCalibrationGround
  rw [registeredSpectralProduct_eq hA]
  change (∫ e, e ∂x.F.energy.law (U x.F.o)) = _
  rw [← operatorPair hz, U.inner_map_map]

/-- The physical fresh preparation starts at the assigned cut vacuum
and uses the physical label of the reference at the original radius. -/
theorem registeredFresh_spectralColumn (hA : Assigned x F)
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = E.boundary S B)
    (w : Field x) (R : ℝ) (y : Amp)
    (hf : Amplitude (R • dilate (length c R) (toAmp units y))) :
    let f := R • dilate (length c R) (toAmp units y)
    let U := (E.W S B f).trans (registeredSpectralProduct F)
    x.energyMap (fresh w R y) = U x.F.o := by
  intro f U
  have hVac : x.J x.F.o = x.o :=
    (x.J.symm_apply_eq.mp (Canonical.BH.assignedCutGround hA)).symm
  change x.energyMap (w.W f x.o) = U x.F.o
  rw [← hVac, Fields.field_action x E S B hx w hf, registeredSpectralProduct_eq hA]
  rfl

/-- Pull the existing graph back on each original date and branch. The isometric pullback
keeps the same uniform polynomial norm bound. -/
theorem RegisteredPair.selectedReceiverFreshPulledGraph
    {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)} {p : CutPlan F.finalLaws P m}
    {q : CutPlan F.stopLaws P k} {o s : OperatingData completedHilbert} {J : ℝ}
    {barrier : Barrier}
    (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)
    (h : RegisteredPair F p q o s) (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) :
    let x := finalCut F p o
    ∃ e : ℕ, ∃ C ≥ (0 : ℝ), ∀ i a, a ∈ K i → ∀ {R : ℝ}, 1 ≤ R → 1 ≤ length c R →
      let f := R • dilate (length c R) (toAmp units ((B.pair.ref i).evolution.y a))
      let U := ((lateShear c).W completedSectors whiteBasis f).trans
        (registeredSpectralProduct (registeredFactors F p o))
      ∃ z : x.H.E, Graph x.F.energy.operator (U x.F.o) (U z) ∧
        ‖z‖ ≤ C * R ^ e ∧
        staticCalibrationGround (x := x) (lateShear c) completedSectors whiteBasis f =
          (⟪x.F.o, z⟫_ℂ).re := by
  let x := finalCut F p o
  have hA : Assigned x (registeredFactors F p o) := h.1.2.2
  obtain ⟨e, C, hC, hGraph⟩ := RegisteredPair.selectedReceiverFreshControlledGraph
    B _ (registeredSpectralProduct_control hA) K hK
  refine ⟨e, C, hC, ?_⟩
  intro i a ha R hR hL f U
  obtain ⟨z, hz, hNorm⟩ := hGraph i a ha hR hL
  exact ⟨z, hz, hNorm, staticCalibrationGround_eq_pulled hA (lateShear c)
    completedSectors whiteBasis f z hz⟩

end QG.Scalar.Integration
