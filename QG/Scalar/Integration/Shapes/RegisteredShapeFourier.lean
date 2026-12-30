import QG.Scalar.Integration.Shapes.RegisteredShapeMix
import QG.Scalar.Integration.Shapes.RegisteredShapeStationary

/-! The physical recoil transform in the original frame measure.
Its data are independent of the later choice of columns. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open ScalarModel ScalarModel.BH
open Canonical.BH.IdleLaw (RecoilTransform RecoilSpace Feed Live fieldContinued)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (Family)
open Records.RotorFubini (productFubini ae_productFubini_coe)
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening

set_option autoImplicit false

variable {c : Constants} (x : Realized c) (μ : Measure Mat3)
    (T : RecoilTransform x.H)

local instance fourSeparable : IsSeparable (volume : Measure Four) := isSeparable_of_sigmaFinite _

local notation "slices" => productFubini (V := x.H.E) μ (volume : Measure Four)

/-- Apply the same recoil unitary on every original frame. -/
def frameFourier : Signal x μ →L[ℂ] Signal x μ :=
  let L := T.fourier.toLinearIsometry.toContinuousLinearMap
  (slices).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((L.compLpL 2 μ).comp (slices).toLinearIsometry.toContinuousLinearMap)

theorem frameFourier_norm (U : Signal x μ) : ‖frameFourier x μ T U‖ = ‖U‖ := by
  let L := T.fourier.toLinearIsometry.toContinuousLinearMap
  let V := L.compLpL 2 μ (slices U)
  change ‖(slices).symm V‖ = ‖U‖
  rw [(slices).symm.norm_map, ← (slices).norm_map U]
  have h : ∀ᵐ g ∂μ, ‖V g‖ = ‖slices U g‖ := by
    filter_upwards [L.coeFn_compLpL (slices U)] with g hg
    change V g = L (slices U g) at hg
    rw [hg]
    exact T.fourier.norm_map _
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable V)
    (Lp.aestronglyMeasurable (slices U)) h]

theorem frameFourier_section (U : Signal x μ) :
    ∀ᵐ g ∂μ, ∃ u : RecoilSpace x.H, (⇑u =ᵐ[volume] fun q => U (g,q)) ∧
      ∀ᵐ q ∂volume, frameFourier x μ T U (g,q) = T.fourier u q := by
  let L := T.fourier.toLinearIsometry.toContinuousLinearMap
  have eq : slices (frameFourier x μ T U) = L.compLpL 2 μ (slices U) :=
    (slices).apply_symm_apply _
  have h := ae_productFubini_coe (frameFourier x μ T U)
  rw [eq] at h
  filter_upwards [h, L.coeFn_compLpL (slices U), ae_productFubini_coe U] with g hg hL hu
  refine ⟨slices U g, hu, ?_⟩
  rw [hL] at hg
  exact hg.symm

variable {x} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : Canonical.BH.System w f J F} {b : Radius} {p : Body.Calibration b}
  (A : Family B) (key : Live B) (G : Feed p (A.table.atKey key))

local notation "O" => A.table.atKey key

/-- Equality of the actual continued sections before Fourier analysis
is sufficient to identify the stationary signals as Hilbert vectors. -/
theorem frameFourier_eq_stationary (v : x.H.E) (z : ScalarModel.BH.IdleLaw.Slot)
    (e : Canonical.PartnerFrame.Signs) (U : Signal x (O).frame.μ)
    (h : ∀ᵐ q ∂(O).frame.μ.prod (volume : Measure Four), U q = fieldContinued G v q.1 e z q.2) :
    frameFourier x (O).frame.μ G.recoil U = stationarySignal A key G z e v := by
  have square := QG.Scalar.Microscopic.PhysicalSignedAdmissionMeasurable.fieldContinued_memLp
    A.charts A.copy (late A.charts A.floor key) (A.atKey key) G v e z
  have hu : U = square.toLp _ := by
    apply Lp.ext
    filter_upwards [h, square.coeFn_toLp] with q hq hq'
    exact hq.trans hq'.symm
  rw [hu]
  rfl

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
