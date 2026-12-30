import QG.Scalar.Fields.Newton.Spin.NewtonDilationLimit

/-! Positive dilation as a bounded linear map on the order-two free phase. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_add coordinates_norm_le_xNorm coordinates_smul
  dilatedEnergy x_add x_smul xNorm_le_coordinates)
open QG.Scalar.Geometry.Dirichlet (freeSpace freeSpace_realize)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private dilatedEnergy_inv from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation

set_option autoImplicit false

private abbrev E := ↥freeSpace

private def phaseAmplitude (x : E) : Amp := (freeSpace_realize x.property).choose

private theorem phaseAmplitude_X (x : E) : X 2 (phaseAmplitude x) :=
  (freeSpace_realize x.property).choose_spec.1

private theorem phaseAmplitude_coordinates (x : E) :
    coordinates 2 (phaseAmplitude x) = (x : Phase) :=
  (freeSpace_realize x.property).choose_spec.2

private def dilationOnPoint {s : ℝ} (hs : 0 < s) (x : E) : E :=
  trialStrongPoint (dilatedEnergy_X_of_pos hs (phaseAmplitude_X x)).1

private theorem dilationOnPoint_physical {s : ℝ} (hs : 0 < s) {y : Amp} (hy : X 2 y) :
    dilationOnPoint hs (trialStrongPoint hy) =
      trialStrongPoint (dilatedEnergy_X_of_pos hs hy).1 := by
  let x := trialStrongPoint hy
  have he : phaseAmplitude x =ᵐ[volume] y :=
    QG.Canonical.SmallBranch.ae_eq_of_coordinates_eq (phaseAmplitude_X x) hy
      (phaseAmplitude_coordinates x)
  apply Subtype.ext
  apply QG.Canonical.SmallBranch.coordinates_congr
    (dilatedEnergy_X_of_pos hs (phaseAmplitude_X x)).1 (dilatedEnergy_X_of_pos hs hy).1
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hs.ne').ae he]
    with k hk
  funext i
  simp only [dilatedEnergy, congrFun hk i]

private theorem dilationOnPoint_add {s : ℝ} (hs : 0 < s) (x z : E) :
    dilationOnPoint hs (x + z) = dilationOnPoint hs x + dilationOnPoint hs z := by
  obtain ⟨u, hu, hu'⟩ := freeSpace_realize x.property
  obtain ⟨v, hv, hv'⟩ := freeSpace_realize z.property
  have hAdd : trialStrongPoint hu + trialStrongPoint hv = trialStrongPoint (x_add hu hv) :=
    Subtype.ext (coordinates_add hu hv).symm
  rw [← (Subtype.ext hu' : trialStrongPoint hu = x),
    ← (Subtype.ext hv' : trialStrongPoint hv = z), hAdd,
    dilationOnPoint_physical, dilationOnPoint_physical, dilationOnPoint_physical]
  apply Subtype.ext
  have he : dilatedEnergy s (u + v) = dilatedEnergy s u + dilatedEnergy s v := by
    funext k i
    simp only [dilatedEnergy, Pi.add_apply, mul_add]
  exact (congrArg (coordinates 2) he).trans
    (coordinates_add (dilatedEnergy_X_of_pos hs hu).1 (dilatedEnergy_X_of_pos hs hv).1)

private theorem dilationOnPoint_smul {s : ℝ} (hs : 0 < s) (r : ℝ) (x : E) :
    dilationOnPoint hs (r • x) = r • dilationOnPoint hs x := by
  obtain ⟨u, hu, hu'⟩ := freeSpace_realize x.property
  have hSmul : r • trialStrongPoint hu = trialStrongPoint (x_smul r hu) :=
    Subtype.ext (coordinates_smul r hu).symm
  rw [← (Subtype.ext hu' : trialStrongPoint hu = x), hSmul,
    dilationOnPoint_physical, dilationOnPoint_physical]
  apply Subtype.ext
  have he : dilatedEnergy s (r • u) = r • dilatedEnergy s u := by
    funext k i
    simp only [dilatedEnergy, Pi.smul_apply, Complex.real_smul, mul_left_comm]
  exact (congrArg (coordinates 2) he).trans
    (coordinates_smul r (dilatedEnergy_X_of_pos hs hu).1)

/-- The positive physical dilation on the strong free phase. -/
def newtonPhaseDilation {s : ℝ} (hs : 0 < s) : E →L[ℝ] E := by
  let D : E →ₗ[ℝ] E :=
    { toFun := dilationOnPoint hs
      map_add' := dilationOnPoint_add hs
      map_smul' := dilationOnPoint_smul hs }
  let B := Real.sqrt s * (max 1 s⁻¹)^2
  refine D.mkContinuous (B * Real.sqrt (Fintype.card Component)) fun x => ?_
  change ‖dilationOnPoint hs x‖ ≤ _
  obtain ⟨y, hy, he⟩ := freeSpace_realize x.property
  rw [← (Subtype.ext he : trialStrongPoint hy = x), dilationOnPoint_physical]
  change ‖coordinates 2 (dilatedEnergy s y)‖ ≤
    B * Real.sqrt (Fintype.card Component) * ‖coordinates 2 y‖
  have hDil := dilatedEnergy_X_of_pos hs hy
  have hB : 0 ≤ B := by dsimp [B]; positivity
  calc
    _ ≤ xNorm 2 (dilatedEnergy s y) := coordinates_norm_le_xNorm hDil.1
    _ ≤ B * xNorm 2 y := hDil.2
    _ ≤ B * (Real.sqrt (Fintype.card Component) * ‖coordinates 2 y‖) :=
      mul_le_mul_of_nonneg_left (xNorm_le_coordinates hy) hB
    _ = _ := (mul_assoc B _ _).symm

/-- Strong phase representatives are dilated in the physical amplitude. -/
theorem newtonPhaseDilation_apply {s : ℝ} (hs : 0 < s) {y : Amp} (hy : X 2 y) :
    newtonPhaseDilation hs (trialStrongPoint hy) =
      trialStrongPoint (dilatedEnergy_X_of_pos hs hy).1 :=
  dilationOnPoint_physical hs hy

/-- Dilation at the reciprocal positive scale inverts the phase dilation. -/
theorem newtonPhaseDilation_inverse {s : ℝ} (hs : 0 < s) :
    (newtonPhaseDilation (inv_pos.mpr hs)).comp (newtonPhaseDilation hs) =
      ContinuousLinearMap.id ℝ E := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y, hy, he⟩ := freeSpace_realize x.property
  rw [← (Subtype.ext he : trialStrongPoint hy = x),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, newtonPhaseDilation_apply,
    newtonPhaseDilation_apply]
  apply Subtype.ext
  change coordinates 2 (dilatedEnergy s⁻¹ (dilatedEnergy s y)) = coordinates 2 y
  rw [show dilatedEnergy s⁻¹ (dilatedEnergy s y) = y by
    simpa only [inv_inv] using dilatedEnergy_inv (inv_pos.mpr hs) y]

end QG.Scalar.Laboratory
