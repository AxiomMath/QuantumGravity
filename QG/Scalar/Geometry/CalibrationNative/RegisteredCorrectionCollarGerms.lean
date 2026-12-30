import QG.Scalar.Geometry.CalibrationNative.RegisteredCorrectionSymbolPrices

/-! Inactivity and the actual translated germs on the transported collar. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Integration NativeAperture
open private nativeCollarEnergySpace_eq_of_modes nativeCollar_cast_projectedLabel from
  QG.Scalar.Geometry.CalibrationNative.RegisteredCorrectionSymbolPrices

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {s : Schedule} {j : ℕ}

private theorem nativeCollar_cast_decode_amplitude {S T : Stage s j} (h : S.modes = T.modes)
    (p : NativeCollarEnergySpace T) :
    amplitude S (nativeCollarDecode S (Equiv.cast (nativeCollarEnergySpace_eq_of_modes h).symm p)) =
      amplitude T (nativeCollarDecode T p) := by
  cases S
  cases T
  change _ = _ at h
  cases h
  rfl

private theorem nativeCollar_cast_continuous {S T : Stage s j} (h : S.modes = T.modes) :
    Continuous (Equiv.cast (nativeCollarEnergySpace_eq_of_modes h).symm :
      NativeCollarEnergySpace T → NativeCollarEnergySpace S) := by
  cases S
  cases T
  change _ = _ at h
  cases h
  exact continuous_id

/-- The transported collar vanishes at the original inactive probe floor. -/
theorem registeredCorrectionCollar_inactive {J : ℝ} {a : QG.Canonical.BH.Pair J}
    (V : RegisteredFractionInstallation a s) {F : ℕ → Amp → ℝ} {order : ℕ}
    (B : NativeCollarInstallationThrough order a V F) (j : ℕ)
    (p : NativeCollarEnergySpace (nativeRadialScalarStage (V.stage j)))
    (hp : nativeCollarPower (nativeRadialScalarStage (V.stage j)) p ≤ (V.stage j).edge) :
    registeredCorrectionCollar V B j p = 0 := by
  let S := V.stage j
  let T := nativeRadialScalarStage S
  let q := Equiv.cast (nativeCollarEnergySpace_eq_of_modes (S := S) (T := T) (V.modes j)).symm p
  have hA : amplitude S (nativeCollarDecode S q) = amplitude T (nativeCollarDecode T p) :=
    nativeCollar_cast_decode_amplitude (V.modes j) p
  have hPower : nativeCollarPower S q = nativeCollarPower T p := by
    unfold nativeCollarPower
    rw [hA]
    rfl
  have h := B.inactive j 0 (Nat.zero_le order) q (hPower.trans_le hp)
  have h₀ := congrArg (fun L : NativeCollarEnergySpace S [×0]→L[ℝ] ℝ => L (fun i => Fin.elim0 i)) h
  simpa only [registeredCorrectionCollar, Function.comp_apply, iteratedFDeriv_zero_apply,
    zero_apply] using h₀

/-- Agreement of the actual quotient neighborhood survives the transport to
the same native mesh with its scalar extension. -/
theorem registeredCorrectionCollar_germ {J : ℝ} {a : QG.Canonical.BH.Pair J}
    (V : RegisteredFractionInstallation a s) {F : ℕ → Amp → ℝ} {order : ℕ}
    (B : NativeCollarInstallationThrough order a V F) (j : ℕ) (z : Amp)
    (hgerm : B.extension j =ᶠ[𝓝 (nativeCollarProjectedLabel (V.stage j) z)]
      nativeCollarLiteralQuotient (V.stage j) (F j)) :
    registeredCorrectionCollar V B j =ᶠ[𝓝 (nativeCollarProjectedLabel
      (nativeRadialScalarStage (V.stage j)) z)]
      nativeCollarLiteralQuotient (nativeRadialScalarStage (V.stage j)) (F j) := by
  let S := V.stage j
  let T := nativeRadialScalarStage S
  let e := Equiv.cast (nativeCollarEnergySpace_eq_of_modes (S := S) (T := T) (V.modes j)).symm
  have hLabel : e (nativeCollarProjectedLabel T z) = nativeCollarProjectedLabel S z :=
    nativeCollar_cast_projectedLabel (S := S) (T := T) (V.modes j)
      ((V.project j).trans (nativeRadialScalarStage_project S).symm) z
  have hCont : Tendsto e (𝓝 (nativeCollarProjectedLabel T z)) (𝓝 (nativeCollarProjectedLabel S z)) := by
    rw [← hLabel]
    exact (nativeCollar_cast_continuous (S := S) (T := T) (V.modes j)).continuousAt
  filter_upwards [hCont.eventually hgerm] with p hp
  change B.extension j (e p) = _
  rw [hp]
  unfold nativeCollarLiteralQuotient
  rw [nativeCollar_cast_decode_amplitude (S := S) (T := T) (V.modes j)]
  rfl

end QG.Scalar.Geometry
