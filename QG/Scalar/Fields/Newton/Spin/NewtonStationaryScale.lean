import QG.Scalar.Geometry.CalibrationNative.NativePositiveDilation
import QG.Scalar.Integration.Calibration.StationaryAuxiliaryDilation
import Mathlib.Topology.LocallyConstant.Basic

/-! Homogeneity of the actual reduced stationary energy along a positive scale interval. -/

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)

set_option autoImplicit false

/-- Along a smooth dilation orbit within the stationary ball, the reduced
energy scales linearly with the dilation parameter. -/
theorem newton_stationary_scale {c : Constants} (E : StationaryEnergy c)
    {y : Amp} (hy : SmoothEnergy y) {s : ℝ} (hs : 1 ≤ s)
    (hball : ∀ t ∈ Icc 1 s, inBall E.radius (dilatedEnergy t y)) :
    E.e (coordinates 2 (dilatedEnergy s y)) = s * E.e (coordinates 2 y) := by
  let I := Icc (1 : ℝ) s
  let z (t : I) := dilatedEnergy (t : ℝ) y
  let f (t : I) := E.e (coordinates 2 (z t)) / (t : ℝ)
  have hpos (t : I) : 0 < (t : ℝ) := zero_lt_one.trans_le t.property.1
  have hsmooth (t : I) : SmoothEnergy (z t) := fun m =>
    (dilatedEnergy_X_of_pos (hpos t) (hy m)).1
  have hconstrained (t : I) := E.constrained (z t) (hball t t.property) (hsmooth t)
  have haction (t : I) : E.e (coordinates 2 (z t)) = Energy.action c (z t) 0 (E.lift (z t)) :=
    (hconstrained t).2.2.1
  have hlocal : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro t
    have hsmall := E.stationaryBranch.chosen (z t) (hball t t.property) (hsmooth t)
    have hnear : Tendsto (fun u : I => (u : ℝ) / (t : ℝ) - 1) (𝓝 t) (𝓝 0) := by
      have hc : Continuous (fun u : I => (u : ℝ) / (t : ℝ) - 1) :=
        (continuous_subtype_val.div_const (t : ℝ)).sub continuous_const
      simpa only [div_self (hpos t).ne', sub_self] using hc.tendsto t
    filter_upwards [hnear.eventually (QG.Scalar.Integration.stationaryAux_dilated_eventually hsmall)] with u hu
    let L := (u : ℝ) / (t : ℝ)
    have hL : 0 < L := div_pos (hpos u) (hpos t)
    have hscale : (t : ℝ) * L = (u : ℝ) := by
      dsimp [L]
      field_simp [(hpos t).ne']
    have hz : dilatedEnergy L (z t) = z u := by
      calc
        _ = dilatedEnergy ((t : ℝ) * L) y := by
          funext k i
          simp only [z, dilatedEnergy, smul_smul, Complex.ofReal_mul]
          ring
        _ = z u := by rw [hscale]
    have hstationary : Energy.Stationary c (z u) 0 (dilatedAux L (E.lift (z t))) := by
      rw [← hz]
      exact stationary_dilated hL (hconstrained t).1
    have haux : dilatedAux L (E.lift (z t)) = E.lift (z u) := by
      apply E.stationaryBranch.unique (z u) (hball u u.property) (hsmooth u) _ hstationary
      have hratio : 1 + ((u : ℝ) / (t : ℝ) - 1) = L := by
        dsimp [L]
        ring
      simpa only [hratio, StationaryEnergy.lift] using hu
    have henergy : E.e (coordinates 2 (z u)) = L * E.e (coordinates 2 (z t)) := by
      calc
        _ = Energy.action c (z u) 0 (E.lift (z u)) := haction u
        _ = L * Energy.action c (z t) 0 (E.lift (z t)) := by
          rw [← haux, ← hz, action_dilated hL]
        _ = _ := by rw [haction t]
    dsimp only [f]
    rw [henergy]
    dsimp only [L]
    field_simp [(hpos u).ne', (hpos t).ne']
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have he := hlocal.apply_eq_of_preconnectedSpace (⟨s, hs, le_rfl⟩ : I) ⟨1, le_rfl, hs⟩
  change E.e (coordinates 2 (dilatedEnergy s y)) / s =
    E.e (coordinates 2 (dilatedEnergy 1 y)) / 1 at he
  have hone : dilatedEnergy 1 y = y := by
    funext k i
    simp [dilatedEnergy]
  rwa [hone, div_one, div_eq_iff (zero_lt_one.trans_le hs).ne', mul_comm] at he

end QG.Scalar.Fields
