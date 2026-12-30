import QG.Scalar.Integration.Calibration.RegisteredSignedCharge
import QG.Recognition.Amplification

/-! Removing the four late factors by symmetry of the actual energy graph. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Recognition
open QG.Spectral (symmetricOfSelfAdjoint symmetricPair)
open Canonical.BH.Calibration
open private densityColumns from QG.Scalar.Integration.Calibration.CalibrationStaticGraph

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem energy_cross_price {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (u v z w : X) (hCross : ⟪w, u⟫_ℂ = ⟪v, z⟫_ℂ) (hSelf : ⟪w, v⟫_ℂ = ⟪v, w⟫_ℂ) :
    |(⟪u, z⟫_ℂ).re - (⟪v, w⟫_ℂ).re| ≤ ‖u - v‖ * (‖z‖ + ‖w‖) := by
  have h : ⟪u, z⟫_ℂ - ⟪v, w⟫_ℂ = ⟪u - v, z⟫_ℂ + ⟪w, u - v⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right, hCross, hSelf, sub_add_sub_cancel]
  rw [← Complex.sub_re, h, mul_add, mul_comm _ ‖w‖]
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans
    (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)))

variable {H : Hilbert}

/-- Both spectral products act on the same input. Their difference
on this input is paired with the two graph prices, even when the
unbounded energy is large on each column. -/
theorem calibrationGraph_input_price (E : Spectrum H) (U V : Unitary H H)
    (u z w : H.E) (hz : Graph E.operator (U u) (U z)) (hw : Graph E.operator (V u) (V w)) :
    |(⟪u, z⟫_ℂ).re - (⟪u, w⟫_ℂ).re| ≤ ‖U u - V u‖ * (‖z‖ + ‖w‖) := by
  have h := symmetricOfSelfAdjoint (E.real id measurable_id)
  have hBound := energy_cross_price (U u) (V u) (U z) (V w) (symmetricPair h hw hz)
    (symmetricPair h hw hw)
  simpa only [U.inner_map_map, V.inner_map_map, U.norm_map, V.norm_map] using hBound

private theorem column_inner_unitary (U : Unitary H H) (u z : Idle H ℕ) :
    ⟪amplify ℕ (unitaryOp U) u, amplify ℕ (unitaryOp U) z⟫_ℂ = ⟪u, z⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr (fun j => U.inner_map_map (u j) (z j))

/-- The mixed-state version uses the square-summed input discrepancy.
It needs no uniform norm estimate over the individual density indices. -/
theorem calibrationGraph_columns_price (E : Spectrum H) (U V : Unitary H H)
    (u z w : Idle H ℕ)
    (hz : ∀ j, Graph E.operator (U (u j)) (U (z j)))
    (hw : ∀ j, Graph E.operator (V (u j)) (V (w j))) :
    |(⟪u, z⟫_ℂ).re - (⟪u, w⟫_ℂ).re| ≤
      ‖amplify ℕ (unitaryOp U) u - amplify ℕ (unitaryOp V) u‖ * (‖z‖ + ‖w‖) := by
  let U' := amplify ℕ (unitaryOp U)
  let V' := amplify ℕ (unitaryOp V)
  have h := symmetricOfSelfAdjoint (E.real id measurable_id)
  have hCross : ⟪V' w, U' u⟫_ℂ = ⟪V' u, U' z⟫_ℂ := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    exact tsum_congr (fun j => symmetricPair h (hw j) (hz j))
  have hSelf : ⟪V' w, V' u⟫_ℂ = ⟪V' u, V' w⟫_ℂ := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    exact tsum_congr (fun j => symmetricPair h (hw j) (hw j))
  have hBound := energy_cross_price _ _ _ _ hCross hSelf
  rw [show ⟪U' u, U' z⟫_ℂ = _ from column_inner_unitary U u z,
    show ⟪V' u, V' w⟫_ℂ = _ from column_inner_unitary V u w,
    show ‖U' z‖ = ‖z‖ from amplifyUnit U _, show ‖V' w‖ = ‖w‖ from amplifyUnit V _] at hBound
  exact hBound

variable {c : Constants} {x : Realized c}

/-- The part acting immediately after the physical cut Weyl. -/
def registeredLateProduct (F : Factors x) : Unitary x.H x.H :=
  ((F.emission.trans F.occupied).trans F.clockRotation.symm).trans F.binding

/-- The non-cancelling principal part of the charge map. -/
def registeredPrincipalProduct (F : Factors x) : Unitary x.H x.H :=
  (F.placement.trans F.regular).trans F.radial

theorem registeredProduct_split (F : Factors x) :
    registeredSpectralProduct F = (registeredLateProduct F).trans (registeredPrincipalProduct F) :=
  rfl

theorem registeredPrincipal_graphControl (F : Factors x) (h : Canonical.FactorBounds F) :
    GraphControl x.F.energy (registeredPrincipalProduct F) :=
  Canonical.graphControl_trans (Canonical.graphControl_trans
    (h F.placement (by simp)).1 (h F.regular (by simp)).1) (h F.radial (by simp)).1

/-- A late displacement price on the actual physically prepared
density. The norm sums over all original columns. -/
def calibrationLateRms (F : Factors x) (U : Unitary x.H x.H) (ρ : State x.H) : ℝ :=
  let u := densityColumns (inFrame U ρ)
  ‖amplify ℕ (unitaryOp (registeredLateProduct F)) u - u‖

theorem calibrationLate_moved_price (F : Factors x) (U : Unitary x.H x.H)
    (ρ : State x.H) (z y : Idle x.H ℕ)
    (hz : let W := U.trans (registeredSpectralProduct F)
      ∀ j, Graph x.F.energy.operator (W (ρ.vec j)) (W (z j)))
    (hy : let V := U.trans (registeredPrincipalProduct F)
      ∀ j, Graph x.F.energy.operator (V (ρ.vec j)) (V (y j))) :
    |(⟪densityColumns ρ, z⟫_ℂ).re - (⟪densityColumns ρ, y⟫_ℂ).re| ≤
      calibrationLateRms F U ρ * (‖z‖ + ‖y‖) := by
  let P := registeredPrincipalProduct F
  let W := U.trans (registeredSpectralProduct F)
  let V := U.trans P
  let u := densityColumns ρ
  let v := densityColumns (inFrame U ρ)
  let a := amplify ℕ (unitaryOp (registeredLateProduct F)) v
  have hEq : amplify ℕ (unitaryOp W) u - amplify ℕ (unitaryOp V) u =
      amplify ℕ (unitaryOp P) (a - v) := by
    rw [map_sub]
    rfl
  have h := calibrationGraph_columns_price x.F.energy W V u z y hz hy
  rw [hEq, show ‖amplify ℕ (unitaryOp P) (a - v)‖ = ‖a - v‖ from amplifyUnit P _] at h
  exact h

theorem calibrationLate_fresh_price (F : Factors x) (U : Unitary x.H x.H)
    (v u : x.H.E)
    (hv : let W := U.trans (registeredSpectralProduct F)
      Graph x.F.energy.operator (W x.F.o) (W v))
    (hu : let V := U.trans (registeredPrincipalProduct F)
      Graph x.F.energy.operator (V x.F.o) (V u)) :
    |(⟪x.F.o, v⟫_ℂ).re - (⟪x.F.o, u⟫_ℂ).re| ≤
      ‖registeredLateProduct F (U x.F.o) - U x.F.o‖ * (‖v‖ + ‖u‖) := by
  let P := registeredPrincipalProduct F
  have h := calibrationGraph_input_price x.F.energy (U.trans (registeredSpectralProduct F))
    (U.trans P) x.F.o v u hv hu
  change _ ≤ ‖P (registeredLateProduct F (U x.F.o)) - P (U x.F.o)‖ * _ at h
  rw [← map_sub, P.norm_map] at h
  exact h

end QG.Scalar.Integration
