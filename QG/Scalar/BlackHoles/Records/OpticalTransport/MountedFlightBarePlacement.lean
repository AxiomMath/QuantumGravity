import QG.Scalar.BlackHoles.Records.Outgoing.HousingContactBareGraph
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOccupationError
import QG.Scalar.BlackHoles.Records.Outgoing.PostdriveBodyContact

/-! The placed bare generator on flight rows with arbitrary mounted field
occupation and their original stock, spectators, and rotor. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank

open private kit_free_factor field_wait_deriv_zero forward_zero_apply rotorWait_path_deriv_iff
  from QG.Scalar.BlackHoles.Records.Histories.LoadedEntranceGraph
open private pair_hasDerivAt from QG.Scalar.BlackHoles.Records.Histories.PoweredBlankEntrance
open private housing_field_clock_scale from QG.Scalar.BlackHoles.Records.Outgoing.HousingContactBareGraph
open private placedSplit from QG.Scalar.BlackHoles.Records.Outgoing.InstalledPinControl
open private forward_one_hasDerivAt from QG.Scalar.BlackHoles.Records.Outgoing.PostdriveBodyContact

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

/-- The original placed flight product has the exact bare image given by
the physical field mass, stock charge, and placed rotor graphs. -/
theorem placedFlight_bare_of_graph (pose : Frame E) {v v' : x.H.E}
    {u u' : E.internal.E} (y : E.frame.body.E) {w : E.kit.H.E}
    (hv : Graph (housingMassSpectrum x).operator v v')
    (hu : Graph E.charges.operator u u')
    (hw : HasDerivAt (fun q : ℝ => placedRotorWait E q (placed E v u y)) (-Complex.I • w) 0) :
    HasDerivAt (fun q : ℝ => E.kit.free (c.length * q) (placed E v u y))
      (-Complex.I • (placed E v' u y + placed E v u' y + w)) 0 := by
  let F q := placed E (x.wait (c.length * q) v) (E.charges.bounded (forward 1 q) u) y
  let A := pairWith E.extras y
  let B := pairWith E.kit.split (A u)
  let L := pairWith (swapLegs E.kit.split) v
  have hfield : HasDerivAt (fun q : ℝ => x.wait (c.length * q) v) (-Complex.I • v') 0 := by
    have h := field_wait_deriv_zero ((housingMassSpectrum_graph x _ _).mp hv)
    rwa [Complex.coe_smul, smul_smul, housing_field_clock_scale c, one_smul] at h
  have hstock := (spectral_forward_hasDerivAt_zero_iff E.charges u u').mpr hu
  have hprod := pair_hasDerivAt E.kit.split hfield
    ((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hstock)
  have hplaced := (E.placed.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    0 hprod
  have hzero : x.wait (c.length * 0) v = v := by
    simp only [Realized.wait, x.D.wait, mul_zero, forwardWave, neg_zero, zero_div, waveZero, boundedOne]
  simp only [Function.comp_def, hzero, forward_zero_apply] at hplaced
  change HasDerivAt F (E.placed (L (A (-Complex.I • u')) + B (-Complex.I • v'))) 0 at hplaced
  simp only [map_add, map_smul, ← smul_add] at hplaced
  rw [add_comm (E.placed (L (A u')))] at hplaced
  have hF0 : F 0 = placed E v u y := by simp only [F, hzero, forward_zero_apply]
  have h := (rotorWait_path_deriv_iff E hplaced).mpr (by rwa [hF0])
  rw [← smul_add] at h
  change HasDerivAt (fun q => placedRotorWait E q (F q))
    (-Complex.I • (placed E v' u y + placed E v u' y + w)) 0 at h
  convert h using 1
  funext q
  let : IsProbabilityMeasure E.frame.μ := E.frame.uniform.1
  have hp : ∀ᵐ b ∂(volume.prod E.frame.μ), ∀ v,
      poseOp x b (pose.rotation b.2) (x.wait (c.length * q) v) =
        x.wait (c.length * q) (poseOp x b (pose.rotation b.2) v) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae pose.rotations] with b hb
    exact pose_wait_commutes b (pose.rotation b.2) hb (c.length * q)
  rw [kit_free_factor, placed, placed_fieldStock_pair pose _ _ hp]
  rfl

/-- The common physical pin is subtracted from the bare flight rows.
The placed mass residual has the same relative norm as the field
residual, for any occupied stock and rotor, including zero columns. -/
theorem placedFlight_bare_with_pin (pose : Frame E) (pin : Op x.H)
    {v image ideal : x.H.E} {u u' : E.internal.E} (y : E.frame.body.E) {w : E.kit.H.E}
    (hv : Graph (housingMassSpectrum x).operator v image)
    (hu : Graph E.charges.operator u u')
    (hw : HasDerivAt (fun q : ℝ => placedRotorWait E q (placed E v u y)) (-Complex.I • w) 0)
    {ε : ℝ} (hε : ‖image - (ideal - pin v)‖ ≤ ε * ‖v‖) :
    let ψ := placed E v u y
    let bare := placed E ideal u y + placed E v u' y + w
    ∃ e, HasDerivAt (fun q : ℝ => E.kit.free (c.length * q) ψ)
        (-Complex.I • (bare - (placedSplit E).left.pull pin ψ + e)) 0 ∧
      ‖e‖ ≤ ε * ‖ψ‖ := by
  let err := placed E (image - (ideal - pin v)) u y
  let A := pairWith (placedSplit E) (E.extras.pair u y)
  refine ⟨err, ?_, ?_⟩
  · have he : placed E ideal u y + placed E v u' y + w -
        (placedSplit E).left.pull pin (placed E v u y) + err =
        placed E image u y + placed E v u' y + w := by
      have hp : (placedSplit E).left.pull pin (placed E v u y) = placed E (pin v) u y :=
        (placedSplit E).first pin v (E.extras.pair u y)
      rw [hp]
      change A ideal + _ + w - A (pin v) + A (image - (ideal - pin v)) = A image + _ + w
      simp only [map_sub]
      abel
    rw [he]
    exact placedFlight_bare_of_graph pose y hv hu hw
  · change ‖(placedSplit E).pair (image - (ideal - pin v)) (E.extras.pair u y)‖ ≤
      ε * ‖(placedSplit E).pair v (E.extras.pair u y)‖
    simp only [pairNorm]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hε (mul_nonneg (norm_nonneg u) (norm_nonneg y))

/-- For any reached port configuration, the bare stock graph image is
the original occupation price plus the transported spectator charge. -/
theorem placedFlight_stock_graph {F : Barrier} {s₀ : ℕ} {t : Schedule F d R s₀}
    {T : Ports E t} (Z : PortBank T) (a b : Bool) (n : PortOccupations t)
    {u u' : Z.spectators.E} (h : Graph Z.spectatorCharge.operator u u') :
    let P := Z.sector a b n
    Graph E.charges.operator (P u) (stockPrice t b n • P u + P u') := by
  dsimp only
  let P := Z.sector a b n
  let e := stockPrice t b n
  apply (spectral_forward_hasDerivAt_zero_iff E.charges _ _).mp
  simp_rw [Z.energy]
  have hwait := (spectral_forward_hasDerivAt_zero_iff Z.spectatorCharge _ _).mpr h
  have hs := (P.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hwait
  change HasDerivAt (fun s => P (Z.spectatorCharge.bounded (forward 1 s) u)) (P (-Complex.I • u')) 0 at hs
  have hd := (forward_one_hasDerivAt e 0).smul hs
  have h0 : forward 1 0 e = 1 := by simp [forward]
  simp only [h0, mul_one, one_smul, forward_zero_apply, map_smul] at hd
  rw [smul_add, ← Complex.coe_smul, smul_smul, add_comm]
  exact hd

end QG.Scalar.Records
