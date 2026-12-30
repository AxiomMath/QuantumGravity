import QG.Scalar.Measurements.Stations.Rays.StationCutBounds
import QG.Scalar.Measurements.Stations.Rays.StationCutOperator
import QG.Scalar.Fields.Flight.Optics.FlightProbeTransport

/-! Transport at energy order through the common Cauchy cut. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry Fields QG.Scalar.Laboratory

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

variable {c : Constants} {b d M : ℝ} {hb : 0 < b} {hd : 0 < d}
    {a : Bool} {S : Finset ModeIndex} {P : Finset StationPolarIndex}


local notation "Flat" => StationCutJoined hd false S P
local notation "Curved" => StationCutJoined hb true S P

private theorem cutComposition {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : amplitudeSpace →L[ℝ] E) (L : E ≃L[ℝ] F) (U : F →L[ℝ] amplitudeSpace)
    {A K B : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hr : ∀ x, ‖R x‖ ≤ A * ‖x‖) (hl : ∀ z, ‖L z‖^2 ≤ K * ‖z‖^2)
    (hu : ∀ z, ‖U z‖ ≤ B * ‖z‖) :
    ∃ T : Amp → Amp, BoundedReal T ∧
      (∀ f, Amplitude f → normAmp (T f) ≤ A * B * Real.sqrt K * normAmp f) ∧
      ∀ f (hf : Amplitude f), T f = frameRep (U (L (R (amplitudePoint hf)))).val := by
  apply stationCutOperator (U.comp (L.toContinuousLinearMap.comp R))
  intro x
  have hL : ‖L (R x)‖ ≤ Real.sqrt K * ‖R x‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt hK]
    exact hl _
  calc
    ‖U (L (R x))‖ ≤ B * ‖L (R x)‖ := hu _
    _ ≤ B * (Real.sqrt K * (A * ‖x‖)) :=
      mul_le_mul_of_nonneg_left (hL.trans
        (mul_le_mul_of_nonneg_left (hr _) (Real.sqrt_nonneg _))) hB
    _ = A * B * Real.sqrt K * ‖x‖ := by ring

/-- The flat and true restrictions can be constructed separately. The
same equivalence L transports the probes, the two transposes and the
specified compact cap. -/
theorem stationCutMatch {X : Amp → Flat} {Y : Amp → Curved} {N K : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hX : StationCutBounds c M X) (hY : StationCutBounds c N Y)
    (L : Flat ≃L[ℝ] Curved)
    (hl : ∀ z, ‖L z‖^2 ≤ K * ‖z‖^2) (hr : ∀ w, ‖L.symm w‖^2 ≤ K * ‖w‖^2)
    (hSkew : ∀ z w, stationJoinedForm (L z) (L w) = stationJoinedForm z w)
    (z : Flat) (hz : z.val.2 = 0) (hz' : (L z).val.2 = 0)
    {g : Amp} (hg : Amplitude g) {r : Amp → ℝ}
    (hx : ∀ f, Annular f → stationJoinedForm (X f) z = -2 * (pairAmp f g).im)
    (hy : ∀ f, Annular f → stationJoinedForm (Y f) (L z) = -2 * r f) :
    FlightEnergyMatch c (M * N * Real.sqrt K) g r := by
  obtain ⟨R,E,hR,hE,xRead,xPair,xInv⟩ := hX.operators hM
  obtain ⟨Q,D,hQ,hD,yRead,yPair,yInv⟩ := hY.operators hN
  let flatSpace : NormedSpace ℝ (Flat) := Submodule.normedSpace (stationCutCollar hd false S P)
  let curvedSpace : NormedSpace ℝ (Curved) := Submodule.normedSpace (stationCutCollar hb true S P)
  obtain ⟨T,hT,hTB,hTrep⟩ := @cutComposition (Flat) (Curved) _ flatSpace _ curvedSpace
    R L D M K N hN hK hR hl hD
  obtain ⟨U,hU,hUB,hUrep⟩ := @cutComposition (Curved) (Flat) _ curvedSpace _ flatSpace
    Q L.symm E N K M hM hK hQ hr hE
  rw [mul_comm N M] at hUB
  have h₂ : (-2:ℝ) ≠ 0 := by norm_num
  obtain ⟨he,heq⟩ := stationCutIdentify c (y := E z) hg fun f hf =>
    mul_left_cancel₀ h₂ ((xRead z f hf).symm.trans (hx f hf))
  have hValue : T (toEnergy c g) = frameRep (D (L z)).val := by
    rw [hTrep _ he,heq,xInv z hz]
  refine ⟨T,U,hT,hU,hTB,hUB,?_,?_,?_⟩
  · intro v w hv hw
    let x := R (amplitudePoint hv.1)
    let y := Q (amplitudePoint hw.1)
    have he : stationJoinedForm y (L x) = -stationJoinedForm x (L.symm y) := by
      rw [stationJoinedSkew,← hSkew x (L.symm y),L.apply_symm_apply]
    have left := yPair (L x) w hw
    have right := xPair (L.symm y) v hv
    rw [hTrep v hv.1,hUrep w hw.1,← pair_conj (toAmp c w),Complex.conj_im]
    change -(pairAmp (toAmp c w) (toAmp c (frameRep (D (L x)).val))).im =
      (pairAmp (toAmp c v) (toAmp c (frameRep (E (L.symm y)).val))).im
    change stationJoinedForm y (L x) = _ at left
    change stationJoinedForm x (L.symm y) = _ at right
    linarith only [left,right,he]
  · rw [hValue]
    obtain ⟨hRep,hPoint⟩ := flight_frame_rep (D (L z))
    rw [hUrep _ hRep,hPoint,yInv _ hz',L.symm_apply_apply,← heq]
    exact frameRep_ampLp he
  · intro f hf
    rw [hValue]
    exact mul_left_cancel₀ h₂ ((hy f hf).symm.trans (yRead (L z) f hf))

end QG.Scalar.Measurements.Stations
