import QG.Scalar.Laboratory.Resets.JoinedCubicMultiplier

/-! The installed memory packet and the field vacuum in every joined prefix. -/

noncomputable section
open Filter MeasureTheory
namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Oscillator Approximation Recognition Witness
open private vacConst coordinateVacuum_ae resetMultiplier resetMultiplier_temperate gaussian_ne
  from QG.Scalar.Laboratory.Resets.PathResetProfile
open private lpPair joinedMemoryCoord unjoinIso gaussian_unjoin vacScale pair_eq_vacScale_lpPair lpPair_ae
  joinedFieldCoord_qmp joinedMemoryCoord_qmp from QG.Scalar.Laboratory.Resets.JoinedCubicMultiplier
open private pathPacketProfile pathPacketProfile_memLp from QG.Scalar.Laboratory.Paths.PathPacket

variable {c : Constants} {l : Layout} {r : ℝ}

private def memoryProjection (n : ℕ) : Coord (n+4) →L[ℝ] Coord 4 :=
  (WithLp.sndL 2 ℝ (Coord n) (Coord 4)).comp (unjoinIso n 4).toContinuousLinearEquiv.toContinuousLinearMap

/-- The same installed reset input has a Schwartz representative of every
finite field-vacuum prefix with the same four memory coordinates. -/
def pathResetPrefixSchwartz (n : ℕ) (R : Reset l r c) : SchwartzMap (Coord (n+4)) ℂ :=
  (vacScale n 4 * vacConst n) •
    SchwartzMap.smulLeftCLM ℂ (resetMultiplier R ∘ memoryProjection n) (schwartzRealize one_pos 1)

private theorem pathResetPrefixSchwartz_apply (n : ℕ) (R : Reset l r c) (x : Coord (n+4)) :
    pathResetPrefixSchwartz n R x =
      vacScale n 4 * ((vacConst n * gaussian 1 (joinedFieldCoord x)) * pathPacketProfile R (joinedMemoryCoord x)) := by
  have h := (resetMultiplier_temperate R).comp (memoryProjection n).hasTemperateGrowth
  rw [pathResetPrefixSchwartz, smul_apply, SchwartzMap.smulLeftCLM_apply_apply h,
    schwartzRealize_apply, realize_one, smul_eq_mul, smul_eq_mul, gaussian_unjoin]
  change vacScale n 4 * vacConst n * ((pathPacketProfile R (joinedMemoryCoord x) *
    (gaussian 1 (joinedMemoryCoord x))⁻¹) * (gaussian 1 (joinedFieldCoord x) * gaussian 1 (joinedMemoryCoord x))) = _
  field_simp [gaussian_ne]

/-- The representative is the actual joined vector in any split with the
normalized vacuum and Weyl laws of the original coordinates. -/
theorem pathResetPrefixInput_schwartz {n : ℕ} (R : Reset l r c)
    (J : Split (oscillatorSpace n) pathMemory (oscillatorSpace (n+4)))
    (hV : J.pair (coordinateVacuum n) (coordinateVacuum 4) = coordinateVacuum (n+4))
    (hW : ∀ (q p : Coord n) (u v : Coord 4),
      J.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
        J.right.pull (unitaryOp (H := oscillatorSpace 4) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (n+4)) (weylCoord 1 (joinCoord q u) (joinCoord p v))) :
    J.pair (coordinateVacuum n) (pathPacketVector R) = (pathResetPrefixSchwartz n R).toLp 2 volume := by
  erw [pair_eq_vacScale_lpPair J hV hW (coordinateVacuum n) (pathPacketVector R)]
  apply Lp.ext
  let g : Osc n := coordinateVacuum n
  let v : Osc 4 := pathPacketVector R
  have hL := (coordinateVacuum_ae n).comp_tendsto (joinedFieldCoord_qmp n 4).tendsto_ae
  have hv : ⇑v =ᵐ[volume] pathPacketProfile R := (pathPacketProfile_memLp R).coeFn_toLp
  have hR := hv.comp_tendsto (joinedMemoryCoord_qmp n 4).tendsto_ae
  filter_upwards [Lp.coeFn_smul (vacScale n 4) (lpPair g v), lpPair_ae g v,
    (pathResetPrefixSchwartz n R).coeFn_toLp 2 volume, hL, hR] with x h₁ h₂ h₃ h₄ h₅
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₄ h₅
  change (vacScale n 4 • lpPair g v) x = ((pathResetPrefixSchwartz n R).toLp 2 volume) x
  rw [h₁, h₂, h₃, h₄, h₅, pathResetPrefixSchwartz_apply]

end QG.Scalar.Laboratory
