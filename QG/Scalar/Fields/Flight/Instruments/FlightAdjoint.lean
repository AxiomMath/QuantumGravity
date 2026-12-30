import QG.Scalar.Fields.Reconstruction.CausalPhysicalWord
import QG.Scalar.Measurements.NullFaces.Operators.FaceEquivalence
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane

noncomputable section

open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical.Null Boson Recognition QG.Scalar.Laboratory Witness
open Geometry.DifferenceProof (mapValid)

open private adjoint_unitaryOp pullOp_adjoint dilate_neg_label mapNegative
  from QG.Scalar.Fields.Reconstruction.CausalPhysicalWord
open private flightUnitary from QG.Scalar.Measurements.NullFaces.Operators.FaceEquivalence

set_option autoImplicit false

/-- Reversing the physical label takes the adjoint of the pulled letter,
including its scalar phase. -/
theorem flight_negative_pull {c : Constants} {x : Realized c} (w : Field x)
    {l : ℝ} (hl : 0 < l) (z : Label) (t : ℝ) {a f : Amp}
    (ha : Amplitude a) (hf : Amplitude f) :
    (cis (-2*l*(pairAmp a f).im) •
        (faceFlight w z l t).pull (unitaryOp (w.W (dilate l f)))).adjoint =
      cis (-2*l*(pairAmp a (-f)).im) •
        (faceFlight w z l t).pull (unitaryOp (w.W (dilate l (-f)))) := by
  have hPair : pairAmp a (-f) = -pairAmp a f := by
    have h := pair_add_right hf (amplitude_neg hf) ha
    rw [add_neg_cancel, show pairAmp a 0 = 0 by simp [pairAmp]] at h
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using h.symm)
  simp only [faceFlight, rotationPull]
  rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
    pullOp_adjoint, ← field_unitaryOp_neg w (dilate_valid hl hf), dilate_neg_label]
  congr 1
  simp [cis, ← Complex.exp_conj, hPair, mul_neg, map_ofNat]

/-- The inverse tangent reverses labels almost everywhere, which suffices
for the ordinary displacement adjoint. -/
theorem flight_negative_target {c : Constants} {x : Realized c} {S : Sectors x.H}
    (hF : x.F = S.fock c.hbar) (R : Tangent) {f : Amp} (hf : Amplitude f) :
    (unitaryOp (x.F.D (R.inverse f))).adjoint = unitaryOp (x.F.D (R.inverse (-f))) := by
  have hInv := mapValid R.continuous.2 hf
  have hInvNeg := mapValid R.continuous.2 (amplitude_neg hf)
  rw [hF]
  change (unitaryOp (S.displacement (R.inverse f))).adjoint =
    unitaryOp (S.displacement (R.inverse (-f)))
  rw [adjoint_unitaryOp, S.displacement_symm hInv,
    S.displacement_congr hInvNeg (amplitude_neg hInv) (mapNegative R.continuous.2 hf)]

/-- The error on the physical return can be transported between incident
vectors using the two isometries. -/
theorem flight_error_lipschitz {c : Constants} {x : Realized c} (w : Field x)
    (l : ℝ) (z : Label) (t : ℝ) (a f : Amp) (R : Tangent) (v u : x.H.E) :
    let W := cis (-2*l*(pairAmp a f).im) •
      (faceFlight w z l t).pull (unitaryOp (w.W (dilate l f)))
    let D := x.F.D (R.inverse f)
    ‖W v - D v‖ ≤ ‖W u - D u‖ + 2 * ‖v-u‖ := by
  intro W D
  let U := flightUnitary w z l t
  have hW (y : x.H.E) : ‖W y‖ = ‖y‖ := by
    dsimp only [W]
    rw [faceFlight, rotationPull]
    change ‖cis (-2*l*(pairAmp a f).im) • U.symm (w.W (dilate l f) (U y))‖ = ‖y‖
    rw [norm_smul, Barriers.norm_cis, one_mul, U.symm.norm_map, (w.W (dilate l f)).norm_map,
      U.norm_map]
  have hShift : W v - D v = (W u - D u) + (W (v-u) - D (v-u)) := by
    rw [map_sub, map_sub]
    abel
  calc
    ‖W v - D v‖ ≤ ‖W u - D u‖ + ‖W (v-u) - D (v-u)‖ := by
      rw [hShift]
      exact norm_add_le _ _
    _ ≤ ‖W u - D u‖ + (‖W (v-u)‖ + ‖D (v-u)‖) :=
      add_le_add_right (norm_sub_le _ _) _
    _ = ‖W u - D u‖ + 2 * ‖v-u‖ := by
      rw [hW, D.norm_map, two_mul]

end QG.Scalar.Fields
