import QG.Scalar.Laboratory.Newton.Flow.NewtonFreeFlight
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn

/-! The signed rotating-frame derivative and its physical label endpoints. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Canonical.BH.RegularFlow
open Canonical.SmallBranch (coordinates_congr)
open QG.Scalar.Geometry (coordinates_smul lower_X x_smul)
open QG.Scalar.Geometry.Dirichlet (coordinates_sub solves_coordinates_hasDerivAt x_sub)
open private flightTwo flightTwo_hasDerivAt flightTwo_vectorField flightTwo_coordinates
  from QG.Scalar.Fields.Peierls.WaitSecondVariation
open private toEnergy_toAmp X_ae from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private toEnergy_flight from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn

set_option autoImplicit false

theorem broad_response_rotate {r R T : ℝ} {grad : Amp → Amp} {z : Amp} {y : ℝ → Amp}
    (h : solves r grad z y R) (ht : |T| ≤ R)
    (hg : ∀ s ∈ uIcc (0:ℝ) T, X 2 (grad (y s))) (s : ℝ) (hs : s ∈ uIcc (0:ℝ) T) :
    HasDerivAt (fun q => flightTwo (T-q) (coordinates 2 (y q)))
      (flightSpeed (T-s) (coordinates 2 (grad (y s) - y s))) s := by
  have hsR : s ∈ Icc (-R) R :=
    uIcc_subset_Icc (abs_le.mp (abs_zero.le.trans ((abs_nonneg T).trans ht))) (abs_le.mp ht) hs
  have hTime := solves_coordinates_hasDerivAt h 2 s hsR
  have hPart : HasDerivAt (fun q => flightTwo (T-q)) (-flightSpeed (T-s)) s := by
    simpa only [Function.comp_def, zero_sub, neg_one_smul] using
      (flightTwo_hasDerivAt (T-s)).scomp s ((hasDerivAt_const s T).sub (hasDerivAt_id' s))
  have hd := hPart.clm_apply hTime
  have hVelocity := ((h.2 s hsR).2.2 2).1
  rw [flightTwo_vectorField (T-s) (hg s hs) hVelocity] at hd
  rw [coordinates_sub (hg s hs) ((h.2 s hsR).2.1 2), map_sub]
  simpa only [neg_apply, sub_eq_add_neg, add_comm] using hd

theorem broad_response_ends {c : Constants} {T : ℝ} {x y z : Amp}
    (hx : X 2 (toEnergy c x)) (hy : X 2 y) (hz : z =ᵐ[volume] toEnergy c x) (factor : ℝ) :
    factor • flightTwo 0 (coordinates 2 y) - factor • flightTwo T (coordinates 2 z) =
      coordinates 0 (toEnergy c (factor • (toAmp c y - freeFlight T x))) := by
  have hx₀ := (lower_X (n := 0) (by decide) hx).1
  have hy₀ := (lower_X (n := 0) (by decide) hy).1
  have hf₀ := freeFlight_X T hx₀
  rw [coordinates_congr (X_ae hx hz.symm) hx hz, flightTwo_coordinates 0 hy,
    phaseFreeFlight_zero, flightTwo_coordinates T hx, phaseFreeFlight_coordinates T hx₀,
    ← smul_sub, ← coordinates_sub hy₀ hf₀, ← coordinates_smul factor (x_sub hy₀ hf₀)]
  have hLinear : toEnergy c (factor • (toAmp c y - freeFlight T x)) =
      factor • (toEnergy c (toAmp c y) - freeFlight T (toEnergy c x)) := by
    rw [← toEnergy_flight]
    funext k
    change Real.sqrt (c.hbar * ‖k‖) • (factor • (toAmp c y k - freeFlight T x k)) =
        factor • (Real.sqrt (c.hbar * ‖k‖) • toAmp c y k -
          Real.sqrt (c.hbar * ‖k‖) • freeFlight T x k)
    rw [smul_comm (Real.sqrt (c.hbar * ‖k‖)) factor, smul_sub]
  have hEq : toEnergy c (factor • (toAmp c y - freeFlight T x)) =ᵐ[volume]
      factor • (y - freeFlight T (toEnergy c x)) := by
    rw [hLinear]
    exact ((toEnergy_toAmp c y).sub EventuallyEq.rfl).const_smul factor
  have hL := x_smul factor (x_sub hy₀ hf₀)
  exact coordinates_congr hL (X_ae hL hEq.symm) hEq.symm

end QG.Scalar.Dynamics.Radiation
