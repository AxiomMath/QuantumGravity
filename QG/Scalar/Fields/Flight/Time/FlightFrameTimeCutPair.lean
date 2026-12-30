import QG.Scalar.Fields.Flight.Time.FlightFrameTimeFlow
import QG.Scalar.Geometry.Dirichlet.SymplecticPair

/-! Recover the physical real pairing from the scaled Fourier cutoff. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Measurements.Stations Metric
open scoped InnerProductSpace

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology frameTangentTopology

theorem flight_frame_time_cut_pair (c : Constants) (l : ℝ) (u : amplitudeSpace) {v : Amp}
    (hv : AmpCore c v) {w : Amp} (hw : ∀ k, 1 ≤ ‖k‖ → vectorField w k = v k) :
    (pairAmp (flightFrameRestore c l ((l^2 : ℝ) • u)) w).re =
      c.hbar * l^2 * (⟪ampLp (toAmp c v),flightFrameTimeCut c l u⟫_ℂ).im := by
  let r := flightFrameRestore c l ((l^2 : ℝ) • u)
  have hSupport (k : Space3) (hk : ¬ 1 ≤ ‖k‖) : r k = 0 := by
    have hOutside : k ∉ {z : Space3 | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ l^4} := fun h => hk h.1
    simp only [r, flightFrameRestore, toEnergy, weightedAmp, indicator_of_notMem hOutside,
      smul_zero]
  have hPair : pairAmp (toAmp c (vectorField w)) (toAmp c r) =
      pairAmp (toAmp c v) (toAmp c r) := by
    unfold pairAmp
    apply integral_congr_ae
    refine .of_forall fun k => ?_
    by_cases hk : 1 ≤ ‖k‖
    · simp only [toAmp, weightedAmp, hw k hk]
    · simp only [toAmp, weightedAmp, hSupport k hk, smul_zero, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero]
  have hWeighted := toAmp_vectorField_pair_im c w r
  rw [hPair, pair_re_swap w r] at hWeighted
  obtain ⟨hr, hCut⟩ := (flight_frame_time_cut c l).2 ((l^2 : ℝ) • u)
  change Amplitude (toAmp c r) at hr
  change flightFrameTimeCut c l ((l^2 : ℝ) • u) = ampLp (toAmp c r) at hCut
  rw [← ampLp_inner hv.2 hr, ← hCut, map_smul] at hWeighted
  have hInner :
      ⟪ampLp (toAmp c v),(l^2 : ℝ) • flightFrameTimeCut c l u⟫_ℂ =
      (l^2 : ℝ) • ⟪ampLp (toAmp c v),flightFrameTimeCut c l u⟫_ℂ :=
    inner_smul_right_eq_smul _ _ _
  rw [hInner, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] at hWeighted
  calc
    _ = c.hbar * (c.hbar⁻¹ * (pairAmp r w).re) := by
      rw [← mul_assoc, mul_inv_cancel₀ c.quantum.ne', one_mul]
    _ = _ := by rw [← hWeighted, ← mul_assoc]

end QG.Scalar.Fields
