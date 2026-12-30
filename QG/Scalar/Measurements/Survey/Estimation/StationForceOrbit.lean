import QG.Scalar.Measurements.Survey.Estimation.PilotIdealKernel
import QG.Scalar.Measurements.Survey.Estimation.StationForceIntegral
import QG.Scalar.Measurements.Survey.Estimation.StationForceDerivative

/-! The coherent force orbit on an actual arm with its chronological phase. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition
open QG.Canonical.Stations
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open private ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false

/-- The phase-modulated vacuum column has the original, uncompressed
Stone graph at every time and the chronological phase at the stop. -/
theorem stationForceOrbit {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
    (a : QG.Canonical.Stations.Arm w L) (V : Sectors x.H) (g : ℝ → Amp)
    (hg : ∀ t, Amplitude (g t)) (hc : Continuous (stationForceVector g a.h))
    (hA : ∀ t, Stone (w.freeΦ (g t)) (fun s : ℝ => V.displacement (s • g t))) :
    let d := fun t => frameRep (stationForcePrefix g a.h a.start t)
    let U := fun j t => pilotIdealArmColumn a V (stationForcePhase g a.h a.start t) (d t) j
    (∀ t, Amplitude (d t) ∧ ampLp (d t) = stationForcePrefix g a.h a.start t) ∧
    ampLp (d a.stop) = (∫ t, stationForceVector g a.h t) ∧
    ∀ j : Fin a.P, U j a.start = V.vac ∧
      U j a.stop = pilotIdealArmColumn a V (ScalarModel.Stations.phaseSample g a.h) (d a.stop) j ∧
      ∀ t, ∃ z, Graph (w.freeΦ (g t)).operator (U j t) z ∧
        HasDerivAt (U j) ((Complex.I * ((Real.sqrt j.val * a.h t : ℝ) : ℂ)) • z) t := by
  intro d U
  obtain ⟨hPath, hStop, hPhaseStop⟩ := stationForceIntegral g a.h a.forward.le hg a.valid.2.1 hc
  have hd (t : ℝ) : Amplitude (d t) := (hPath t).1
  have hdLp (t : ℝ) : ampLp (d t) = stationForcePrefix g a.h a.start t := (hPath t).2.1
  refine ⟨fun t => ⟨hd t, hdLp t⟩, (hdLp a.stop).trans hStop, ?_⟩
  intro j
  let q : ℝ := j.val
  let k := Real.sqrt q
  let φ := stationForcePhase g a.h a.start
  let B (u : ℝ) := cis (-q * φ u)
  let W (u : ℝ) := V.displacement (k • d u) V.vac
  have hScaled (u : ℝ) : Amplitude (k • d u) := amplitude_smul (k : ℂ) (hd u)
  refine ⟨?_, ?_, ?_⟩
  · have hStartAmp : d a.start =ᵐ[volume] (0 : Amp) := by
      dsimp only [d, stationForcePrefix]
      rw [intervalIntegral.integral_same]
      exact realFrame_rep_zero
    have hScaledStart : k • d a.start =ᵐ[volume] (0 : Amp) := by
      filter_upwards [hStartAmp] with u hu
      change k • d a.start u = (0 : Amp) u
      simp only [hu, Pi.zero_apply, smul_zero]
    change B a.start • W a.start = V.vac
    simp only [B, φ, stationForcePhase, intervalIntegral.integral_same, mul_zero, cis,
      Complex.ofReal_zero, Complex.exp_zero, one_smul, W,
      V.displacement_congr (hScaled a.start) zero_amplitude hScaledStart, V.displacement_zero]
  · change pilotIdealArmColumn a V (φ a.stop) (d a.stop) j = _
    rw [show φ a.stop = ScalarModel.Stations.phaseSample g a.h from hPhaseStop]
  · intro t
    let r := k * a.h t
    let η := (pairAmp (g t) (d t)).im
    let θ := (pairAmp (g t) (k • d t)).im
    have hAmpDeriv : HasDerivAt (fun u => ampLp (d u)) (a.h t • ampLp (g t)) t := by
      rw [show (fun u => ampLp (d u)) = stationForcePrefix g a.h a.start from funext hdLp]
      change HasDerivAt (stationForcePrefix g a.h a.start) (stationForceVector g a.h t) t
      exact (hPath t).2.2.1
    have hScaledDeriv : HasDerivAt (fun u => ampLp (k • d u)) (r • ampLp (g t)) t := by
      have h := hAmpDeriv.const_smul k
      change HasDerivAt (fun u => k • ampLp (d u)) _ t at h
      simpa only [ampLp_real_smul (hd _), smul_smul, r] using h
    obtain ⟨y, hy, hW⟩ := stationForceDerivative V (hg t) (hA t) hScaled hScaledDeriv
    change Graph (w.freeΦ (g t)).operator (W t) y at hy
    change HasDerivAt W ((Complex.I * (r : ℂ)) • (y + θ • W t)) t at hW
    have hPhase : HasDerivAt φ (a.h t * η) t := by
      simpa only [φ, η, stationForceVector, inner_smul_left, Complex.conj_ofReal,
        ← hdLp t, ampLp_inner (hg t) (hd t), Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero] using (hPath t).2.2.2
    have hB : HasDerivAt B (B t * (Complex.I * ((-q * (a.h t * η) : ℝ) : ℂ))) t := by
      simpa only [B, cis] using ((hPhase.const_mul (-q)).ofReal_comp.const_mul Complex.I).cexp
    have hPair : θ = k * η := by
      change (pairAmp (g t) ((k : ℂ) • d t)).im = _
      simp only [pair_smul_right, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, η]
    have hSquare : k * k = q := Real.mul_self_sqrt (Nat.cast_nonneg j.val)
    have hPairScale : r * θ = q * (a.h t * η) := by
      rw [hPair, show r * (k * η) = (k * k) * (a.h t * η) by dsimp only [r]; ring, hSquare]
    have hCancel : B t * (Complex.I * (r : ℂ) * (θ : ℂ)) +
        B t * (Complex.I * ((-q * (a.h t * η) : ℝ) : ℂ)) = 0 := by
      rw [mul_assoc Complex.I, ← Complex.ofReal_mul, hPairScale, neg_mul,
        Complex.ofReal_neg, mul_neg, mul_neg, add_neg_cancel]
    refine ⟨B t • y, graphMem.mpr ((w.freeΦ (g t)).operator.graph.smul_mem (B t)
      (graphMem.mp hy)), ?_⟩
    have hProd := hB.smul hW
    change HasDerivAt (U j) _ t at hProd
    refine hProd.congr_deriv ?_
    calc
      _ = (B t * (Complex.I * (r : ℂ))) • y +
          (B t * (Complex.I * (r : ℂ) * (θ : ℂ)) +
            B t * (Complex.I * ((-q * (a.h t * η) : ℝ) : ℂ))) • W t := by
        simp only [← Complex.coe_smul, smul_add, smul_smul, add_smul, add_assoc, mul_assoc]
      _ = _ := by
        rw [hCancel, zero_smul, add_zero, mul_comm (B t), ← smul_smul]

end QG.Scalar.Measurements.Stations
