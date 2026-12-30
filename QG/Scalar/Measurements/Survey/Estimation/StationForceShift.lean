import QG.ScalarModel.Amplitudes
import QG.Boson.Free
import QG.Boson.OrdinaryLine

/-! The phase derivative in the displaced pullback of a quadrature. -/

noncomputable section

open QG.ScalarModel QG.Boson
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationForceShift {c : Constants} {x : Realized c} {w : Field x}
    (F : Sectors x.H) (hF : x.F = F.fock c.hbar)
    (V : Unitary x.H x.H) {g r f : Amp} (hg : Amplitude g) (hr : Amplitude r)
    (hf : Amplitude f)
    (hV : ∀ (t : ℝ) v, w.W (t • r) (V v) = V (x.F.D (t • g) v))
    {v z : x.H.E} (hz : Graph (w.freeΦ g).operator v z) :
    Graph (w.Φ r).operator (V (F.displacement f v))
      (V (F.displacement f (z + (2*(pairAmp f g).im : ℝ) • v))) := by
  let m : ℝ := 2 * (pairAmp f g).im
  let p (t : ℝ) : ℂ := Complex.exp (Complex.I * (t * m : ℝ))
  let U := unitaryOp ((F.displacement f).trans V)
  have hD : x.F.D = F.displacement := by rw [hF]; rfl
  rw [hD] at hV
  have hWeyl (t : ℝ) :
      F.displacement (t • g) (F.displacement f v) =
        p t • F.displacement f (F.displacement (t • g) v) := by
    have ht : Amplitude (t • g) := amplitude_smul (t : ℂ) hg
    have hp : (pairAmp f (t • g)).im = t * (pairAmp f g).im := by
      change (pairAmp f ((t : ℂ) • g)).im = _
      simp only [pair_smul_right, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
    rw [F.displacement_mul ht hf, F.displacement_mul hf ht, add_comm (t • g) f, smul_smul]
    congr 1
    rw [ordinaryPhase, ordinaryPhase, ← pair_conj f (t • g), Complex.conj_im, hp,
      ← Complex.exp_add]
    dsimp only [p, m]
    push_cast
    congr 1
    ring
  have hLine := ((w.ordinary g hg).2 v z).mpr hz
  rw [hD] at hLine
  have hp : HasDerivAt p (Complex.I * (m : ℂ)) 0 := by
    simpa [p] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const m).ofReal_comp.const_mul Complex.I).cexp
  have hp0 : p 0 = 1 := by simp [p]
  have hz0 : F.displacement ((0 : ℝ) • g) v = v := by
    rw [zero_smul, F.displacement_zero]
  have hProd : HasDerivAt (fun t => p t • F.displacement (t • g) v)
      (Complex.I • (z + m • v)) 0 := by
    have h := hp.smul hLine
    change HasDerivAt (fun t => p t • F.displacement (t • g) v)
      (p 0 • (Complex.I • z) + (Complex.I * (m : ℂ)) • F.displacement ((0:ℝ) • g) v) 0 at h
    rw [hp0, one_smul, hz0] at h
    simpa only [smul_add, ← Complex.coe_smul, smul_smul] using h
  have hMove := (U.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hProd
  change HasDerivAt (fun t => U (p t • F.displacement (t • g) v))
    (U (Complex.I • (z + m • v))) 0 at hMove
  rw [map_smul] at hMove
  apply ((w.physical r hr).2 _ _).mp
  refine hMove.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change w.W (t • r) (V (F.displacement f v)) =
    V (F.displacement f (p t • F.displacement (t • g) v))
  rw [hV, hWeyl]
  simp only [map_smul]

end QG.Scalar.Measurements.Stations
