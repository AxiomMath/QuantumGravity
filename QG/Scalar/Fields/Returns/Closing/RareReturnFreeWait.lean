import QG.Scalar.Fields.Returns.Closing.RareReturnWord
import QG.Scalar.Fields.Operators.Extension

/-! Exact cancellation in the freely transported closing word. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Boson

open ScalarModel Recognition QG.Spectral

private theorem flight_add (t : ℝ) (f g : Amp) :
    freeFlight t (f + g) = freeFlight t f + freeFlight t g := by
  funext k i
  simp [freeFlight, mul_add]

private theorem flight_pair (t : ℝ) (f g : Amp) :
    pairAmp (freeFlight t f) (freeFlight t g) = pairAmp f g := by
  apply integral_congr_ae
  refine ae_of_all _ fun k => Finset.sum_congr rfl fun i _ => ?_
  let q := Complex.exp (-Complex.I * ((t * ‖k‖ : ℝ) : ℂ))
  have hq : conj q * q = 1 := by
    rw [Complex.conj_mul']
    simp [q, Complex.norm_exp, Complex.mul_re]
  change conj (q * f k i) * (q * g k i) = _
  rw [map_mul, mul_mul_mul_comm, hq, one_mul]

/-- Free flight intertwines ordinary displacement on the entire Fock space. -/
theorem Sectors.free_displacement {H : Hilbert} (S : Sectors H) {h : ℝ}
    (hh : 0 < h) (t : ℝ) {f : Amp} (hf : Amplitude f) (v : H.E) :
    (S.fock h).free t (S.displacement f v) =
      S.displacement (freeFlight t f) ((S.fock h).free t v) := by
  let U := translations (S.fock h).charge h (-t, 0)
  have hU (v : H.E) : U v = (S.fock h).free t v := translations_time _ _ _
  have he : (S.displacement f).trans U = U.trans (S.displacement (freeFlight t f)) := by
    apply unitaryOnTotal S.total
    rintro ⟨g, hg⟩
    change U (S.displacement f (S.expVec g)) = S.displacement (freeFlight t f) (U (S.expVec g))
    rw [S.ordinary hf hg, map_smul, hU, hU, S.onFreeFlight hh t (amplitude_add hf hg),
      S.onFreeFlight hh t hg, S.ordinary (freeFlight_valid t hf) (freeFlight_valid t hg), flight_add]
    simp only [shiftCoeff, flight_pair]
  simpa only [LinearIsometryEquiv.trans_apply, hU] using DFunLike.congr_fun he v

/-- A freely transported closing word contains only the two Wick multipliers
and the intervening free flight. -/
theorem Shear.closing_free_wait {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) (t : ℝ) {f : Amp} (hf : Amplitude f) (v : H.E) :
    let q := freeFlight t f
    A.W S B (-q) ((S.fock c.hbar).free t (A.W S B f v)) =
      (A.twist S B (shift q)).symm ((S.fock c.hbar).free t (A.twist S B (shift f) v)) := by
  let q := freeFlight t f
  let Q := A.twist S B (shift q)
  let y := (S.fock c.hbar).free t (A.twist S B (shift f) v)
  change A.W S B (-q) ((S.fock c.hbar).free t (A.W S B f v)) = Q.symm y
  have hq : Amplitude q := freeFlight_valid t hf
  have he : A.W S B q (Q.symm y) = S.displacement q y := by
    rw [A.W_apply]
    exact congrArg (S.displacement q) (Q.apply_symm_apply y)
  rw [A.W_apply S B f, S.free_displacement c.quantum t hf]
  change A.W S B (-q) (S.displacement q y) = Q.symm y
  rw [← he]
  simpa only [neg_neg] using A.W_inv S B (amplitude_neg hq) (Q.symm y)

end QG.Boson

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

/-- Exact decomposition of the installed closing word in the cut
coordinates. The conjugated free wait gives the installed wait there.
The second summand retains its entire defect on the first kicked input. -/
theorem rareReturn_closing_installed_wait_defect {c : Constants} {x : Realized c}
    (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (T : ℝ) {L : ℝ} (hL : 0 < L)
    (b : ℝ) (v : x.H.E) :
    let t := L * T
    let g := (L * b) • dilate L (amplitude c.hbar z)
    let q := freeFlight t g
    let U := x.J.trans x.energyMap
    let F := (S.fock c.hbar).free t
    let input := A.W S B g v
    exitRun w (closingPulse c T z hz) L b (x.J v) =
      x.J ((A.twist S B (shift q)).symm (F (A.twist S B (shift g) v)) +
        A.W S B (-q) (U.symm (F (U input)) - F input)) := by
  let t := L * T
  let g := (L * b) • dilate L (amplitude c.hbar z)
  let q := freeFlight t g
  let U := x.J.trans x.energyMap
  let F := (S.fock c.hbar).free t
  let input := A.W S B g v
  have hg : Amplitude g := line_valid (dilate_valid hL hz.1) _
  have hq : Amplitude q := freeFlight_valid t hg
  have hclose : (L * b) • dilate L (-freeFlight T (amplitude c.hbar z)) = -q := by
    funext k i
    simp only [q, g, t, freeFlight, dilate, Pi.smul_apply, Pi.neg_apply, Complex.real_smul,
      norm_smul, Real.norm_of_nonneg hL.le, mul_neg, neg_mul]
    rw [show T * (L * ‖k‖) = L * T * ‖k‖ by ring]
    ring
  have hF : x.F = S.fock c.hbar := by
    rw [show x.F = x.θ.boundary.fock from rfl, hx]
    rfl
  have hWait : x.wait t (x.J input) = x.J (U.symm (F (U input))) := by
    apply x.energyMap.injective
    change x.energyMap (x.wait t (x.J input)) = U (U.symm (F (U input)))
    rw [U.apply_symm_apply, Realized.wait, ← x.C.time, x.C.translates]
    refine (transportBounded x.Q.charges (charBB c.hbar (-t, 0)) _).trans ?_
    change x.F.charge.bounded (character c.hbar (-t, 0)) (U input) = F (U input)
    exact (translations_time x.F t (U input)).trans (by rw [hF])
  change exitRun w (closingPulse c T z hz) L b (x.J v) =
    x.J ((A.twist S B (shift q)).symm (F (A.twist S B (shift g) v)) +
      A.W S B (-q) (U.symm (F (U input)) - F input))
  rw [closingPulse_exit_apply, hclose, field_action x A S B hx w hg]
  change w.W (-q) (x.wait t (x.J input)) = _
  rw [hWait, field_action x A S B hx w (amplitude_neg hq)]
  rw [← A.closing_free_wait S B t hg v]
  change x.J (A.W S B (-q) (U.symm (F (U input)))) =
    x.J (A.W S B (-q) (F input) + A.W S B (-q) (U.symm (F (U input)) - F input))
  rw [map_sub]
  congr 1
  abel

end QG.Scalar.Fields
