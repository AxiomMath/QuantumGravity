import QG.Boson.Pulse.Geometry
import QG.Boson.Labels.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

noncomputable section
open Filter MeasureTheory
open scoped Topology ComplexConjugate ContDiff
namespace QG.Boson.Pulse
open ScalarModel

private def localBump (x : Space3) (ε : ℝ) (hε : 0 < ε) : ContDiffBump x where
  rIn := ε / 2
  rOut := ε
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

def evenBump (x : Space3) (ε : ℝ) (hε : 0 < ε) (k : Space3) : ℝ :=
  localBump x ε hε k + localBump x ε hε (-k)

theorem evenBump_neg (x : Space3) {ε : ℝ} (hε : 0 < ε) (k : Space3) :
    evenBump x ε hε (-k) = evenBump x ε hε k := by
  simp [evenBump, add_comm]

theorem evenBump_nonneg (x : Space3) {ε : ℝ} (hε : 0 < ε) (k : Space3) :
    0 ≤ evenBump x ε hε k :=
  add_nonneg (localBump x ε hε).nonneg (localBump x ε hε).nonneg

theorem evenBump_center_pos (x : Space3) {ε : ℝ} (hε : 0 < ε) :
    0 < evenBump x ε hε x :=
  add_pos_of_pos_of_nonneg ((localBump x ε hε).pos_of_mem_ball
    (Metric.mem_ball_self hε)) (localBump x ε hε).nonneg

theorem evenBump_ne_zero {x k : Space3} {ε : ℝ} {hε : 0 < ε}
    (h : evenBump x ε hε k ≠ 0) :
    dist k x < ε ∨ dist k (-x) < ε := by
  by_contra! hz
  exact h (by rw [evenBump, (localBump x ε hε).zero_of_le_dist hz.1,
    (localBump x ε hε).zero_of_le_dist (show ε ≤ dist (-k) x by rw [dist_neg_swap]; exact hz.2), zero_add])

private theorem evenBump_contDiff (x : Space3) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (evenBump x ε hε) := by
  exact (localBump x ε hε).contDiff.add ((localBump x ε hε).contDiff.comp contDiff_neg)

theorem evenBump_continuous (x : Space3) {ε : ℝ} (hε : 0 < ε) :
    Continuous (evenBump x ε hε) :=
  (evenBump_contDiff x hε).continuous

private theorem evenBump_compact (x : Space3) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (evenBump x ε hε) :=
  (localBump x ε hε).hasCompactSupport.add
    ((localBump x ε hε).hasCompactSupport.comp_homeomorph (Homeomorph.neg Space3))

def pulseAmplitude (x y : Space3) (ε : ℝ) (hε : 0 < ε) : Amp :=
  realAmp (fun k i j => evenBump x ε hε k * polarization k i j) (evenBump y ε hε)

theorem pulseAmplitude_real (x y : Space3) {ε : ℝ} (hε : 0 < ε) :
    RealSection (pulseAmplitude x y ε hε) := by
  refine ⟨⟨fun a => ?_, Eventually.of_forall fun k => ?_⟩, ?_⟩
  · rcases a with ⟨i, j⟩ | ⟨⟩
    · change MemLp (fun k => ((evenBump x ε hε k * polarization k i j : ℝ) : ℂ)) 2 volume
      exact (Complex.continuous_ofReal.comp ((evenBump_continuous x hε).mul
        (continuous_polarization i j))).memLp_of_hasCompactSupport
          (((evenBump_compact x hε).mul_right).comp_left Complex.ofReal_zero)
    · change MemLp (fun k => (evenBump y ε hε k : ℂ)) 2 volume
      exact (Complex.continuous_ofReal.comp (evenBump_continuous y hε)).memLp_of_hasCompactSupport
        ((evenBump_compact y hε).comp_left Complex.ofReal_zero)
  · refine ⟨fun i j => ?_, ?_, fun j => ?_⟩
    · simp [pulseAmplitude, polarization_symm k i j]
    · simp only [pulseAmplitude, realAmp_tt, ← Complex.ofReal_sum, ← Finset.mul_sum,
        polarization_trace, mul_zero, Complex.ofReal_zero]
    · simp only [pulseAmplitude, realAmp_tt, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      have hh (i : Axis) : k i * (evenBump x ε hε k * polarization k i j) =
          evenBump x ε hε k * (k i * polarization k i j) := by ring
      simp_rw [hh, ← Finset.mul_sum, polarization_transverse, mul_zero, Complex.ofReal_zero]
  · apply Eventually.of_forall
    intro k
    funext a
    rcases a with ⟨i, j⟩ | ⟨⟩
    · change conj (((evenBump x ε hε (-k) * polarization (-k) i j : ℝ) : ℂ)) = _
      simp [evenBump_neg, polarization_neg, pulseAmplitude, realAmp]
    · change conj ((evenBump y ε hε (-k) : ℂ)) = _
      simp [evenBump_neg, pulseAmplitude, realAmp]

private def fourierBump (z : Space3) (ε : ℝ) (hε : 0 < ε) : SchwartzMap Space3 ℂ :=
  ((evenBump_compact z hε).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (evenBump_contDiff z hε))

def shiftProfile (z : Space3) (ε : ℝ) (hε : 0 < ε) (k : Space3) : ℝ :=
  ‖k‖ * evenBump z ε hε k

theorem scalarShift_pulse (z : Space3) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Test, commutingShift (((0, q), 0) : Label) = realAmp 0 (shiftProfile z ε hε) := by
  have hm (k : Space3) : conj (fourierBump z ε hε (-k)) = fourierBump z ε hε k := by
    change conj ((evenBump z ε hε (-k) : ℂ)) = (evenBump z ε hε k : ℂ)
    simp [evenBump_neg]
  obtain ⟨q, hq⟩ := Labels.transformSchwartz_preimage _ hm
  refine ⟨q, ?_⟩
  have htransform (k : Space3) : transform q k = (evenBump z ε hε k : ℂ) := by
    rw [← Labels.transformSchwartz_apply, hq]
    rfl
  funext k a
  rcases a with ⟨i, j⟩ | ⟨⟩
  · change fourierSlice (0 : Slice) k (tt i j) = 0
    rw [Labels.fourierSlice_component]
    simp
  · change (‖k‖ : ℂ) * transform q k = (shiftProfile z ε hε k : ℂ)
    simp [htransform, shiftProfile]

def whiteWeight (c : Constants) (k : Space3) : ℝ := Real.sqrt (c.hbar * ‖k‖ / 2)

theorem whiteWeight_pos (c : Constants) {k : Space3} (hk : k ≠ 0) :
    0 < whiteWeight c k :=
  Real.sqrt_pos.2 (div_pos (mul_pos c.quantum (norm_pos_iff.mpr hk)) (by norm_num))

theorem whiteWeight_continuous (c : Constants) : Continuous (whiteWeight c) :=
  Real.continuous_sqrt.comp ((continuous_const.mul continuous_norm).div_const 2)

def whiteBump (c : Constants) (x : Space3) (ε : ℝ) (hε : 0 < ε) (k : Space3) : ℝ :=
  whiteWeight c k * evenBump x ε hε k

theorem whiteBump_nonneg (c : Constants) (x : Space3) {ε : ℝ} (hε : 0 < ε) (k : Space3) :
    0 ≤ whiteBump c x ε hε k :=
  mul_nonneg (Real.sqrt_nonneg _) (evenBump_nonneg x hε k)

theorem whiteBump_center_pos (c : Constants) {x : Space3} (hx : x ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : 0 < whiteBump c x ε hε x :=
  mul_pos (whiteWeight_pos c hx) (evenBump_center_pos x hε)

theorem whiteBump_continuous (c : Constants) (x : Space3) {ε : ℝ} (hε : 0 < ε) :
    Continuous (whiteBump c x ε hε) :=
  (whiteWeight_continuous c).mul (evenBump_continuous x hε)

theorem whiteBump_ne_zero {c : Constants} {x k : Space3} {ε : ℝ} {hε : 0 < ε}
    (h : whiteBump c x ε hε k ≠ 0) :
    dist k x < ε ∨ dist k (-x) < ε := by
  apply evenBump_ne_zero (hε := hε)
  intro hz
  exact h (by simp [whiteBump, hz])

theorem white_pulseAmplitude (c : Constants) (x y : Space3) {ε : ℝ} (hε : 0 < ε) :
    white c.hbar (pulseAmplitude x y ε hε) =
      realAmp (fun k i j => whiteBump c x ε hε k * polarization k i j) (whiteBump c y ε hε) := by
  funext k a
  rcases a with ⟨i, j⟩ | ⟨⟩ <;>
    simp [white, pulseAmplitude, whiteBump, whiteWeight, realAmp, mul_assoc]

theorem shiftProfile_nonneg (x : Space3) {ε : ℝ} (hε : 0 < ε) (k : Space3) :
    0 ≤ shiftProfile x ε hε k :=
  mul_nonneg (norm_nonneg _) (evenBump_nonneg x hε k)

theorem shiftProfile_center_pos {x : Space3} (hx : x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    0 < shiftProfile x ε hε x :=
  mul_pos (norm_pos_iff.mpr hx) (evenBump_center_pos x hε)

theorem shiftProfile_continuous (x : Space3) {ε : ℝ} (hε : 0 < ε) :
    Continuous (shiftProfile x ε hε) :=
  continuous_norm.mul (evenBump_continuous x hε)

end QG.Boson.Pulse
