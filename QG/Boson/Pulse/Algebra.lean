import QG.Boson.PlaneSquare.Geometry
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import QG.Boson.Products

noncomputable section
open MeasureTheory
open scoped Topology
namespace QG.Boson.Pulse
open ScalarModel

def realAmp (T : Space3 → Axis → Axis → ℝ) (s : Space3 → ℝ) : Amp :=
  fun p a => Sum.elim (fun ij : Axis × Axis => ((T p ij.1 ij.2 : ℝ) : ℂ))
    (fun _ => (s p : ℂ)) a

@[simp] theorem realAmp_tt (T : Space3 → Axis → Axis → ℝ) (s : Space3 → ℝ)
    (p : Space3) (i j : Axis) : realAmp T s p (tt i j) = (T p i j : ℂ) := rfl

@[simp] theorem realAmp_sc (T : Space3 → Axis → Axis → ℝ) (s : Space3 → ℝ)
    (p : Space3) : realAmp T s p sc = (s p : ℂ) := rfl

theorem realAmp_add (T U : Space3 → Axis → Axis → ℝ) (b s : Space3 → ℝ) :
    realAmp T b + realAmp U s = realAmp (T + U) (b + s) := by
  funext k a
  rcases a with ⟨i, j⟩ | ⟨⟩ <;> simp [realAmp, Pi.add_apply]

theorem realAmp_sub (T U : Space3 → Axis → Axis → ℝ) (b s : Space3 → ℝ) :
    realAmp T b - realAmp U s = realAmp (T - U) (b - s) := by
  funext k a
  rcases a with ⟨i, j⟩ | ⟨⟩ <;> simp [realAmp, Pi.sub_apply]

private theorem tensorCubic_neg (q p : CMetric) :
    tensorCubic (-q) (-p) = -tensorCubic q p := by
  have hx : (fun t : ℝ => curvatureDensity (fun x => 1 + (t : ℂ) • (-q) x) 0) =
      fun t : ℝ => curvatureDensity (fun x => 1 + ((-t : ℝ) : ℂ) • q x) 0 := by
    funext t
    congr 2
    funext x
    simp
  unfold tensorCubic
  let f : ℝ → ℂ := fun t => curvatureDensity (fun x => 1 + (t : ℂ) • q x) 0
  have hd := iteratedDeriv_comp_neg 3 f 0
  change iteratedDeriv 3 (fun t : ℝ => curvatureDensity (fun x => 1 + ((-t : ℝ) : ℂ) • q x) 0) 0 = _ at hd
  rw [hx, hd]
  dsimp only [f]
  simp only [neg_zero, Pi.neg_apply, neg_mul, mul_neg, neg_neg, Matrix.trace_neg]
  norm_num [neg_smul]
  ring

private theorem tensorCubic_zero : tensorCubic 0 0 = 0 := by
  have h := tensorCubic_neg (0 : CMetric) 0
  simp only [neg_zero] at h
  linear_combination (1 / 2 : ℂ) * h

private def tensorPart (v : Amp) (k : Shell 3) : ℂ :=
  (∑ s ∈ (Finset.univ : Finset (Fin 3)).powerset, (-1 : ℂ) ^ (3 - s.card) *
    tensorCubic (∑ j ∈ s, (-Complex.I / ‖k j‖) • waveTensor v (k j))
      (∑ j ∈ s, waveTensor v (k j))) / 6

private theorem tensorPart_neg {v w : Amp} {k : Shell 3}
    (h : ∀ j i l, w (k j) (tt i l) = -v (k j) (tt i l)) :
    tensorPart w k = -tensorPart v k := by
  have hA (j : Fin 3) : waveTensor w (k j) = -waveTensor v (k j) := by
    funext x
    ext i l
    simp [waveTensor, h]
  simp only [tensorPart, hA, smul_neg, Finset.sum_neg_distrib, tensorCubic_neg, mul_neg,
    neg_div]

private theorem tensorPart_scalar (b : Space3 → ℝ) (k : Shell 3) :
    tensorPart (realAmp 0 b) k = 0 := by
  have h (j : Fin 3) : waveTensor (realAmp 0 b) (k j) = 0 := by
    funext x
    ext i l
    simp [waveTensor]
  simp [tensorPart, h, tensorCubic_zero]

def tensorPairing (T : Space3 → Axis → Axis → ℝ) (x y z : Space3) : ℝ :=
  ∑ i, ∑ j, T x i j * (y i * z j)

def coupling (c : Constants) : ℝ :=
  c.kappa * (2 * Real.pi) ^ (-3 / 2 : ℝ)

theorem coupling_pos (c : Constants) : 0 < coupling c := by
  have hg := c.gravity
  unfold coupling Constants.kappa Constants.gamma
  positivity

private theorem cubicKernel_realAmp (c : Constants) (k : Shell 3)
    (T : Space3 → Axis → Axis → ℝ) (s : Space3 → ℝ) :
    cubicKernel c (realAmp T s) k =
      (coupling c : ℂ) *
        (Complex.I * tensorPart (realAmp T s) k +
          ((tensorPairing T (k 0) (k 1) (k 2) * s (k 1) * s (k 2) /
            (2 * (∏ j, ‖k j‖)) : ℝ) : ℂ)) / (∑ j, ‖k j‖ : ℝ) := by
  simp only [cubicKernel, coupling, tensorPairing, Complex.ofReal_mul, tensorPart, Complex.ofReal_div,
    Complex.ofReal_ofNat, realAmp_sc, realAmp_tt, Complex.ofReal_sum]

abbrev triple := planeTriple

@[simp] theorem triple_zero (p : Space3 × Space3) : triple p 0 = p.1 := rfl
@[simp] theorem triple_one (p : Space3 × Space3) : triple p 1 = p.2 := rfl
@[simp] theorem triple_two (p : Space3 × Space3) : triple p 2 = -p.1 - p.2 := rfl

def mixed (c : Constants) (cut : ShearCut) (T : Space3 → Axis → Axis → ℝ)
    (b s : Space3 → ℝ) (p : Space3 × Space3) : ℝ :=
  let k := triple p
  cut.weight k * coupling c * tensorPairing T (k 0) (k 1) (k 2) *
    (b (k 1) * s (k 2) + s (k 1) * b (k 2)) / (∏ j, ‖k j‖) / (∑ j, ‖k j‖)

theorem cutDensity_mixed (c : Constants) (cut : ShearCut)
    (T : Space3 → Axis → Axis → ℝ) (b s : Space3 → ℝ) (p : Space3 × Space3) :
    cutDensity c cut (realAmp 0 b + realAmp T s) p +
      cutDensity c cut (realAmp 0 b - realAmp T s) p -
      2 * cutDensity c cut (realAmp 0 b) p = (mixed c cut T b s p : ℂ) := by
  let k := triple p
  have hneg : tensorPart (realAmp (0 - T) (b - s)) k =
      -tensorPart (realAmp (0 + T) (b + s)) k := by
    apply tensorPart_neg
    simp
  have hzero : tensorPairing 0 (k 0) (k 1) (k 2) = 0 := by simp [tensorPairing]
  have hminus : tensorPairing (0 - T) (k 0) (k 1) (k 2) =
      -tensorPairing (0 + T) (k 0) (k 1) (k 2) := by
    simp [tensorPairing]
  have hcut (v : Amp) : cutDensity c cut v p = (cut.weight k : ℂ) * cubicKernel c v k := rfl
  simp only [realAmp_add, realAmp_sub, hcut, cubicKernel_realAmp]
  rw [hneg, hzero, hminus, tensorPart_scalar]
  change _ = ((cut.weight k * coupling c * tensorPairing T (k 0) (k 1) (k 2) *
    (b (k 1) * s (k 2) + s (k 1) * b (k 2)) / (∏ j, ‖k j‖) / (∑ j, ‖k j‖) : ℝ) : ℂ)
  push_cast
  simp only [zero_add, Pi.add_apply, Pi.sub_apply, Complex.ofReal_add, Complex.ofReal_sub,
    div_eq_mul_inv, mul_inv_rev]
  ring

private theorem mixed_integrable (c : Constants) (cut : ShearCut)
    (T : Space3 → Axis → Axis → ℝ) (b s : Space3 → ℝ)
    (hp : Integrable (cutDensity c cut (realAmp 0 b + realAmp T s)))
    (hm : Integrable (cutDensity c cut (realAmp 0 b - realAmp T s)))
    (h0 : Integrable (cutDensity c cut (realAmp 0 b))) : Integrable (mixed c cut T b s) := by
  have h := (hp.add hm).sub (h0.const_mul 2)
  have hr := h.re
  change Integrable (fun p => (cutDensity c cut (realAmp 0 b + realAmp T s) p +
    cutDensity c cut (realAmp 0 b - realAmp T s) p - 2 * cutDensity c cut (realAmp 0 b) p).re) at hr
  simpa only [cutDensity_mixed, Complex.ofReal_re] using hr

theorem primitive_mixed (c : Constants) (cut : ShearCut)
    (T : Space3 → Axis → Axis → ℝ) (b s : Space3 → ℝ)
    (hp : Integrable (cutDensity c cut (realAmp 0 b + realAmp T s)))
    (hm : Integrable (cutDensity c cut (realAmp 0 b - realAmp T s)))
    (h0 : Integrable (cutDensity c cut (realAmp 0 b))) :
    Integrable (mixed c cut T b s) ∧
      primitive c cut (realAmp 0 b + realAmp T s) +
      primitive c cut (realAmp 0 b - realAmp T s) -
      2 * primitive c cut (realAmp 0 b) = ∫ p, mixed c cut T b s p := by
  refine ⟨mixed_integrable c cut T b s hp hm h0, ?_⟩
  have h := (hp.add hm).sub (h0.const_mul 2)
  calc
    _ = (∫ p, (cutDensity c cut (realAmp 0 b + realAmp T s) p +
        cutDensity c cut (realAmp 0 b - realAmp T s) p - 2 * cutDensity c cut (realAmp 0 b) p)).re := by
      have hsub := integral_sub (hp.add hm) (h0.const_mul 2)
      have hadd := integral_add hp hm
      simp only [Pi.add_apply] at hsub hadd
      rw [hsub, hadd, integral_const_mul]
      simp [primitive, Complex.sub_re, Complex.add_re, Complex.mul_re]
    _ = ∫ p, mixed c cut T b s p := by
      have he := integral_re h
      change (∫ p, (cutDensity c cut (realAmp 0 b + realAmp T s) p +
        cutDensity c cut (realAmp 0 b - realAmp T s) p -
        2 * cutDensity c cut (realAmp 0 b) p).re) =
        (∫ p, cutDensity c cut (realAmp 0 b + realAmp T s) p +
          cutDensity c cut (realAmp 0 b - realAmp T s) p -
          2 * cutDensity c cut (realAmp 0 b) p).re at he
      rw [← he]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p => by
        change (cutDensity c cut (realAmp 0 b + realAmp T s) p +
          cutDensity c cut (realAmp 0 b - realAmp T s) p - 2 * cutDensity c cut (realAmp 0 b) p).re = _
        rw [cutDensity_mixed, Complex.ofReal_re]

end QG.Boson.Pulse
