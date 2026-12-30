import QG.Scalar.Geometry.CalibrationNative.NativeCoherentPlane
import QG.Scalar.Geometry.CalibrationNative.PhysicalEnergyWindowScale

/-! Exponential bound for the strict spectral tail of the physical additive
energy, with the actual weighted coherent mean. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral Recognition QG.Scalar.Geometry
open PhysicalEnergyWindow
open private additiveSpectrum mulAmp mulAmp_valid gamma_coherent gamma_tilt
  tiltSymbol tiltSymbol_bb tiltSymbol_eq pair_weight_eq ampDensity ampDensity_mass
  from QG.Scalar.Geometry.CalibrationNative.PhysicalEnergyWindow
open private ampDensity_integrable from QG.Scalar.Geometry.CalibrationNative.PhysicalEnergyWindowScale
open private normalized normalized_norm from QG.Scalar.Geometry.CalibrationNative.NativeCoherentPlane

variable {H : Hilbert} {h : ℝ}

/-- The true sharp upper tail is exponentially small once the actual
coherent mean has headroom. The tilt remainder is paid by the same
one-particle weight bound as the pair and removal estimates. -/
theorem physicalTrace_coherent_additive_tail (F : Fock H h) {w : Space3 → ℝ}
    (hw : Measurable w) (hw₀ : ∀ k, 0 ≤ w k) {W t cap : ℝ}
    (hwW : ∀ k, w k ≤ W) (ht : 0 ≤ t) (htW : 2 * (t * W) ≤ 1)
    {f : Amp} (hf : Amplitude f) :
    let A := additiveSpectrum F w hw
    let μ := additiveCentreMean w f
    ‖A.P (Ioi cap) (F.D f F.o)‖ ≤ Real.exp (-t * (cap - μ) + 2 * t * (t * W) * μ) := by
  intro A μ
  let a (k : Space3) := Real.exp (t * w k)
  let u := mulAmp a f
  have hTW : ∀ k, 0 ≤ t * w k ∧ t * w k ≤ t * W :=
    fun k => ⟨mul_nonneg ht (hw₀ k), mul_le_mul_of_nonneg_left (hwW k) ht⟩
  have haM : Measurable a := (measurable_const.mul hw).exp
  have ha (k : Space3) : |a k| ≤ Real.exp (t * W) :=
    (abs_of_pos (Real.exp_pos _)).trans_le (Real.exp_le_exp.mpr (hTW k).2)
  have hu := mulAmp_valid haM ha hf
  have hDamp := gamma_coherent F (w := fun k => t * w k) (measurable_const.mul hw)
    (fun k => (hTW k).1) hu
  rw [gamma_tilt F hw t] at hDamp
  have hUndo : mulAmp (fun k => Real.exp (-(t * w k))) u = f := by
    funext k i
    simp only [u, mulAmp, a, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  rw [hUndo] at hDamp
  let Q := A.bounded (ind (Ioi cap) * tiltSymbol t)
  have hQ : ‖Q‖ ≤ Real.exp (-t * cap) := by
    apply boundedNorm A (bbMul (indBB measurableSet_Ioi) (tiltSymbol_bb t)) (Real.exp_nonneg _)
    intro x
    simp only [Pi.mul_apply, ind]
    by_cases hx : x ∈ Ioi cap
    · rw [Set.indicator_of_mem hx, Pi.one_apply, one_mul, tiltSymbol_eq,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (by
        rw [neg_mul]
        exact neg_le_neg ((mul_le_mul_of_nonneg_left (mem_Ioi.mp hx).le ht).trans (le_max_left _ _)))
    · rw [Set.indicator_of_notMem hx, zero_mul, norm_zero]
      exact Real.exp_nonneg _
  have hProject : A.P (Ioi cap) (F.expVec f) = Q (F.expVec u) := by
    rw [← hDamp, ← boundedInd A measurableSet_Ioi, boundedMul _ (indBB measurableSet_Ioi)
      (tiltSymbol_bb t)]
  have hExpNorm : ‖F.expVec u‖ = Real.exp ((pairAmp u u).re / 2) := by
    have h := normalized_norm F u
    rw [normalized F hu, norm_smul, Complex.norm_exp] at h
    have hRe : (-pairAmp u u / 2).re = -((pairAmp u u).re / 2) := by
      simp
      ring
    change Real.exp (-pairAmp u u / 2).re * ‖F.expVec u‖ = 1 at h
    rw [hRe, Real.exp_neg] at h
    have he := congrArg (fun x : ℝ => Real.exp ((pairAmp u u).re / 2) * x) h
    simpa only [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul, mul_one] using he
  have hFirst :
      ‖A.P (Ioi cap) (F.D f F.o)‖ ≤
        Real.exp (((pairAmp u u).re - (pairAmp f f).re) / 2 - t * cap) := by
    rw [normalized F hf, map_smul, hProject, norm_smul, Complex.norm_exp]
    have hRe : (-pairAmp f f / 2).re = -((pairAmp f f).re / 2) := by
      simp
      ring
    rw [hRe]
    calc
      _ ≤ Real.exp (-((pairAmp f f).re / 2)) * (Real.exp (-t * cap) * ‖F.expVec u‖) :=
        mul_le_mul_of_nonneg_left
          ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))) (Real.exp_nonneg _)
      _ = _ := by rw [hExpNorm, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  apply hFirst.trans (Real.exp_le_exp.mpr ?_)
  have hD := ampDensity_integrable hf
  have hWeight (v : Space3 → ℝ) (hv : Measurable v) (C : ℝ) (hV : ∀ k, |v k| ≤ C) :
      Integrable (fun k => v k * ampDensity f k) := by
    exact hD.bdd_mul (c := C) hv.aestronglyMeasurable
      (Eventually.of_forall fun k => by simpa only [Real.norm_eq_abs] using hV k)
  have hAA := hWeight (fun k => a k * a k) (haM.mul haM) (Real.exp (t * W) ^ 2)
    fun k => by rw [abs_mul, pow_two]; exact mul_le_mul (ha k) (ha k) (abs_nonneg _) (Real.exp_nonneg _)
  have hMean := hWeight w hw W fun k => by rw [abs_of_nonneg (hw₀ k)]; exact hwW k
  have hEq : ((pairAmp u u).re - (pairAmp f f).re) / 2 =
      ∫ k, ((a k * a k - 1) / 2) * ampDensity f k := by
    have hn := ampDensity_mass hf
    dsimp only [u]
    rw [pair_weight_eq, Complex.ofReal_re, pair_norm_sq hf, ← Complex.ofReal_pow,
      Complex.ofReal_re, ← hn]
    rw [← integral_sub hAA hD, ← integral_div]
    apply integral_congr_ae (Eventually.of_forall fun k => by ring)
  have hCost : (∫ k, ((a k * a k - 1) / 2) * ampDensity f k) ≤
      (t + 2 * t * (t * W)) * μ := by
    dsimp only [μ, additiveCentreMean]
    rw [← integral_const_mul]
    apply integral_mono
    · apply ((hAA.sub hD).div_const 2).congr
      exact Eventually.of_forall fun k => by simp only [Pi.sub_apply]; ring
    · exact hMean.const_mul _
    · intro k
      have hK₀ : 0 ≤ 2 * (t * w k) := mul_nonneg (by norm_num) (hTW k).1
      let x : ℝ := 2 * (t * w k)
      have h2 : ‖(x : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hK₀]
        linarith only [(hTW k).2, htW]
      have hTaylor := Complex.exp_bound_sq 0 (x : ℂ) h2
      have hTaylor' : Real.exp x - 1 - x ≤ x ^ 2 := by
        have he := (Complex.re_le_norm _).trans hTaylor
        simpa only [zero_add, Complex.exp_zero, smul_eq_mul, mul_one, norm_one, one_mul,
          ← Complex.ofReal_exp, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
          Complex.norm_real, Real.norm_eq_abs, sq_abs] using he
      have hSquare : (t * w k)^2 ≤ (t * W) * (t * w k) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hTW k).2 (hTW k).1
      have hA : a k * a k = Real.exp (2 * (t * w k)) := by
        dsimp only [a]
        rw [← Real.exp_add]
        congr 1
        ring
      have hP : (a k * a k - 1) / 2 ≤ (t + 2*t*(t*W)) * w k := by
        rw [hA]
        dsimp only [x] at hTaylor'
        nlinarith only [hTaylor', hSquare]
      have hNonneg : 0 ≤ ampDensity f k := Finset.sum_nonneg fun _ _ => sq_nonneg _
      change (a k * a k - 1) / 2 * ampDensity f k ≤ (t + 2*t*(t*W)) * (w k * ampDensity f k)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hP hNonneg
  rw [hEq]
  linarith only [hCost]

end QG.Scalar.Fields
