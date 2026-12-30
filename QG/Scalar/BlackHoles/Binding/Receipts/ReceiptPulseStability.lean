import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFreeCharge
import Mathlib.Analysis.ODE.Gronwall

/-! Interaction-picture error for a comparison path under the actual receipt drive. -/

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Binding.ReceiptPulseStability

open QG.ScalarModel

variable {c : Constants} {x : Realized c} (P : Apparatus x)
  {V : ℝ → Op P.H} {a b : ℝ} {U : ℝ → Unitary P.H P.H}

/-- The actual ordered drive is uniformly close to a comparison path
when its integrated interaction defect is small. The estimate uses
the exact free wait of the complete field and memory. -/
theorem endpoint_error (hU : Evolved P V a b U) (u : P.H.E) (v : ℝ → P.H.E)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hV : ∀ t ∈ Icc a b, ‖V t‖ ≤ B)
    (hv : ContinuousOn (fun t => P.free (a - t) (v t)) (Icc a b))
    (hi : ∀ t ∈ Icc a b, IntervalIntegrable (fun s => P.free (a - s) (V s (v s))) volume a t)
    (hdefect : ∀ t ∈ Icc a b,
      ‖P.free (a - t) (v t) - (u + (-Complex.I / c.hbar) •
        (∫ s in a..t, P.free (a - s) (V s (v s))))‖ ≤ ε) :
    ∀ t ∈ Icc a b,
      ‖U t u - v t‖ ≤ ε * Real.exp ((B / c.hbar) * (t - a)) := by
  let y (t : ℝ) := P.free (a - t) (U t u)
  let z (t : ℝ) := P.free (a - t) (v t)
  let d (t : ℝ) := ‖y t - z t‖
  have hdist (t : ℝ) : d t = ‖U t u - v t‖ := by
    simp only [d, y, z, ← map_sub, LinearIsometryEquiv.norm_map]
  have hy : ContinuousOn y (Icc a b) := by
    have hc := intervalIntegral.continuousOn_primitive_interval'
      (hU.2.2 b ⟨hU.1, le_rfl⟩ u).1 left_mem_uIcc
    rw [uIcc_of_le hU.1] at hc
    exact (continuousOn_const.add (continuousOn_const.smul hc)).congr
      (fun t ht => (hU.2.2 t ht u).2)
  have hd : ContinuousOn d (Icc a b) := (hy.sub hv).norm
  let D := IccExtend hU.1 (domRestrict (Icc a b) d)
  have hD : Continuous D :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hd)
  have hsame {s : ℝ} (hs : s ∈ Icc a b) : D s = d s := IccExtend_of_mem _ _ hs
  let g (s : ℝ) := (B / c.hbar) * D s
  let G (t : ℝ) := ε + ∫ s in a..t, g s
  have hg : Continuous g := continuous_const.mul hD
  have hG (t : ℝ) : HasDerivAt G (g t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a t)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).const_add ε
  have hquantum : 0 ≤ 1 / c.hbar := div_nonneg zero_le_one c.quantum.le
  have hle (t : ℝ) (ht : t ∈ Icc a b) : d t ≤ G t := by
    let f (s : ℝ) := P.free (a - s) (V s (U s u)) - P.free (a - s) (V s (v s))
    have hf : IntervalIntegrable f volume a t := (hU.2.2 t ht u).1.sub (hi t ht)
    have he :
        y t - z t = (-Complex.I / c.hbar) • (∫ s in a..t, f s) -
          (z t - (u + (-Complex.I / c.hbar) •
            (∫ s in a..t, P.free (a - s) (V s (v s))))) := by
      rw [show y t = _ from (hU.2.2 t ht u).2,
        show (∫ s in a..t, f s) = _ from
          intervalIntegral.integral_sub (hU.2.2 t ht u).1 (hi t ht), smul_sub]
      abel
    change ‖y t - z t‖ ≤ G t
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg c.quantum.le]
    have hstep : (1 / c.hbar) * ‖∫ s in a..t, f s‖ ≤ ∫ s in a..t, g s := by
      refine (mul_le_mul_of_nonneg_left
        (intervalIntegral.norm_integral_le_integral_norm ht.1) hquantum).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on ht.1 (hf.norm.const_mul _) (hg.intervalIntegrable _ _)
      intro s hs
      have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
      have hn : ‖f s‖ ≤ B * d s := by
        dsimp [f]
        rw [← map_sub, LinearIsometryEquiv.norm_map, ← map_sub, hdist]
        exact ((V s).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hV s hs') (norm_nonneg _))
      unfold g
      rw [hsame hs']
      calc
        _ ≤ (1 / c.hbar) * (B * d s) := mul_le_mul_of_nonneg_left hn hquantum
        _ = _ := by ring
    exact (add_le_add hstep (hdefect t ht)).trans_eq (add_comm _ _)
  have hG₀ : ‖G a‖ ≤ ε := by simp [G, Real.norm_eq_abs, abs_of_nonneg hε]
  have hderiv (t : ℝ) (ht : t ∈ Ico a b) :
      ‖g t‖ ≤ (B / c.hbar) * ‖G t‖ + 0 := by
    have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    have hcoef := div_nonneg hB c.quantum.le
    have hgs : 0 ≤ g t := by
      change 0 ≤ (B / c.hbar) * D t
      rw [hsame ht']
      exact mul_nonneg hcoef (norm_nonneg _)
    have hGt : 0 ≤ G t := (norm_nonneg _).trans (hle t ht')
    rw [Real.norm_of_nonneg hgs, Real.norm_of_nonneg hGt, add_zero,
      show g t = (B / c.hbar) * D t from rfl, hsame ht']
    exact mul_le_mul_of_nonneg_left (hle t ht') hcoef
  have hb := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t _ => (hG t).continuousAt.continuousWithinAt)
    (fun t _ => (hG t).hasDerivWithinAt) hG₀ hderiv
  intro t ht
  rw [← hdist]
  exact (hle t ht).trans ((le_abs_self (G t)).trans (by simpa only [Real.norm_eq_abs, gronwallBound_ε0] using hb t ht))

/-- A comparison that solves the isolated drive equation needs only two
estimates on the reached columns: the free-wait discrepancy on the
path, and the discrepancy on the column after applying the drive. -/
theorem endpoint_error_of_isolated (hU : Evolved P V a b U) (u : P.H.E)
    (v w : ℝ → P.H.E) {B D E : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hV : ∀ t ∈ Icc a b, ‖V t‖ ≤ B)
    (hv : ContinuousOn (fun t => P.free (a - t) (v t)) (Icc a b))
    (hi : ∀ t ∈ Icc a b, IntervalIntegrable (fun s => P.free (a - s) (V s (v s))) volume a t)
    (hw : ∀ t ∈ Icc a b, IntervalIntegrable (fun s => V s (w s)) volume a t ∧
      w t = u + (-Complex.I / c.hbar) • (∫ s in a..t, V s (w s)))
    (hcol : ∀ t ∈ Icc a b, ‖P.free (a - t) (v t) - w t‖ ≤ D)
    (hap : ∀ t ∈ Icc a b, ‖P.free (a - t) (V t (v t)) - V t (w t)‖ ≤ E) :
    ∀ t ∈ Icc a b, ‖U t u - v t‖ ≤
      (D + E * (b - a) / c.hbar) * Real.exp ((B / c.hbar) * (t - a)) := by
  have hε : 0 ≤ D + E * (b - a) / c.hbar :=
    add_nonneg hD (div_nonneg (mul_nonneg hE (sub_nonneg.mpr hU.1)) c.quantum.le)
  apply endpoint_error P hU u v hB hε hV hv hi
  intro t ht
  let f (s : ℝ) := P.free (a - s) (V s (v s)) - V s (w s)
  have hf : IntervalIntegrable f volume a t := (hi t ht).sub (hw t ht).1
  have he : P.free (a - t) (v t) - (u + (-Complex.I / c.hbar) •
      (∫ s in a..t, P.free (a - s) (V s (v s)))) =
      (P.free (a - t) (v t) - w t) - (-Complex.I / c.hbar) • (∫ s in a..t, f s) := by
    rw [show (∫ s in a..t, f s) = _ from intervalIntegral.integral_sub (hi t ht) (hw t ht).1,
      smul_sub, (hw t ht).2]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add (hcol t ht) ?_)
  rw [norm_smul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg c.quantum.le]
  have hn : ‖∫ s in a..t, f s‖ ≤ (b - a) * E := by
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    have hm := intervalIntegral.integral_mono_on ht.1 hf.norm
      (intervalIntegrable_const (c := E)) (fun s hs => hap s ⟨hs.1, hs.2.trans ht.2⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) hE)
  calc
    _ ≤ (1 / c.hbar) * ((b - a) * E) :=
      mul_le_mul_of_nonneg_left hn (div_nonneg zero_le_one c.quantum.le)
    _ = _ := by ring

end QG.Scalar.Binding.ReceiptPulseStability
