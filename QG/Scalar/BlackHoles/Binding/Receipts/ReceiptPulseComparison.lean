import QG.Spectral.Continuous
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPulsePath
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPulseStability
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The isolated positive receipt path and its comparison with the actual joint free wait. -/

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Binding.ReceiptPulseComparison

open QG.ScalarModel QG.Recognition QG.Spectral ReceiptPulsePath

variable {K : Hilbert} (U : Unitary K K)

/-- Compare with the exactly integrated envelope, before multiplying by
the common total-energy phase. -/
def isolated (φ : ℝ → ℝ) (a : ℝ) (u : K.E) (t : ℝ) : K.E :=
  angleColumn U (fun s => ∫ q in a..s, φ q) u t

theorem isolated_start (φ : ℝ → ℝ) (a : ℝ) (u : K.E) :
    isolated U φ a u a = u := angleColumn_zero U _ u (intervalIntegral.integral_same)

theorem isolated_end {φ : ℝ → ℝ} {a b : ℝ} (hφ : (∫ q in a..b, φ q) = 1) (u : K.E) :
    isolated U φ a u b = U u := angleColumn_one U _ u hφ

/-- The exact two-column comparison obeys the isolated integral equation
with the same Planck constant and positive control as the actual pulse. -/
theorem isolated_ordered (hU : Function.Involutive U) {hbar : ℝ} (hh : 0 < hbar)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (a : ℝ) (u : K.E) {t : ℝ} (ht : a ≤ t) :
    IntervalIntegrable (fun s => drive U hbar φ s (isolated U φ a u s)) volume a t ∧
    isolated U φ a u t = u + (-Complex.I / hbar) •
      (∫ s in a..t, drive U hbar φ s (isolated U φ a u s)) := by
  let w := isolated U φ a u
  let g := fun s => drive U hbar φ s (w s)
  have hw (s : ℝ) : HasDerivAt w ((-Complex.I / hbar) • g s) s := by
    have hd := intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable a s)
      (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt
    have h := angleColumn_hasDerivAt U hU hd u
    change HasDerivAt w (((-Complex.I) * (Real.pi * φ s : ℝ)) • negativePart U (w s)) s at h
    convert h using 1
    change (-Complex.I / (hbar : ℂ)) •
      ((Real.pi * hbar * φ s) • negativePart U (w s)) = _
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    field_simp [hh.ne']
  have hc : Continuous w := continuous_iff_continuousAt.mpr fun s => (hw s).continuousAt
  have hDrive : Continuous (drive U hbar φ) :=
    (continuous_const.mul hφ).smul continuous_const
  have hg : Continuous g := hDrive.clm_apply hc
  have hi : IntervalIntegrable g volume a t := hg.intervalIntegrable a t
  refine ⟨hi, ?_⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc.continuousOn
    (fun s _ => hw s) (hi.smul (-Complex.I / (hbar : ℂ)))
  rw [intervalIntegral.integral_smul, show w a = u from isolated_start U φ a u] at h
  exact eq_add_of_sub_eq' h.symm

/-- The drive image itself is a multiple of the difference of the
endpoints, so the two endpoint defects also control this second path. -/
theorem isolated_drive_graph_defect (hU : Function.Involutive U) (E : Spectrum K)
    {u y z : K.E} (hy : Graph E.operator u y) (hz : Graph E.operator (U u) z)
    (hbar e a : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    let v := drive U hbar φ t (isolated U φ a u t)
    ∃ d, Graph E.operator v d ∧
      ‖d - e • v‖ ≤ |Real.pi * hbar * φ t| / 2 *
        (‖y - e • u‖ + ‖z - e • U u‖) := by
  let q := wave (-Real.pi) (∫ s in a..t, φ s)
  let d : ℂ := ((Real.pi * hbar * φ t : ℝ) : ℂ) * q / 2
  have he : drive U hbar φ t (isolated U φ a u t) = d • (u - U u) := by
    simp only [drive, isolated, angleColumn, smul_apply, negativePart_column U hU]
    change (Real.pi * hbar * φ t) • (q • negativePart U u) = _
    rw [← Complex.coe_smul]
    change ((Real.pi * hbar * φ t : ℝ) : ℂ) • (q • ((1 / 2 : ℂ) • (u - U u))) = _
    dsimp only [d]
    module
  dsimp only
  rw [he]
  refine ⟨d • (y - z), graphMem.mpr (E.operator.graph.smul_mem d
    (E.operator.graph.sub_mem (graphMem.mp hy) (graphMem.mp hz))), ?_⟩
  have he' : d • (y - z) - e • (d • (u - U u)) = d • ((y - e • u) - (z - e • U u)) := by
    simp only [← Complex.coe_smul]
    module
  rw [he', norm_smul]
  have hd : ‖d‖ = |Real.pi * hbar * φ t| / 2 := by
    simp only [d, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, q, waveNorm, mul_one]
    norm_num
  rw [hd]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)

variable {c : Constants} {x : Realized c} {F : BH.Barrier} {s : BH.Body.Span F}
  {R T a b : ℝ} {L : BH.Body.Catch s R T a b} {H : Null.Harmonics}
  (W : BH.Body.Swap x H L) (Q : QG.Canonical.ExchangeAdmission.FreeCharge W)

/-- After removing a common central phase, the exact joint free wait
has an error bounded by the total graph defect on the same vector. -/
theorem centered_free_wait {v y : W.kit.H.E} (hy : Graph Q.total.operator v y) (t e : ℝ) :
    ‖W.kit.free (-t) (forward c.hbar t e • v) - v‖ ≤
      |t / c.hbar| * ‖y - e • v‖ := by
  let q := forward c.hbar t e
  let p := forward c.hbar (-t) e
  have hq : ‖q‖ = 1 := by
    change ‖forward c.hbar t e‖ = 1
    rw [forwardWave, waveNorm]
  have hqp : q * p = 1 := by
    change forward c.hbar t e * forward c.hbar (-t) e = 1
    rw [forwardWave, forwardWave, neg_neg, neg_div]
    have he := congrFun (waveAdd (-(t / c.hbar)) (t / c.hbar)) e
    simpa only [neg_add_cancel, waveZero, Pi.one_apply, Pi.mul_apply] using he.symm
  have hEq : W.kit.free (-t) (q • v) - v =
      q • (Q.total.bounded (forward c.hbar (-t)) v - p • v) := by
    rw [map_smul, smul_sub, smul_smul, hqp, one_smul, Q.free]
    rfl
  rw [hEq, norm_smul, hq, one_mul]
  have h := wait_defect_le Q.total hy (t / c.hbar) e
  simpa only [p, forwardWave, neg_neg] using h

include Q in
private theorem free_continuous (v : W.kit.H.E) : Continuous fun t => W.kit.free t v := by
  have he : (fun t => Q.total.bounded (forward c.hbar t) v) = fun t => W.kit.free t v :=
    funext fun t => DFunLike.congr_fun (Q.free t) v
  rw [← he]
  apply continuousBoundedOrbit Q.total v (f := forward c.hbar) (c := 1)
  · unfold Function.uncurry forward
    fun_prop
  · exact zero_le_one
  · exact fun t e => (forwardNorm c.hbar t e).le

/-- The actual reached pulse differs from the partial isolated pulse, up to
the common phase, by the two endpoint total-energy defects. The bound
holds for the original joint field–memory law. -/
theorem partial_error_of_graph {a b e P₀ : ℝ} {φ : ℝ → ℝ}
    {V : Unitary W.kit.H W.kit.H} (hV : Function.Involutive V)
    {X : ℝ → Unitary W.kit.H W.kit.H} (hX : Evolved W.kit (drive V c.hbar φ) a b X)
    (hφ : Continuous φ) (hP₀ : 0 ≤ P₀) (hφP : ∀ t ∈ Icc a b, |φ t| ≤ P₀)
    {u y z : W.kit.H.E} (hy : Graph Q.total.operator u y) (hz : Graph Q.total.operator (V u) z) :
    let T := b - a
    let B := Real.pi * c.hbar * P₀
    let d := (T / c.hbar) * (‖y - e • u‖ + ‖z - e • V u‖)
    ‖X b u - forward c.hbar T e • isolated V φ a u b‖ ≤
      (d + (d * (B / 2)) * T / c.hbar) * Real.exp ((B / c.hbar) * T) := by
  let T := b - a
  let B := Real.pi * c.hbar * P₀
  let E := ‖y - e • u‖ + ‖z - e • V u‖
  let D := T / c.hbar * E
  let w := isolated V φ a u
  let v (t : ℝ) := forward c.hbar (t - a) e • w t
  have hT : 0 ≤ T := sub_nonneg.mpr hX.1
  have hπħ : 0 ≤ Real.pi * c.hbar := mul_nonneg Real.pi_pos.le c.quantum.le
  have hB : 0 ≤ B := mul_nonneg hπħ hP₀
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hD : 0 ≤ D := mul_nonneg (div_nonneg hT c.quantum.le) hE
  have hw' : Continuous w := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hderiv := intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable a t)
      (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt
    exact (angleColumn_hasDerivAt V hV hderiv u).continuousAt
  have hv' : Continuous v := by
    apply Continuous.smul _ hw'
    unfold forward
    fun_prop
  have hf (z : W.kit.H.E) : Continuous fun t => W.kit.free (a - t) z :=
    (free_continuous W Q z).comp (continuous_const.sub continuous_id)
  have hcont : Continuous (fun t => W.kit.free (a - t) (v t)) :=
    continuousAction _ hf hv'
  have hDrive : Continuous (drive V c.hbar φ) :=
    (continuous_const.mul hφ).smul continuous_const
  have hi (t : ℝ) :
      IntervalIntegrable (fun s => W.kit.free (a - s) (drive V c.hbar φ s (v s))) volume a t :=
    (continuousAction _ hf (hDrive.clm_apply hv')).intervalIntegrable a t
  have htime (t : ℝ) (ht : t ∈ Icc a b) : |(t-a) / c.hbar| ≤ T / c.hbar := by
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr ht.1) c.quantum.le)]
    exact div_le_div_of_nonneg_right (sub_le_sub_right ht.2 a) c.quantum.le
  have hcol (t : ℝ) (ht : t ∈ Icc a b) : ‖W.kit.free (a - t) (v t) - w t‖ ≤ D := by
    have hq := waveNorm (-Real.pi) (∫ s in a..t, φ s)
    obtain ⟨d, hd, hd'⟩ := column_graph_defect V Q.total _ hq e hy hz
    change Graph Q.total.operator (w t) d at hd
    have h := centered_free_wait W Q hd (t - a) e
    rw [show -(t - a) = a - t by ring] at h
    exact h.trans (mul_le_mul (htime t ht) hd' (norm_nonneg _) (div_nonneg hT c.quantum.le))
  have hap (t : ℝ) (ht : t ∈ Icc a b) :
      ‖W.kit.free (a - t) (drive V c.hbar φ t (v t)) - drive V c.hbar φ t (w t)‖ ≤ D * (B / 2) := by
    obtain ⟨d, hd, hb⟩ := isolated_drive_graph_defect V hV Q.total hy hz c.hbar e a φ t
    have h := centered_free_wait W Q hd (t - a) e
    rw [show -(t - a) = a - t by ring] at h
    have hd' : ‖d - e • drive V c.hbar φ t (w t)‖ ≤ (B / 2) * E := by
      refine hb.trans (mul_le_mul_of_nonneg_right ?_ hE)
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [abs_mul, abs_of_nonneg hπħ]
      exact mul_le_mul_of_nonneg_left (hφP t ht) hπħ
    dsimp only [v]
    rw [map_smul]
    refine h.trans ((mul_le_mul (htime t ht) hd' (norm_nonneg _) (div_nonneg hT c.quantum.le)).trans_eq ?_)
    dsimp only [D]
    ring
  have hControl (t : ℝ) (ht : t ∈ Icc a b) : ‖drive V c.hbar φ t‖ ≤ B :=
    (drive_norm_le V hV c.quantum.le φ t).trans
      (mul_le_mul_of_nonneg_left (hφP t ht) hπħ)
  have h := ReceiptPulseStability.endpoint_error_of_isolated W.kit hX u v w hB hD
    (mul_nonneg hD (div_nonneg hB (by norm_num))) hControl hcont.continuousOn
    (fun t _ => hi t) (fun t ht => isolated_ordered V hV c.quantum hφ a u ht.1)
    hcol hap b ⟨hX.1, le_rfl⟩
  exact h

/-- The actual reached pulse differs from the desired involution, up to
the common phase, by the two endpoint total-energy defects. The bound
holds for the original joint field–memory law. -/
theorem endpoint_error_of_graph {a b e P₀ : ℝ} {φ : ℝ → ℝ}
    {V : Unitary W.kit.H W.kit.H} (hV : Function.Involutive V)
    {X : ℝ → Unitary W.kit.H W.kit.H} (hX : Evolved W.kit (drive V c.hbar φ) a b X)
    (hφ : Continuous φ) (hP₀ : 0 ≤ P₀) (hφP : ∀ t ∈ Icc a b, |φ t| ≤ P₀)
    (hφ₁ : (∫ t in a..b, φ t) = 1)
    {u y z : W.kit.H.E} (hy : Graph Q.total.operator u y) (hz : Graph Q.total.operator (V u) z) :
    let T := b - a
    let B := Real.pi * c.hbar * P₀
    let d := (T / c.hbar) * (‖y - e • u‖ + ‖z - e • V u‖)
    ‖X b u - forward c.hbar T e • V u‖ ≤
      (d + (d * (B / 2)) * T / c.hbar) * Real.exp ((B / c.hbar) * T) := by
  simpa only [isolated_end V hφ₁] using partial_error_of_graph W Q (e := e)
    hV hX hφ hP₀ hφP hy hz

end QG.Scalar.Binding.ReceiptPulseComparison
