import QG.Scalar.Fields.Flight.Time.FlightFrameTimeKernel

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem timeLaw_normSq {x : ℝ → Space3} {v : Axis → ℝ} {r : ℝ}
    (hx : ∀ j : Axis, HasDerivAt (fun z => x z j) (v j) r) :
    HasDerivAt (fun z => ‖x z‖ ^ 2) (∑ j : Axis, 2 * x r j * v j) r := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  exact HasDerivAt.fun_sum fun j _ => by simpa using (hx j).fun_pow 2

private theorem timeLaw_width {q : ℝ → ℝ} {q' r : ℝ} (hq : HasDerivAt q q' r)
    (hpos : 0 < q r) :
    HasDerivAt (fun z => Real.sqrt (Real.sqrt (q z)))
      (q' / (4 * (Real.sqrt (Real.sqrt (q r))) ^ 3)) r := by
  have h := (hq.sqrt hpos.ne').sqrt (Real.sqrt_pos.2 hpos).ne'
  convert h using 1
  rw [div_div]
  congr 1
  calc
    4 * Real.sqrt (Real.sqrt (q r)) ^ 3 =
        (2 * Real.sqrt (Real.sqrt (q r)) ^ 2) * (2 * Real.sqrt (Real.sqrt (q r))) := by ring
    _ = (2 * Real.sqrt (q r)) * (2 * Real.sqrt (Real.sqrt (q r))) := by
      rw [Real.sq_sqrt (Real.sqrt_nonneg _)]

private theorem timeLaw_bell {Q S : ℝ → ℝ} {q' s' r : ℝ}
    (hq : HasDerivAt Q q' r) (hs : HasDerivAt S s' r) (hne : S r ≠ 0) :
    HasDerivAt (fun z => Real.exp (-Q z / (2 * S z ^ 2)) / S z ^ 3)
      ((Real.exp (-Q r / (2 * S r ^ 2)) / S r ^ 3) *
        (-q' / (2 * S r ^ 2) + (Q r / S r ^ 2 - 3) * (s' / S r))) r := by
  have hDen : 2 * S r ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hne)
  have h := (hq.fun_neg.fun_div ((hs.fun_pow 2).const_mul 2) hDen).exp
  convert h.fun_div (hs.fun_pow 3) (pow_ne_zero _ hne) using 1
  generalize Real.exp (-Q r / (2 * S r ^ 2)) = e
  field_simp [hne]
  ring

private theorem timeLaw_temporal (k ξ : Space3) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun r => flightFrameTimeMass k r ξ)
      (∑ i : Axis, flightFrameTimeSlope k t i ξ) t := by
  let S (r : ℝ) := flightFrameTimeScale r ξ
  let s := S t
  let v := flightFrameTimeWidth ξ - 1
  let q := ‖k - ξ‖ ^ 2
  let A := ∑ i : Axis, flightFrameTimeGrad ξ i * (k - ξ) i
  let B := flightFrameTimeBell k t ξ
  have hs : S t ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (flightFrameTimeScale.one ht ξ)).ne'
  have hS : HasDerivAt S v t := by
    change HasDerivAt (fun r : ℝ => 1 + r * v) v t
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const v).const_add 1
  have hB : HasDerivAt (fun r => flightFrameTimeBell k r ξ)
      (B * ((q / s ^ 2 - 3) * (v / s))) t := by
    change HasDerivAt (fun r => Real.exp (-q / (2 * S r ^ 2)) / S r ^ 3)
      ((Real.exp (-q / (2 * s ^ 2)) / s ^ 3) * ((q / s ^ 2 - 3) * (v / s))) t
    simpa only [neg_zero, zero_div, zero_add] using
      timeLaw_bell (hasDerivAt_const t q) hS hs
  have hFactor : HasDerivAt (fun r => 1 + r * A / S r) (A / s ^ 2) t := by
    have h := (((hasDerivAt_id' t).mul_const A).fun_div hS hs).const_add 1
    simp only [one_mul] at h
    convert h using 1
    change A / s ^ 2 = (A * s - t * A * v) / s ^ 2
    rw [show s = 1 + t * v from rfl]
    congr 1
    ring
  have hSum : (∑ i : Axis, flightFrameTimeSlope k t i ξ) =
      B * ((q / s ^ 2 - 3) * (v / s) * (1 + t * A / s) + A / s ^ 2) := by
    have hPoint (i : Axis) : flightFrameTimeSlope k t i ξ =
        B * (((k - ξ) i) ^ 2 * (v / s / s ^ 2) +
          (flightFrameTimeGrad ξ i * (k - ξ) i) *
            ((q / s ^ 2 - 3) * (t / s) * (v / s) + 1 / s ^ 2) - v / s) := by
      let a := (k - ξ) i
      let g := flightFrameTimeGrad ξ i
      change B * (((a / s ^ 2 + (q / s ^ 2 - 3) * (t * g / s)) * (v / s) +
        g / s ^ 2) * a - v / s) = B * (a ^ 2 * (v / s / s ^ 2) +
          (g * a) * ((q / s ^ 2 - 3) * (t / s) * (v / s) + 1 / s ^ 2) - v / s)
      ring
    simp only [hPoint, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    rw [← EuclideanSpace.real_norm_sq_eq]
    change B * (q * (v / s / s ^ 2) +
      A * ((q / s ^ 2 - 3) * (t / s) * (v / s) + 1 / s ^ 2) - 3 * (v / s)) = _
    ring
  rw [hSum]
  change HasDerivAt (fun r => flightFrameTimeBell k r ξ * (1 + r * A / S r)) _ t
  convert hB.fun_mul hFactor using 1
  change B * ((q / s ^ 2 - 3) * (v / s) * (1 + t * A / s) + A / s ^ 2) =
    B * ((q / s ^ 2 - 3) * (v / s)) * (1 + t * A / s) + B * (A / s ^ 2)
  ring

private theorem timeLaw_flux_differentiable (k ξ : Space3) {t : ℝ} (ht : 0 ≤ t)
    (i : Axis) : DifferentiableAt ℝ (flightFrameTimeFlux k t i) ξ := by
  let S := flightFrameTimeScale t
  have hSNe : S ξ ≠ 0 := (lt_of_lt_of_le zero_lt_one (flightFrameTimeScale.one ht ξ)).ne'
  have hCoord (j : Axis) : DifferentiableAt ℝ (fun y : Space3 => y j) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
  have hSelf : DifferentiableAt ℝ (fun y : Space3 => ‖y‖ ^ 2) ξ := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    exact DifferentiableAt.fun_sum fun j _ => (hCoord j).pow 2
  have hShift (j : Axis) : DifferentiableAt ℝ (fun y : Space3 => (k - y) j) ξ := by
    simpa only [PiLp.sub_apply] using (hCoord j).const_sub (k j)
  have hQ : DifferentiableAt ℝ (fun y : Space3 => ‖k - y‖ ^ 2) ξ := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    exact DifferentiableAt.fun_sum fun j _ => (hShift j).pow 2
  have hW : DifferentiableAt ℝ flightFrameTimeWidth ξ :=
    ((hSelf.const_add 1).sqrt (by positivity)).sqrt (by positivity)
  have hV : DifferentiableAt ℝ (fun y => flightFrameTimeWidth y - 1) ξ := hW.sub_const 1
  have hS : DifferentiableAt ℝ S ξ := (hV.const_mul t).const_add 1
  have hDen : DifferentiableAt ℝ (fun y => 2 * S y ^ 2) ξ := (hS.pow 2).const_mul 2
  have hDenNe : (fun y => 2 * S y ^ 2) ξ ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ hSNe)
  have hQuot : DifferentiableAt ℝ (fun y => -‖k - y‖ ^ 2 / (2 * S y ^ 2)) ξ := by
    simpa only [div_eq_mul_inv] using hQ.fun_neg.fun_mul (hDen.fun_inv hDenNe)
  have hCube : DifferentiableAt ℝ (fun y => S y ^ 3) ξ := hS.pow 3
  have hB : DifferentiableAt ℝ (flightFrameTimeBell k t) ξ := by
    change DifferentiableAt ℝ (fun y => Real.exp (-‖k - y‖ ^ 2 / (2 * S y ^ 2)) / S y ^ 3) ξ
    simpa only [div_eq_mul_inv] using hQuot.exp.fun_mul (hCube.fun_inv (pow_ne_zero _ hSNe))
  have hRatio : DifferentiableAt ℝ (fun y => (flightFrameTimeWidth y - 1) / S y) ξ := by
    simpa only [div_eq_mul_inv] using hV.fun_mul (hS.fun_inv hSNe)
  exact (hB.fun_mul hRatio).fun_mul (hShift i)

private theorem timeLaw_spatial (k ξ : Space3) {t : ℝ} (ht : 0 ≤ t) (i : Axis)
    (hf : DifferentiableAt ℝ (flightFrameTimeFlux k t i) ξ) :
    partialD (flightFrameTimeFlux k t i) i ξ = flightFrameTimeSlope k t i ξ := by
  let p (r : ℝ) := ξ + r • axis i
  let S (r : ℝ) := flightFrameTimeScale t (p r)
  let s := flightFrameTimeScale t ξ
  let w := flightFrameTimeWidth ξ
  let g := flightFrameTimeGrad ξ i
  let a := (k - ξ) i
  let q := ‖k - ξ‖ ^ 2
  let B := flightFrameTimeBell k t ξ
  have hp : HasDerivAt p (axis i) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (axis i)).const_add ξ
  have hp0 : p 0 = ξ := by simp [p]
  have hs0 : S 0 = s := congrArg (flightFrameTimeScale t) hp0
  have hs : s ≠ 0 := (lt_of_lt_of_le zero_lt_one (flightFrameTimeScale.one ht ξ)).ne'
  have hCoord (j : Axis) : HasDerivAt (fun r => p r j) (if j = i then 1 else 0) 0 := by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := ξ)).comp_hasDerivAt_of_eq
      0 hp hp0.symm
    simpa [Function.comp_def, axis, EuclideanSpace.proj, PiLp.single_apply] using h
  have hNorm : HasDerivAt (fun r => ‖p r‖ ^ 2) (2 * ξ i) 0 := by
    simpa only [hp0, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] using timeLaw_normSq hCoord
  have hW : HasDerivAt (fun r => flightFrameTimeWidth (p r)) g 0 := by
    have h := timeLaw_width (hNorm.const_add 1)
      (show 0 < 1 + ‖p 0‖ ^ 2 by positivity)
    rw [hp0] at h
    change HasDerivAt (fun r => Real.sqrt (Real.sqrt (1 + ‖p r‖ ^ 2))) _ 0
    convert h using 1
    change ξ i / (2 * w ^ 3) = (2 * ξ i) / (4 * w ^ 3)
    have hw : w ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (flightFrameTimeWidth.one ξ)).ne'
    field_simp [hw]
    ring
  have hV : HasDerivAt (fun r => flightFrameTimeWidth (p r) - 1) g 0 := hW.sub_const 1
  have hS : HasDerivAt S (t * g) 0 := (hV.const_mul t).const_add 1
  have hShift (j : Axis) :
      HasDerivAt (fun r => (k - p r) j) (-(if j = i then 1 else 0)) 0 := by
    simpa only [PiLp.sub_apply] using (hCoord j).const_sub (k j)
  have hQ : HasDerivAt (fun r => ‖k - p r‖ ^ 2) (-(2 * a)) 0 := by
    simpa only [hp0, mul_neg, Finset.sum_neg_distrib, mul_ite, mul_zero, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using timeLaw_normSq hShift
  have hB : HasDerivAt (fun r => flightFrameTimeBell k t (p r))
      (B * (a / s ^ 2 + (q / s ^ 2 - 3) * (t * g / s))) 0 := by
    have h := timeLaw_bell hQ hS (hs0 ▸ hs)
    rw [hp0, hs0] at h
    change HasDerivAt (fun r => Real.exp (-‖k - p r‖ ^ 2 / (2 * S r ^ 2)) / S r ^ 3) _ 0
    convert h using 1
    change B * (a / s ^ 2 + (q / s ^ 2 - 3) * (t * g / s)) =
      B * (-(-(2 * a)) / (2 * s ^ 2) + (q / s ^ 2 - 3) * (t * g / s))
    field_simp [hs]
  have hRatio : HasDerivAt (fun r => (flightFrameTimeWidth (p r) - 1) / S r)
      (g / s ^ 2) 0 := by
    have h := hV.fun_div hS (hs0 ▸ hs)
    rw [hp0, hs0] at h
    convert h using 1
    change g / s ^ 2 = (g * s - (w - 1) * (t * g)) / s ^ 2
    rw [show s = 1 + t * (w - 1) from rfl]
    congr 1
    ring
  have hFlux : HasDerivAt (fun r => flightFrameTimeFlux k t i (p r))
      (flightFrameTimeSlope k t i ξ) 0 := by
    have h := (hB.fun_mul hRatio).fun_mul (hShift i)
    simp only [hp0, hs0, ite_true] at h
    change HasDerivAt (fun r => flightFrameTimeBell k t (p r) *
      ((flightFrameTimeWidth (p r) - 1) / S r) * (k - p r) i) _ 0
    convert h using 1
    change B * (((a / s ^ 2 + (q / s ^ 2 - 3) * (t * g / s)) * ((w - 1) / s) +
      g / s ^ 2) * a - (w - 1) / s) = _
    change _ =
      (B * (a / s ^ 2 + (q / s ^ 2 - 3) * (t * g / s)) * ((w - 1) / s) +
        B * (g / s ^ 2)) * a + B * ((w - 1) / s) * (-1)
    ring
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp0.symm).unique hFlux

theorem flight_frame_time_law (k : Space3) {t : ℝ} (ht : 0 ≤ t) (ξ : Space3) :
    HasDerivAt (fun r => flightFrameTimeMass k r ξ)
      (∑ i : Axis, flightFrameTimeSlope k t i ξ) t ∧
    ∀ i : Axis, DifferentiableAt ℝ (flightFrameTimeFlux k t i) ξ ∧
      partialD (flightFrameTimeFlux k t i) i ξ = flightFrameTimeSlope k t i ξ := by
  refine ⟨timeLaw_temporal k ξ ht, fun i => ?_⟩
  have hf := timeLaw_flux_differentiable k ξ ht i
  exact ⟨hf, timeLaw_spatial k ξ ht i hf⟩

end QG.Scalar.Fields
