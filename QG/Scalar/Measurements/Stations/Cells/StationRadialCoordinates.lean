import QG.Scalar.Measurements.Stations.Cells.StationRadialIngoing
import QG.Scalar.Measurements.Stations.Cells.StationRadialRectangle
import QG.Scalar.Measurements.Stations.Cells.StationRadialSource

/-! The null-rectangle integrals in the coordinates of the bounded radial strip. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationRadialCoordinates_subst (t x θ y : ℝ) (hx : 0 < x) :
    let u := t-x
    let v := t+x
    let U := u+(v-u)*θ
    let V := v+2*y
    (((U+V)/2,(V-U)/2) : ℝ × ℝ) = (t+(x*θ+y),x*(1-θ)+y) ∧
      stationRadialCross u v U V = θ*y/(x*(1-θ)+y) ∧
      (U-v)*(V-v)/((v-u)^2*(V-U)) = -(1/(2*x)) * ((1-θ)*y/(x*(1-θ)+y)) := by
  intro u v U V
  have hDiff : V-U = 2*(x*(1-θ)+y) := by dsimp only [U, V, u, v]; ring
  have hGap : v-u = 2*x := by dsimp only [u, v]; ring
  have hUu : U-u = 2*x*θ := by dsimp only [U]; rw [hGap]; ring
  have hUv : U-v = -(2*x)*(1-θ) := by dsimp only [U, u, v]; ring
  have hVv : V-v = 2*y := by dsimp only [V]; ring
  refine ⟨?_, ?_, ?_⟩
  · apply Prod.ext
    · dsimp only [U, V, u, v]
      ring
    · change (V-U)/2 = _
      rw [hDiff]
      ring
  · rw [stationRadialCross, hUu, hVv, hGap, hDiff]
    by_cases hy : x*(1-θ)+y = 0
    · simp [hy]
    · field_simp [hx.ne', hy]
  · rw [hUv, hVv, hGap, hDiff]
    by_cases hy : x*(1-θ)+y = 0
    · simp [hy]
    · field_simp [hx.ne', hy]

private theorem stationRadialCoordinates_gate_mul (K : ℝ → ℝ → ℝ → ℝ → ℝ)
    (h : ℝ × ℝ → ℝ) (u v : ℝ) :
    (fun p : ℝ × ℝ => stationRadialGate K u v p.1 p.2 * h p) =
      fun p => if u ≤ p.1 ∧ p.1 ≤ v ∧ v ≤ p.2 then K u v p.1 p.2 * h p else 0 := by
  funext p
  simp only [stationRadialGate, ite_mul, zero_mul]

/-- The affine substitutions give the bounded-strip integral and the ingoing derivative. -/
theorem stationRadialCoordinates {P : ℝ → ℝ} {a : ℝ}
    (hP : ContDiff ℝ ∞ P)
    (hODE : ∀ t : ℝ, t*(1-t)*deriv (deriv P) t + (1-2*t)*deriv P t + a*P t = 0)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    {t x R T : ℝ} (hx : 0 < x) (hR : x ≤ R) (hT : 0 < T)
    (ht : ∀ p : ℝ × ℝ, t+T ≤ p.1 → g p = 0) :
    stationRadialNull P (stationRadialSource g) (t-x) (t+x) =
      stationRadialIntegral P R T 0 g (t,x) ∧
    stationRadialNullU P (stationRadialSource g) (t-x) (t+x) =
      stationRadialIngoing P T g (t,x) := by
  let u := t-x
  let v := t+x
  let h := stationRadialSource g
  let k (p : ℝ × ℝ) := stationRadialKernel P u v p.1 p.2 * h p
  let kU (p : ℝ × ℝ) := stationRadialKernelU P u v p.1 p.2 * h p
  let f (θ y : ℝ) := P (θ*y/(x*(1-θ)+y)) * g (t+(x*θ+y),x*(1-θ)+y)
  let fU (θ y : ℝ) := deriv P (θ*y/(x*(1-θ)+y)) * ((1-θ)*y/(x*(1-θ)+y)) *
    g (t+(x*θ+y),x*(1-θ)+y)
  have huv : u < v := by dsimp only [u, v]; linarith only [hx]
  have hGap : v-u = 2*x := by dsimp only [u, v]; ring
  obtain ⟨hCont, hSupp⟩ := stationRadialSource_regular hg hc
  have hInt : Integrable h := hCont.integrable_of_hasCompactSupport hSupp
  obtain ⟨hIntK, hIntKU, _, _⟩ := stationRadialPair_deriv hP hODE hInt huv
  have hStop (U : ℝ) (hU : U ∈ Icc u v) (V : ℝ) (hV : v+2*T ≤ V) : h (U,V) = 0 := by
    have hUL : t-x ≤ U := hU.1
    have hVL : t+x+2*T ≤ V := hV
    have hTime : t+T ≤ (U+V)/2 := by linarith only [hUL, hVL]
    simp only [h, stationRadialSource, ht ((U+V)/2,(V-U)/2) hTime, zero_div]
  have hRect : stationRadialNull P h u v =
      (v-u)*2 * ∫ θ in (0:ℝ)..1, ∫ y in (0:ℝ)..T, k (u+(v-u)*θ,v+2*y) := by
    unfold stationRadialNull stationRadialPair
    rw [stationRadialCoordinates_gate_mul]
    exact stationRadialRectangle huv hT k
      (stationRadialCoordinates_gate_mul _ _ _ _ ▸ hIntK)
      (fun U hU V hV => by dsimp only [k]; rw [hStop U hU V hV, mul_zero])
  have hRectU : stationRadialPair (stationRadialGate (stationRadialKernelU P)) h u v =
      (v-u)*2 * ∫ θ in (0:ℝ)..1, ∫ y in (0:ℝ)..T, kU (u+(v-u)*θ,v+2*y) := by
    unfold stationRadialPair
    rw [stationRadialCoordinates_gate_mul]
    exact stationRadialRectangle huv hT kU
      (stationRadialCoordinates_gate_mul _ _ _ _ ▸ hIntKU)
      (fun U hU V hV => by dsimp only [kU]; rw [hStop U hU V hV, mul_zero])
  have hEdge : (∫ V in Ici v, h (u,V)) = 2 * ∫ y in (0:ℝ)..T, h (u,v+2*y) :=
    stationRadialEdge hT _ (hStop u ⟨le_rfl, huv.le⟩)
  have hAt (θ y : ℝ) : k (u+(v-u)*θ,v+2*y) = (1/4) * f θ y := by
    obtain ⟨hPoint, hCross, _⟩ := stationRadialCoordinates_subst t x θ y hx
    dsimp only [k, h, f, stationRadialKernel, stationRadialSource]
    rw [hPoint, hCross]
    ring
  have hAtU (θ y : ℝ) : kU (u+(v-u)*θ,v+2*y) = (-(1/(2*x))/4) * fU θ y := by
    obtain ⟨hPoint, hCross, hFactor⟩ := stationRadialCoordinates_subst t x θ y hx
    dsimp only [kU, h, fU, stationRadialKernelU, stationRadialSource]
    rw [hPoint, hCross, hFactor]
    ring
  have hAtEdge (y : ℝ) : h (u,v+2*y) = (1/4) * g (t+y,x+y) := by
    have hPoint := (stationRadialCoordinates_subst t x 0 y hx).1
    have hPoint' : (((u+(v+2*y))/2,((v+2*y)-u)/2) : ℝ × ℝ) = (t+y,x+y) := by
      simpa only [mul_zero, add_zero, zero_add, sub_zero, mul_one] using hPoint
    dsimp only [h, stationRadialSource]
    rw [hPoint']
    ring
  change stationRadialNull P h u v = stationRadialIntegral P R T 0 g (t,x) ∧
    stationRadialNullU P h u v = stationRadialIngoing P T g (t,x)
  constructor
  · rw [hRect]
    simp_rw [hAt, intervalIntegral.integral_const_mul, hGap]
    have hRadius : stationRadialRadius R x = x := by
      rw [stationRadialRadius, min_eq_left hR, max_eq_right hx.le]
    simp only [stationRadialIntegral, hRadius, neg_zero, zero_mul, Real.exp_zero, mul_one, f]
    ring
  · unfold stationRadialNullU stationRadialIngoing
    rw [hRectU, hEdge]
    simp_rw [hAtU, hAtEdge, intervalIntegral.integral_const_mul, hGap]
    dsimp only [fU]
    field_simp [hx.ne']
    ring

end QG.Scalar.Measurements.Stations
