import QG.Geometry.Hamiltonian.VertexFields
import QG.Geometry.Hamiltonian.KineticRay
import QG.Geometry.Hamiltonian.VolumeRay
import QG.Geometry.Constraints.FrameConstraints

/-! Kinetic Taylor coefficients for the actual chart on a ray of Schwartz labels. -/

noncomputable section

open Matrix

namespace QG.Geometry
open ScalarModel

variable {c : Constants}

def localFourth (z : Label) (W : Mat3) (x : Space3) : ℝ :=
  let q := tensorAt z.1.1 x
  let p := tensorAt z.2.1 x
  let a (i : Axis) := partialD z.1.2 i x
  (W * W).trace / 2 + (q * (p * W + W * p)).trace +
    (q * p * q * p).trace / 2 - (q * p).trace ^ 2 / 4 +
    (q * q).trace / 8 * ((p * p).trace + z.2.2 x ^ 2 - ∑ i, (a i) ^ 2) +
    gradPair (q * q) a / 2

private theorem gradPair_scale (r : ℝ) (M : Mat3) (a : Axis → ℝ) :
    gradPair (r • M) a = r * gradPair M a := by
  simp only [gradPair, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem tensorAt_square (p : TT) (x : Space3) :
    (tensorAt p x * tensorAt p x).trace = tensorSquare p x := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, tensorAt, Matrix.of_apply, tensorSquare, pow_two]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [(tt_spec p).1 j i]

private theorem longitudinalAt_zero (x : Space3) : longitudinalAt 0 x = 0 := by
  ext i j
  simp [longitudinalAt, longitudinal, divergence]

private theorem longitudinalAt_trace (Y : Vector3) (x : Space3) : (longitudinalAt Y x).trace = 0 := by
  simp [longitudinalAt, Matrix.trace, longitudinal, divergence, kr, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Axis]
  ring

private theorem longitudinal_ray (C : Chart c) (z : Label) (x : Space3) :
    let T (t : ℝ) := longitudinalAt (C.solve (t • z)).Y x
    RayMat T ∧ ∀ n, matCoeff n T = longitudinalAt (rayPot C z n).Y x := by
  let B (i j : Axis) (t : ℝ) := partialD ((C.solve (t • z)).Y j) i x
  let S (t : ℝ) := ∑ k, B k k t
  let T (t : ℝ) := longitudinalAt (C.solve (t • z)).Y x
  let h := plane_bounds C (rayLabel z)
  have hB (i j : Axis) : AnalyticAt ℝ (B i j) 0 := ((h.Y 1 j).diff i).bound.eval x
  have hS : AnalyticAt ℝ S 0 := Finset.analyticAt_fun_sum _ fun k _ => hB k k
  have hBC (n : ℕ) (i j : Axis) :
      rayCoeff n (B i j) = partialD ((rayPot C z n).Y j) i x :=
    congrFun ((h.Y 1 j).ray_diff n i) x
  have hT (i j : Axis) : (fun t => T t i j) =
      fun t => B i j t + B j i t - (2 / 3 * kr i j) * S t := rfl
  have hscale (i j : Axis) : AnalyticAt ℝ (fun t => (2 / 3 * kr i j) * S t) 0 :=
    analyticAt_const.mul hS
  refine ⟨fun i j => ?_, fun n => ?_⟩
  · rw [hT]
    exact ((hB i j).add (hB j i)).sub (hscale i j)
  · ext i j
    rw [matCoeff_apply, hT, rayCoeff_sub (f := fun t => B i j t + B j i t) n ((hB i j).add (hB j i)) (hscale i j),
      rayCoeff_add n (hB i j) (hB j i), rayCoeff_scale]
    have hSC : rayCoeff n S = ∑ k, rayCoeff n (B k k) :=
      rayCoeff_sum n _ fun k _ => hB k k
    simp only [hSC, hBC, longitudinalAt, Matrix.of_apply, longitudinal, divergence]

theorem kinetic_coeffs (C : Chart c) (z : Label) (x : Space3) :
    let q := tensorAt z.1.1 x
    let p := tensorAt z.2.1 x
    let a (i : Axis) := partialD z.1.2 i x
    let W := vertexW C z x
    let D := longitudinalAt (rayPot C z 3).Y x
    let K := fun t : ℝ => kinetic c (t • z) (C.solve (t • z)) x
    rayCoeff 2 K = (tensorSquare z.2.1 x + z.2.2 x ^ 2 + gradientSquare z.1.2 x) / 2 ∧
    rayCoeff 3 K = c.kappa * ((p * W).trace + (q * p * p).trace - gradPair q a / 2) ∧
    rayCoeff 4 K = c.kappa * (p * D).trace + c.kappa ^ 2 *
      (localFourth z W x + vertexU C z x *
        (tensorSquare z.2.1 x - 3 * z.2.2 x ^ 2 + gradientSquare z.1.2 x) / 4) := by
  let q := tensorAt z.1.1 x
  let p := tensorAt z.2.1 x
  let a (i : Axis) := partialD z.1.2 i x
  let πs := z.2.2 x
  let W := vertexW C z x
  let D := longitudinalAt (rayPot C z 3).Y x
  let k := c.kappa
  let u (t : ℝ) := (C.solve (t • z)).u x
  let T (t : ℝ) := longitudinalAt (C.solve (t • z)).Y x
  let Q := k • q
  let H := metricRay Q u
  let Z (t : ℝ) := t • p + k • T t
  let L := volumeMetricRay Q u
  let v := volumeRay Q u
  let w := inverseVolumeRay Q u
  let U := rayCoeff 2 u
  let K (t : ℝ) := kinetic c (t • z) (C.solve (t • z)) x

  have hk : k ≠ 0 := (kappa_pos c).ne'
  have hu : AnalyticAt ℝ u 0 := ((plane_bounds C (rayLabel z)).u 0).bound.eval x
  have hu₀ : u 0 = 0 := by
    simpa only [rayPot, rayField, rayCoeff_zero, Pi.zero_apply, u] using
      congrFun (rayPot_zero C z).1 x
  have hu₁ : rayCoeff 1 u = 0 := congrFun (rayPot_one C z).1 x
  have hQU : Q.trace = 0 := by
    simp only [Q, q, trace_smul, tensorAt_trace, smul_zero]
  have hU : U = k ^ 2 * vertexU C z x := by
    change U = k ^ 2 * (U / k ^ 2)
    field_simp

  have hH : RayMat H := metricRay_analytic Q hu
  have hH₀ : H 0 = 1 := metricRay_zero Q hu₀
  obtain ⟨_, hH₁, hH₂, _⟩ := metricRay_coefficients Q hu hu₀ hu₁
  have hL : RayMat L := volumeMetricRay_analytic Q hu hu₀
  obtain ⟨hL₀, hL₁, hL₂, _⟩ := volumeMetricRay_coefficients hQU hu hu₀ hu₁
  have hw : AnalyticAt ℝ w 0 := inverseVolumeRay_analytic Q hu hu₀
  obtain ⟨hw₀, hw₁, hw₂, _⟩ := inverseVolumeRay_coefficients hQU hu hu₀ hu₁
  have hw₀' : w 0 = 1 := (rayCoeff_zero w).symm.trans hw₀
  have hw₂' : rayCoeff 2 w = (Q * Q).trace / 4 - 3 * U / 2 := by
    rw [hw₂, (volumeRay_coefficients hQU hu hu₀ hu₁).2.2.1]
    change -(3 * U / 2 - (Q * Q).trace / 4) = _
    ring

  obtain ⟨hT, hTC⟩ : RayMat T ∧ ∀ n, matCoeff n T = longitudinalAt (rayPot C z n).Y x :=
    longitudinal_ray C z x
  have hZ : RayMat Z := fun i j =>
    (analyticAt_id.mul analyticAt_const).add (analyticAt_const.mul (hT i j))
  have hZC (n : ℕ) : matCoeff n Z =
      (if n = 1 then 1 else (0 : ℝ)) • p + k • longitudinalAt (rayPot C z n).Y x := by
    ext i j
    simp only [matCoeff_apply, Z, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [rayCoeff_add (f := fun t : ℝ => t * p i j) (g := fun t => k * T t i j) n
      (analyticAt_id.mul analyticAt_const) (analyticAt_const.mul (hT i j)),
      rayCoeff_scale, ← matCoeff_apply, hTC]
    rw [show (fun t : ℝ => t * p i j) = (fun t : ℝ => p i j * t) from funext fun t => mul_comm t _,
      rayCoeff_scale, rayCoeff_id, mul_comm (p i j)]
  have hZ₀ : Z 0 = 0 := by
    simpa [matCoeff_zero, (rayPot_zero C z).2, longitudinalAt_zero] using hZC 0
  have hZ₁ : matCoeff 1 Z = p := by
    simpa [(rayPot_one C z).2, longitudinalAt_zero] using hZC 1
  have hZ₂ : matCoeff 2 Z = k • W := by simpa [W, vertexW] using hZC 2
  have hZ₃ : matCoeff 3 Z = k • D := by simpa [D] using hZC 3
  have hp : p.trace = 0 := tensorAt_trace z.2.1 x
  have hW : (k • W).trace = 0 := by
    simp only [W, vertexW, trace_smul, longitudinalAt_trace, smul_zero]

  have hmetric (t : ℝ) : metric c (t • z) (C.solve (t • z)) x = H t := by
    ext i j
    simp only [metric, H, metricRay, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, kr, Q, q, tensorAt, k, u, Prod.smul_fst,
      Submodule.coe_smul, Pi.smul_apply, _root_.smul_apply]
    ring
  have hmomentum (t : ℝ) : Z t = k • piTensor c (t • z) (C.solve (t • z)) x := by
    ext i j
    simp only [Z, T, piTensor, longitudinalAt, longitudinal, divergence, p, tensorAt,
      Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Prod.smul_fst,
      Prod.smul_snd, Submodule.coe_smul, Pi.smul_apply, _root_.smul_apply]
    dsimp only [k]
    field_simp [(kappa_pos c).ne']
    ring
  have heq : K = kineticRay H Z L w πs a := by
    funext t
    let P := piTensor c (t • z) (C.solve (t • z)) x
    have hsP : Pᵀ = P := Matrix.ext fun i j =>
      piTensor_symmetric c (t • z) (C.solve (t • z)) x j i
    have hsH : (H t)ᵀ = H t := by
      rw [← hmetric]
      exact Matrix.ext fun i j => metric_symmetric c (t • z) (C.solve (t • z)) x j i
    have hgrad (i : Axis) : partialD ((t • z).1.2 : Function3) i x = t * a i := by
      exact congrFun (partialD_scale t (z.1.2 : Function3) i) x
    have hgradSum :
        (∑ i, ∑ j, (H t)⁻¹ i j * (t * a i) * (t * a j)) =
          t ^ 2 * gradPair ((H t)⁻¹) a := by
      simp only [gradPair, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hcyclic : (P * (H t * P * H t)).trace = (H t * P * H t * P).trace :=
      trace_mul_comm _ _
    have hv : Real.sqrt (H t).det = v t := rfl
    have hwt : w t = (v t)⁻¹ := rfl
    have hLt : L t = v t • (H t)⁻¹ := rfl
    change kinetic c (t • z) (C.solve (t • z)) x = _
    unfold kinetic kineticRay
    simp only [hmetric, hmomentum, hgrad, hv, hwt, hLt, hgradSum,
      Prod.smul_snd, _root_.smul_apply, smul_eq_mul]
    change c.gamma / v t * (dot3 P (H t * P * H t) - (dot3 (H t) P)^2 / 2) +
      (t * πs)^2 / (2 * v t) + v t / 2 * (t^2 * gradPair ((H t)⁻¹) a) = _
    rw [dot3_trace P, dot3_trace (H t), hsP, hsH, hcyclic]
    simp only [show piTensor c (t • z) (C.solve (t • z)) x = P from rfl,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, trace_smul, smul_eq_mul, gradPair_scale]
    rw [show c.gamma = k ^ 2 / 2 by rw [show k ^ 2 = 2 * c.gamma from kappa_sq c]; ring]
    ring

  have hL₀' : L 0 = 1 := (matCoeff_zero L).symm.trans hL₀
  obtain ⟨_, _, h₂, h₃, h₄⟩ := kineticRay_coeffs πs a Q p (k • W) (k • D) U hH hZ hL hw
    hH₀ hH₁ hH₂ hZ₀ hZ₁ hZ₂ hZ₃ hp hW hL₀' hL₁ hL₂ hw₀' hw₁ hw₂'
  change rayCoeff 2 K = _ ∧ rayCoeff 3 K = _ ∧ rayCoeff 4 K = _
  rw [heq]
  have hpSquare : (p * p).trace = tensorSquare z.2.1 x := tensorAt_square z.2.1 x
  have haSquare : (∑ i, (a i)^2) = gradientSquare z.1.2 x := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h₂, hpSquare, haSquare]
  · rw [h₃]
    change _ = k * ((p * W).trace + (q * p * p).trace - gradPair q a / 2)
    simp only [Q, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, gradPair_scale]
    ring
  · rw [h₄]
    change _ = k * (p * D).trace + k ^ 2 * (localFourth z W x + _)
    simp only [Q, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, smul_smul,
      trace_smul, smul_eq_mul, gradPair_scale, hU]
    change _ = k * (p * D).trace + k ^ 2 *
      (((W * W).trace / 2 + (q * (p * W + W * p)).trace + (q * p * q * p).trace / 2 -
        (q * p).trace ^ 2 / 4 + (q * q).trace / 8 * ((p * p).trace + πs ^ 2 - ∑ i, (a i)^2) +
        gradPair (q * q) a / 2) +
        vertexU C z x * (tensorSquare z.2.1 x - 3 * πs ^ 2 + gradientSquare z.1.2 x) / 4)
    rw [hpSquare, haSquare]
    ring

end QG.Geometry
