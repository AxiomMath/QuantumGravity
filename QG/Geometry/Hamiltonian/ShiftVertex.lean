import QG.Geometry.Hamiltonian.VertexFields
import QG.Geometry.Hamiltonian.ShiftIntegral
import QG.Geometry.Hamiltonian.CurvatureRay
import QG.Geometry.Hamiltonian.VolumeRay

/-! Curvature coefficients of the trace shift along the solved ray. -/

noncomputable section

open Filter Matrix
open scoped Topology

namespace QG.Geometry

open ScalarModel

variable {c : Constants}

theorem flatGamma_pureMetric (q : TT) (s : ℝ) (a i j : Axis) (x : Space3) :
    flatGamma (pureMetric q s) a i j x = s * flatGamma (tensorAt q) a i j x := by
  have hd (k i j : Axis) : entryD (pureMetric q s) k i j x = s * entryD (tensorAt q) k i j x := by
    change partialD (fun y => (1 : Mat3) i j + s * q.val i j y) k x =
      s * partialD (fun y => q.val i j y) k x
    have he : partialD (fun y => (1 : Mat3) i j + s * q.val i j y) k x =
        partialD (fun y => s * q.val i j y) k x := by simp only [partialD, fderiv_const_add]
    rw [he, partialD_scale]
  simp only [flatGamma, hd]
  ring

private theorem matCoeff_subtract {A B : ℝ → Mat3} (hA : RayMat A) (hB : RayMat B) (n : ℕ) :
    matCoeff n (fun t => A t - B t) = matCoeff n A - matCoeff n B := by
  ext i j
  exact rayCoeff_sub n (hA i j) (hB i j)

/-- The trace-shift curvature begins at degree four on the solved ray. -/
theorem shift_curv_coeffs (C : Chart c) (z : Label) (x : Space3) :
    let g (t : ℝ) := pureMetric z.1.1 (t * c.kappa)
    let h (t : ℝ) := metric c (t • z) (C.solve (t • z))
    let R (t : ℝ) := Matrix.of (ricci3 (g t) x)
    let Q : Mat3 := c.kappa • tensorAt z.1.1 x
    RayMat R → R 0 = 0 → (matCoeff 1 R).trace = 0 →
    (matCoeff 2 R).trace + dot3 Q (matCoeff 1 R) =
      c.kappa^2 * (curvCoeff 2 z.1.1 x - lapPair z.1.1 x) →
    (∀ n < 4, rayCoeff n (fun t => shiftCurv (h t) (g t) x) = 0) ∧
    rayCoeff 4 (fun t => shiftCurv (h t) (g t) x) =
      (rayPot C z 2).u x / 2 * (c.kappa^2 * (curvCoeff 2 z.1.1 x - lapPair z.1.1 x)) +
        gradientSquare (rayPot C z 2).u x / 2 := by
  intro g h R Q hR hR0 hR1 hR2
  let u (t : ℝ) := (C.solve (t • z)).u
  let ux (t : ℝ) := u t x
  let v : ℝ → ℝ := fun _ => 0
  let U := (rayPot C z 2).u x
  let V := (rayPot C z 3).u x
  let b (i : Axis) := partialD (rayPot C z 2).u i x
  have hProfile : Profile 1 3 u := by
    simpa only [u, rayLabel_apply] using (plane_bounds C (rayLabel z)).u 1
  have hu : AnalyticAt ℝ ux 0 := hProfile.bound.eval x
  have hu0 : ux 0 = 0 := by
    simpa only [rayPot, rayField, rayCoeff_zero, Pi.zero_apply] using congrFun (rayPot_zero C z).1 x
  have hu1 : rayCoeff 1 ux = 0 := congrFun (rayPot_one C z).1 x
  have hv : AnalyticAt ℝ v 0 := analyticAt_const
  have hv0 : v 0 = 0 := rfl
  have hvCoeff (n : ℕ) : rayCoeff n v = 0 := by simp [v, rayCoeff_const]
  have hQ : Q.trace = 0 := by simp [Q, Matrix.trace_smul, tensorAt_trace]
  have hhPoint (t : ℝ) : h t x = metricRay Q ux t := by
    ext i j
    simp only [h, metric, Matrix.of_apply, metricRay, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, Q, tensorAt, u, ux, kr]
    change (1 + ux t) * kr i j + c.kappa * (t * z.1.1.val i j x) =
      (1 + ux t) * kr i j + t * (c.kappa * z.1.1.val i j x)
    ring
  have hgPoint (t : ℝ) : g t x = metricRay Q v t := by
    simp only [g, pureMetric, metricRay, v, add_zero, one_smul, Q, smul_smul]
  let Ch := volumeMetricRay Q ux
  let Cg := volumeMetricRay Q v
  let A (t : ℝ) := Ch t - Cg t
  have hCh : RayMat Ch := volumeMetricRay_analytic Q hu hu0
  have hCg : RayMat Cg := volumeMetricRay_analytic Q hv hv0
  have hA : RayMat A := fun i j => (hCh i j).sub (hCg i j)
  obtain ⟨hCh0, hCh1, hCh2, hCh3⟩ := volumeMetricRay_coefficients hQ hu hu0 hu1
  obtain ⟨hCg0, hCg1, hCg2, hCg3⟩ := volumeMetricRay_coefficients hQ hv hv0 (hvCoeff 1)
  have hCh0' : Ch 0 = 1 := by simpa only [matCoeff_zero] using hCh0
  have hCg0' : Cg 0 = 1 := by simpa only [matCoeff_zero] using hCg0
  have hA0 : A 0 = 0 := by simp only [A, hCh0', hCg0', sub_self]
  have hA1 : matCoeff 1 A = 0 := by rw [matCoeff_subtract hCh hCg, hCh1, hCg1, sub_self]
  have hA2 : matCoeff 2 A = (U / 2) • (1 : Mat3) := by
    rw [matCoeff_subtract hCh hCg, hCh2, hCg2, hvCoeff]
    change _ = (rayCoeff 2 ux / 2) • (1 : Mat3)
    module
  have hA3 : matCoeff 3 A = (V / 2) • (1 : Mat3) + (U / 2) • Q := by
    rw [matCoeff_subtract hCh hCg, hCh3, hCg3, hvCoeff, hvCoeff]
    change _ = (rayCoeff 3 ux / 2) • (1 : Mat3) + (rayCoeff 2 ux / 2) • Q
    module
  let Ih (t : ℝ) := (metricRay Q ux t)⁻¹
  let Ig (t : ℝ) := (metricRay Q v t)⁻¹
  have hIh : RayMat Ih := metricRay_inverse_analytic Q hu hu0
  have hIg : RayMat Ig := metricRay_inverse_analytic Q hv hv0
  obtain ⟨hIh0, hIh1, _, _⟩ := metricRay_inverse_coefficients Q hu hu0 hu1
  obtain ⟨hIg0, hIg1, _, _⟩ := metricRay_inverse_coefficients Q hv hv0 (hvCoeff 1)
  have hIh0' : Ih 0 = 1 := by simpa only [matCoeff_zero] using hIh0
  have hIg0' : Ig 0 = 1 := by simpa only [matCoeff_zero] using hIg0
  have hDiff (a k : Axis) : AnalyticAt ℝ (fun t => Ih t a k - Ig t a k) 0 :=
    (hIh a k).sub (hIg a k)
  have hDiff1 (a k : Axis) : rayCoeff 1 (fun t => Ih t a k - Ig t a k) = 0 := by
    rw [rayCoeff_sub 1 (hIh a k) (hIg a k)]
    change matCoeff 1 Ih a k - matCoeff 1 Ig a k = 0
    rw [hIh1, hIg1, sub_self]
  let B (t : ℝ) (i : Axis) := partialD (u t) i x
  have hB (i : Axis) : AnalyticAt ℝ (fun t => B t i) 0 := (hProfile.diff i).bound.eval x
  have hBcoeff (n : ℕ) (i : Axis) :
      rayCoeff n (fun t => B t i) = partialD (rayPot C z n).u i x :=
    congrFun (hProfile.ray_diff n i) x
  have hB0 (i : Axis) : B 0 i = 0 := by
    rw [← rayCoeff_zero (fun t => B t i), hBcoeff, (rayPot_zero C z).1, partialD_zero]
    rfl
  have hB1 (i : Axis) : rayCoeff 1 (fun t => B t i) = 0 := by
    rw [hBcoeff, (rayPot_one C z).1, partialD_zero]
    rfl
  let S (t : ℝ) (a i j : Axis) := (kr a j * B t i + kr a i * B t j - kr i j * B t a) / 2
  let T (t : ℝ) (a i j : Axis) := (t * c.kappa) * flatGamma (tensorAt z.1.1) a i j x
  have hLinear (r : ℝ) (i : Axis) : AnalyticAt ℝ (fun t => r * B t i) 0 := analyticAt_const.mul (hB i)
  have hS (a i j : Axis) : AnalyticAt ℝ (fun t => S t a i j) 0 :=
    (((hLinear (kr a j) i).add (hLinear (kr a i) j)).sub (hLinear (kr i j) a)).div_const
  have hT (a i j : Axis) : AnalyticAt ℝ (fun t => T t a i j) 0 :=
    (analyticAt_id.mul analyticAt_const).mul analyticAt_const
  have hT0 (a i j : Axis) : T 0 a i j = 0 := by simp [T]
  have hS0 (a i j : Axis) : S 0 a i j = 0 := by simp [S, hB0]
  have hScoeff (n : ℕ) (a i j : Axis) : rayCoeff n (fun t => S t a i j) =
      (kr a j * rayCoeff n (fun t => B t i) + kr a i * rayCoeff n (fun t => B t j) -
        kr i j * rayCoeff n (fun t => B t a)) / 2 := by
    have hSum : AnalyticAt ℝ (fun t => kr a j * B t i + kr a i * B t j) 0 :=
      (hLinear (kr a j) i).add (hLinear (kr a i) j)
    dsimp only [S]
    rw [rayCoeff_div, rayCoeff_sub n hSum (hLinear (kr i j) a),
      rayCoeff_add n (hLinear (kr a j) i) (hLinear (kr a i) j),
      rayCoeff_scale, rayCoeff_scale, rayCoeff_scale]
  have hS1 (a i j : Axis) : rayCoeff 1 (fun t => S t a i j) = 0 := by simp [hScoeff, hB1]
  have hFlat (t : ℝ) (ht : DifferentiableAt ℝ (u t) x) (a i j : Axis) :
      flatGamma (h t) a i j x = T t a i j + S t a i j := by
    have hd (k i j : Axis) : entryD (h t) k i j x =
        kr i j * B t k + c.kappa * (t * entryD (tensorAt z.1.1) k i j x) := by
      change partialD (fun y => metric c (t • z) (C.solve (t • z)) y i j) k x = _
      rw [metric_partial c (t • z) (C.solve (t • z)) x ht]
      congr 1
      change c.kappa * partialD (fun y => t * z.1.1.val i j y) k x = _
      rw [partialD_scale]
      rfl
    simp only [flatGamma, hd, S, T]
    ring
  let D (t : ℝ) (a i j : Axis) := gamma3 (h t) x a i j - gamma3 (g t) x a i j
  let E (t : ℝ) (a i j : Axis) :=
    ∑ k, ((Ih t a k - Ig t a k) * T t k i j + Ih t a k * S t k i j)
  have hGerm (a i j : Axis) : (fun t => E t a i j) =ᶠ[𝓝 0] (fun t => D t a i j) := by
    filter_upwards [hProfile.smooth.differentiable] with t ht
    dsimp only [D, E]
    simp only [gamma_formula, hFlat t (ht x), g, flatGamma_pureMetric, hhPoint, hgPoint,
      Ih, Ig, T, mul_add, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have hTerm (a i j k : Axis) : AnalyticAt ℝ
      (fun t => (Ih t a k - Ig t a k) * T t k i j + Ih t a k * S t k i j) 0 :=
    ((hDiff a k).mul (hT k i j)).add ((hIh a k).mul (hS k i j))
  have hD (a i j : Axis) : AnalyticAt ℝ (fun t => D t a i j) 0 :=
    (Finset.analyticAt_fun_sum Finset.univ fun k _ => hTerm a i j k).congr (hGerm a i j)
  have hDcoeff (n : ℕ) (hn : n ≤ 2) (a i j : Axis) :
      rayCoeff n (fun t => D t a i j) = rayCoeff n (fun t => S t a i j) := by
    rw [← rayCoeff_congr n (hGerm a i j)]
    dsimp only [E]
    rw [rayCoeff_sum (F := fun k t => (Ih t a k - Ig t a k) * T t k i j + Ih t a k * S t k i j)
      n _ (fun k _ => hTerm a i j k)]
    have hItem (k : Axis) :
        rayCoeff n (fun t => (Ih t a k - Ig t a k) * T t k i j + Ih t a k * S t k i j) =
          (1 : Mat3) a k * rayCoeff n (fun t => S t k i j) := by
      have h₁ : AnalyticAt ℝ (fun t => (Ih t a k - Ig t a k) * T t k i j) 0 :=
        (hDiff a k).mul (hT k i j)
      have h₂ : AnalyticAt ℝ (fun t => Ih t a k * S t k i j) 0 := (hIh a k).mul (hS k i j)
      rw [rayCoeff_add n h₁ h₂, rayCoeff_mul n (hDiff a k) (hT k i j),
        rayCoeff_mul n (hIh a k) (hS k i j)]
      interval_cases n <;> norm_num [Finset.sum_range_succ, rayCoeff_zero,
        hDiff1, hT0, hS0, hS1, hIh0', hIg0']
    simp [hItem, Matrix.one_apply, ite_mul]
  have hD0 : D 0 = 0 := by
    funext a i j
    simpa only [rayCoeff_zero, hS0, Pi.zero_apply] using hDcoeff 0 (by decide) a i j
  have hD1 (a i j : Axis) : rayCoeff 1 (fun t => D t a i j) = 0 :=
    (hDcoeff 1 (by decide) a i j).trans (hS1 a i j)
  have hD2 (a i j : Axis) : rayCoeff 2 (fun t => D t a i j) =
      (b i * kr a j + b j * kr a i - b a * kr i j) / 2 := by
    rw [hDcoeff 2 (by decide), hScoeff, hBcoeff, hBcoeff, hBcoeff]
    dsimp only [b]
    ring
  have hDensity (t : ℝ) : shiftCurv (h t) (g t) x = dot3 (A t) (R t) + connBulk (Ch t) (D t) := by
    simp only [shiftCurv, densInv, hhPoint, hgPoint, A, Ch, Cg, volumeMetricRay, volumeRay, R, D]
  have hCoeff := curvature_ray_coeff hCh hA hR hD hCh0' hA0 hA1 hA2 hA3 hR0 hR1 hD0 hD1 hD2
  simpa only [hDensity, hR2, U, b, gradientSquare] using hCoeff

end QG.Geometry
