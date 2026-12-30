import QG.Geometry.Hamiltonian.VertexFields
import QG.Geometry.Hamiltonian.CurvatureRay
import QG.Geometry.Hamiltonian.VolumeRay

/-! The Ricci and scalar curvature coefficients of a pure TT metric ray. -/

noncomputable section

open Filter Matrix
open scoped Topology

namespace QG.Geometry
open ScalarModel

theorem pure_metric_germ_scale (k : ℝ) (q : TT) :
    MetricGerm 5 (fun t : ℝ => pureMetric q (t * k)) := by
  refine ⟨fun i j => ⟨kr i j, ?_⟩, fun x => ?_⟩
  · let A := ContinuousLinearMap.toSpanSingleton ℝ (k • includeTest 8 0 (q.val i j))
    refine (SobGerm.of_linear (s := 7) (d := 0) A).congr (.of_forall fun t => ?_)
    funext x
    simp only [A, ContinuousLinearMap.toSpanSingleton_apply, map_smul, sobValue_test,
      BoundedContinuousFunction.smul_apply, smul_eq_mul, pureMetric, Matrix.add_apply,
      Matrix.smul_apply, tensorAt, Matrix.of_apply, Matrix.one_apply, kr]
    ring
  · simp [pureMetric]

theorem pure_metric_germ (c : Constants) (q : TT) :
    MetricGerm 5 (fun t : ℝ => pureMetric q (t * c.kappa)) :=
  pure_metric_germ_scale c.kappa q

theorem pure_curvature_analytic (q : TT) (x : Space3) :
    AnalyticAt ℝ (fun t => curvatureVolume (pureMetric q t) x) 0 := by
  have h : MetricGerm 5 (pureMetric q) := by
    simpa only [mul_one] using pure_metric_germ_scale 1 q
  exact (h.density.decay.eval x).mul (h.scalar.decay.eval x)

private theorem rayCoeff_one_quadratic {s d : ℕ} {f : ℝ → Function3}
    (h : SobGerm s d true f) (x : Space3) : rayCoeff 1 (fun t => f t x) = 0 := by
  obtain ⟨F, _, _, hF, hq⟩ := h
  let L := sobEval s d x
  have he : (fun t => f t x) =ᶠ[𝓝 0] L ∘ F := hF.mono fun _ hy => congrFun hy x
  have hd := L.hasFDerivAt.comp 0 (hq rfl).1
  rw [ContinuousLinearMap.comp_zero] at hd
  rw [rayCoeff_congr 1 he, rayCoeff_one]
  simpa only [_root_.zero_apply] using hd.hasDerivAt.deriv

private theorem flatRicci_pure_ray (c : Constants) (q : TT) (t : ℝ) (i j : Axis) (x : Space3) :
    flatRicci (pureMetric q (t * c.kappa)) i j x =
      (-c.kappa * grad2 (q.val i j) x / 2) * t := by
  let z : Label := t • (((q, 0), (0, 0)) : Label)
  let p : Potentials := ⟨0, 0⟩
  have hm : metric c z p = pureMetric q (t * c.kappa) := by
    funext y
    ext a b
    simp only [metric, p, Matrix.of_apply, Pi.zero_apply, add_zero, one_mul,
      pureMetric, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, tensorAt, kr]
    change (if a = b then 1 else 0) + c.kappa * (t * q.val a b y) =
      (if a = b then 1 else 0) + (t * c.kappa) * q.val a b y
    ring
  rw [← hm, flatRicci_TT c z (p := p) rfl i j]
  change -c.kappa * grad2 (fun y => t * q.val i j y) x / 2 = _
  simp only [grad2, partialD_scale, ← Finset.mul_sum]
  ring

private theorem tt_laplacian_trace (q : TT) (x : Space3) :
    (∑ i, grad2 (q.val i i) x) = 0 := by
  have h (j : Axis) : (∑ i, testD j (testD j (q.val i i))) = 0 := by
    rw [← map_sum, ← map_sum, tt_trace, map_zero, map_zero]
  simp only [grad2]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => by
    simpa only [_root_.sum_apply, testD_apply, FunLike.coe_zero, Pi.zero_apply] using
      congrArg (fun f : Test => f x) (h j)

private def pureRicciRay (c : Constants) (q : TT) (x : Space3) (t : ℝ) : Mat3 :=
  Matrix.of (ricci3 (pureMetric q (t * c.kappa)) x)

private theorem pure_ricci_ray_one (c : Constants) (q : TT) (x : Space3) (i j : Axis) :
    matCoeff 1 (pureRicciRay c q x) i j = -c.kappa * grad2 (q.val i j) x / 2 := by
  let g (t : ℝ) := pureMetric q (t * c.kappa)
  let R := pureRicciRay c q x
  let h := pure_metric_germ c q
  have hR : AnalyticAt ℝ (fun t => R t i j) 0 := (h.ricci i j).decay.eval x
  have herr := rayCoeff_one_quadratic (h.ricci_error i j) x
  change rayCoeff 1 (fun t => R t i j - flatRicci (g t) i j x) = 0 at herr
  have hflat : (fun t => flatRicci (g t) i j x) =
      fun t => (-c.kappa * grad2 (q.val i j) x / 2) * t :=
    funext fun t => flatRicci_pure_ray c q t i j x
  have ha : AnalyticAt ℝ (fun t => flatRicci (g t) i j x) 0 := by
    rw [hflat]
    exact analyticAt_const.mul analyticAt_id
  rw [rayCoeff_sub (f := fun t => R t i j)
    (g := fun t => flatRicci (g t) i j x) 1 hR ha,
    hflat, rayCoeff_scale, rayCoeff_id] at herr
  rw [ite_eq_left rfl, mul_one] at herr
  rw [matCoeff_apply]
  exact sub_eq_zero.mp herr

private theorem pure_ricci_ray_trace (c : Constants) (q : TT) (x : Space3) :
    (matCoeff 1 (pureRicciRay c q x)).trace = 0 := by
  unfold Matrix.trace
  simp only [diag_apply, pure_ricci_ray_one]
  rw [← Finset.sum_div, ← Finset.mul_sum, tt_laplacian_trace, mul_zero, zero_div]

private theorem pure_ricci_ray_pair (c : Constants) (q : TT) (x : Space3) :
    dot3 (c.kappa • tensorAt q x) (matCoeff 1 (pureRicciRay c q x)) =
      -c.kappa ^ 2 * lapPair q x / 2 := by
  unfold dot3 lapPair
  have he (i j : Axis) :
      (c.kappa • tensorAt q x) i j * matCoeff 1 (pureRicciRay c q x) i j =
        (-c.kappa ^ 2 / 2) * (q.val i j x * grad2 (q.val i j) x) := by
    simp only [pure_ricci_ray_one, Matrix.smul_apply, smul_eq_mul, tensorAt, Matrix.of_apply]
    ring
  simp only [he, ← Finset.mul_sum]
  ring

theorem pure_ricci_coeffs (c : Constants) (q : TT) (x : Space3) :
    let g (t : ℝ) := pureMetric q (t * c.kappa)
    let R (t : ℝ) := Matrix.of (ricci3 (g t) x)
    let Q : Mat3 := c.kappa • tensorAt q x
    RayMat R ∧ R 0 = 0 ∧ (matCoeff 1 R).trace = 0 ∧
    (matCoeff 2 R).trace + dot3 Q (matCoeff 1 R) =
      c.kappa ^ 2 * (curvCoeff 2 q x - lapPair q x) := by
  let g (t : ℝ) := pureMetric q (t * c.kappa)
  let R (t : ℝ) := Matrix.of (ricci3 (g t) x)
  let Q : Mat3 := c.kappa • tensorAt q x
  let z : ℝ → ℝ := fun _ => 0
  let L := volumeMetricRay Q z
  let h := pure_metric_germ c q
  have hR : RayMat R := fun i j => (h.ricci i j).decay.eval x
  have hR₀ : R 0 = 0 := by
    ext i j
    exact congrFun (h.ricci i j).at_zero x
  have hR₁ (i j : Axis) : matCoeff 1 R i j = -c.kappa * grad2 (q.val i j) x / 2 :=
    pure_ricci_ray_one c q x i j
  have htr : (matCoeff 1 R).trace = 0 := pure_ricci_ray_trace c q x
  have hdot : dot3 Q (matCoeff 1 R) = -c.kappa ^ 2 * lapPair q x / 2 :=
    pure_ricci_ray_pair c q x
  have hQ : Q.trace = 0 := by simp only [Q, tensorAt_trace, trace_smul, smul_zero]
  have hz : AnalyticAt ℝ z 0 := analyticAt_const
  have hz₀ : z 0 = 0 := rfl
  have hz₁ : rayCoeff 1 z = 0 := by simp [z, rayCoeff_const]
  have hL : RayMat L := volumeMetricRay_analytic Q hz hz₀
  obtain ⟨hL₀, hL₁, _, _⟩ := volumeMetricRay_coefficients hQ hz hz₀ hz₁
  have hL₀' : L 0 = 1 := by simpa only [matCoeff_zero] using hL₀
  have hg (t : ℝ) : g t x = metricRay Q z t := by
    simp only [g, pureMetric, metricRay, z, add_zero, one_smul, Q, smul_smul]
  have hv : (fun t => dot3 (L t) (R t)) = fun t => curvatureVolume (g t) x := by
    funext t
    simp only [L, R, volumeMetricRay, volumeRay, curvatureVolume, scalar3, dot3, hg,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Finset.mul_sum, mul_assoc]
  have hC₂ : rayCoeff 2 (fun t => curvatureVolume (g t) x) =
      c.kappa ^ 2 * curvCoeff 2 q x := by
    dsimp only [g, curvCoeff]
    exact rayCoeff_reparam (f := fun t => curvatureVolume (pureMetric q t) x) 2 c.kappa
      (pure_curvature_analytic q x)
  have he := ricci_ray_coeff_two hL hR hL₀' hL₁ hR₀
  rw [hv, hC₂] at he
  change RayMat R ∧ R 0 = 0 ∧ (matCoeff 1 R).trace = 0 ∧
    (matCoeff 2 R).trace + dot3 Q (matCoeff 1 R) =
      c.kappa ^ 2 * (curvCoeff 2 q x - lapPair q x)
  refine ⟨hR, hR₀, htr, ?_⟩
  calc
    _ = ((matCoeff 2 R).trace - dot3 Q (matCoeff 1 R)) + 2 * dot3 Q (matCoeff 1 R) := by ring
    _ = _ := by rw [← he, hdot]; ring

end QG.Geometry
