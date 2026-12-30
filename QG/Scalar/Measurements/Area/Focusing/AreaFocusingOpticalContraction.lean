import QG.Scalar.Measurements.Area.Focusing.AreaRaychaudhuri
import QG.Scalar.Fields.Reconstruction.CausalNormal
import QG.Scalar.Geometry.Spacetime.HarmonicEinstein
import QG.Geometry.Constraints.Gauge

/-! Contraction and normalization of the optical equation on the original ray. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry.Gauge (unit_expansion)

private theorem metricPair_zero_left (g : Tensor) (w : Four) : metricPair g 0 w = 0 := by
  simp [metricPair, ← QG.Scalar.Geometry.Gauge.coordinate_apply]

private theorem metricPair_zero_right (g : Tensor) (w : Four) : metricPair g w 0 = 0 := by
  simp [metricPair, ← QG.Scalar.Geometry.Gauge.coordinate_apply]

/-- Parallel transport on the actual affine line preserves each pair of vectors, with the
metric evaluated at the original points of that line. -/
theorem affineParallel_metricPair {g : Metric4} {O : Set Four} (hO : IsOpen O)
    (hsym : ∀ p ∈ O, (g p).IsSymm) {u K V W : ℝ → Four} {l b : ℝ}
    (h0 : (0 : ℝ) ∈ Ioo l b)
    (hIn : ∀ t ∈ Ioo l b, u t ∈ O)
    (hInv : ∀ t ∈ Ioo l b, IsUnit (g (u t)).det)
    (hMetric : ∀ t ∈ Ioo l b, ∀ i j, DifferentiableAt ℝ (fun x => g x i j) (u t))
    (hU : ∀ t ∈ Ioo l b, HasDerivAt u (K t) t)
    (hV : ∀ t ∈ Ioo l b, HasDerivAt V (-connectionAlong g (u t) (K t) (V t)) t)
    (hW : ∀ t ∈ Ioo l b, HasDerivAt W (-connectionAlong g (u t) (K t) (W t)) t) :
    ∀ t ∈ Ioo l b, metricPair (g (u t)) (V t) (W t) = metricPair (g (u 0)) (V 0) (W 0) := by
  have hD (t : ℝ) (ht : t ∈ Ioo l b) :
      HasDerivAt (fun s => metricPair (g (u s)) (V s) (W s)) 0 t := by
    have h := hasDerivAt_metricPair_covariant hO hsym (hIn t ht) (hInv t ht)
      (hMetric t ht) (hU t ht) (hV t ht) (hW t ht)
    simpa only [neg_add_cancel,metricPair_zero_left,metricPair_zero_right,add_zero] using h
  exact fun t ht => isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
    (fun s hs => (hD s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hD s hs).deriv) ht h0

/-- Nullness, orthogonality to the generator, and the screen Gram law on the
original ray follow from the affine and parallel connection equations. -/
theorem affineParallel_screen_gram {g : Metric4} {O : Set Four} (hO : IsOpen O)
    (hsym : ∀ p ∈ O, (g p).IsSymm) {u K : ℝ → Four} {S : ℝ → Space3 → Four}
    {l b : ℝ} (h0 : (0 : ℝ) ∈ Ioo l b)
    (hIn : ∀ t ∈ Ioo l b, u t ∈ O)
    (hInv : ∀ t ∈ Ioo l b, IsUnit (g (u t)).det)
    (hMetric : ∀ t ∈ Ioo l b, ∀ i j, DifferentiableAt ℝ (fun x => g x i j) (u t))
    (hU : ∀ t ∈ Ioo l b, HasDerivAt u (K t) t)
    (hK : ∀ t ∈ Ioo l b, HasDerivAt K (-connectionAlong g (u t) (K t) (K t)) t)
    (hS : ∀ t ∈ Ioo l b, ∀ v, HasDerivAt (fun s => S s v)
      (-connectionAlong g (u t) (K t) (S t v)) t)
    {n : Space3} (hn : ‖n‖ = 1) {E : Four →L[ℝ] Four}
    (hK0 : K 0 = E (-1,n)) (hS0 : ∀ v, S 0 v = E (0,v))
    (hE : ∀ v w, metricPair (g (u 0)) (E v) (E w) = minkowski v w) :
    ∀ t ∈ Ioo l b, metricPair (g (u t)) (K t) (K t) = 0 ∧
      (∀ v, metricPair (g (u t)) (K t) (S t v) = ⟪n,v⟫_ℝ) ∧
      ∀ v w, metricPair (g (u t)) (S t v) (S t w) = ⟪v,w⟫_ℝ := by
  intro t ht
  refine ⟨?_,?_,?_⟩
  · rw [affineParallel_metricPair hO hsym h0 hIn hInv hMetric hU hK hK t ht,hK0,hE]
    simp [minkowski,hn]
  · intro v
    rw [affineParallel_metricPair hO hsym h0 hIn hInv hMetric hU hK (fun s hs => hS s hs v) t ht,
      hK0,hS0,hE]
    simp [minkowski]
  · intro v w
    rw [affineParallel_metricPair hO hsym h0 hIn hInv hMetric hU
      (fun s hs => hS s hs v) (fun s hs => hS s hs w) t ht,hS0,hS0,hE]
    simp [minkowski]

/-- The trace-reversed Einstein–scalar equation contracted with the actual
affine velocity. This uses the same derivative of the same scalar field as
the optical density. -/
theorem affineRicci_eq_scalar_deriv_sq {c : Constants} {g : Metric4} {φ : Function4}
    {u : ℝ → Four} {v : Four} {t : ℝ}
    (hInv : IsUnit (g (u t)).det) (hSym : (g (u t)).IsSymm)
    (hField : fieldEq c g φ (u t) = 0) (hφ : DifferentiableAt ℝ φ (u t))
    (hu : HasDerivAt u v t) :
    metricPair (ricci g (u t)) v v = 8 * Real.pi * c.G * (deriv (φ ∘ u) t)^2 := by
  rw [(QG.Scalar.Geometry.Gauge.ricci_eq_scalarDyad_of_fieldEq hInv hSym hField).1]
  have hDer : deriv (φ ∘ u) t = ∑ i, d4 φ i (u t) * at4 v i := by
    rw [(hφ.hasFDerivAt.comp_hasDerivAt t hu).deriv]
    conv_lhs => rw [← unit_expansion v,map_sum]
    simp only [map_smul,smul_eq_mul,d4,mul_comm]
  rw [hDer]
  simp only [metricPair,QG.Scalar.Geometry.ADM.scalarDyad,Matrix.smul_apply,Matrix.of_apply,
    smul_eq_mul,pow_two,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold Constants.gamma
  ring

/-- Geometric optical expansion on the actual affine screen. The curvature term is the
Ricci contraction. The coefficient of the trace uses the two-dimensional trace-free
endomorphism `C⁻¹ C' / 2`, represented by the original normalized angular shape. -/
def OriginalOpticalExpansion (g : Metric4) (U : Rays) (n : Space3) (t : ℝ) : Prop :=
  let R := fun s => Real.sqrt (radiusSq g U s n)
  let C := shape g U n
  let θ := fun s => 2 * deriv R s / R s
  HasDerivAt θ (-(θ t)^2 / 2 -
    metricPair (ricci g (U n t)) (deriv (U n) t) (deriv (U n) t) -
    ((C t)⁻¹ * deriv C t * (C t)⁻¹ * deriv C t).trace / 4) t

private theorem radialSecond_of_expansion {R : ℝ → ℝ} {t K Q : ℝ}
    (hR : DifferentiableAt ℝ R t) (hPos : 0 < R t)
    (hExp : HasDerivAt (fun s => 2 * deriv R s / R s)
      (-(2 * deriv R t / R t)^2 / 2 - K - Q/4) t) :
    iteratedDeriv 2 R t = -R t * (K/2 + Q/8) := by
  let θ (s : ℝ) := 2 * deriv R s / R s
  have hEq : (fun s => θ s * R s / 2) =ᶠ[𝓝 t] deriv R := by
    filter_upwards [hR.continuousAt (lt_mem_nhds hPos)] with s hs
    change 0 < R s at hs
    dsimp [θ]
    field_simp [hs.ne']
  have hV := ((hExp.fun_mul hR.hasDerivAt).div_const (2 : ℝ)).congr_of_eventuallyEq hEq.symm
  rw [iteratedDeriv_succ,iteratedDeriv_one,hV.deriv]
  field_simp [hPos.ne']
  ring

/-- The literal affine focusing equation follows from the geometric expansion law and the
original field equation. The scalar and shape use the same affine ray, and the numerical
coefficient uses the fixed `κ² = 32πG`. -/
theorem originalFocusing_of_opticalExpansion {c : Constants} {g : Metric4} {φ : Function4}
    {U : Rays} {n : Space3} {t : ℝ}
    (hInv : IsUnit (g (U n t)).det) (hSym : (g (U n t)).IsSymm)
    (hField : fieldEq c g φ (U n t) = 0)
    (hφ : DifferentiableAt ℝ φ (U n t)) (hu : DifferentiableAt ℝ (U n) t)
    (hR : DifferentiableAt ℝ (fun s => Real.sqrt (radiusSq g U s n)) t)
    (hPos : 0 < Real.sqrt (radiusSq g U t n))
    (hOpt : OriginalOpticalExpansion g U n t) :
    iteratedDeriv 2 (fun s => Real.sqrt (radiusSq g U s n)) t =
      -4 * Real.pi * c.G * Real.sqrt (radiusSq g U t n) * rayFocusingDensity c g φ U n t := by
  let R := fun s => Real.sqrt (radiusSq g U s n)
  let C := shape g U n
  let Q := ((C t)⁻¹ * deriv C t * (C t)⁻¹ * deriv C t).trace
  have hRic := affineRicci_eq_scalar_deriv_sq hInv hSym hField hφ hu.hasDerivAt
  have h := radialSecond_of_expansion hR hPos hOpt
  change iteratedDeriv 2 R t = -R t *
    (metricPair (ricci g (U n t)) (deriv (U n) t) (deriv (U n) t) / 2 + Q/8) at h
  rw [hRic] at h
  change iteratedDeriv 2 R t = -4 * Real.pi * c.G * R t * ((deriv (φ ∘ U n) t)^2 + Q / c.kappa^2)
  rw [h, QG.Geometry.kappa_sq]
  unfold Constants.gamma
  have hπ := Real.pi_pos.ne'
  have hG := c.gravity.ne'
  field_simp [hπ,hG]
  ring

end QG.Scalar.Laboratory
