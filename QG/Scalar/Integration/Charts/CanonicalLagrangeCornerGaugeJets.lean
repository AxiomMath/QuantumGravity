import QG.Scalar.Integration.Charts.CanonicalLagrangeCornerEnd
import QG.Scalar.Fields.Peierls.MetricWaveVariation

/-! Coordinate-time lapse and shift jets in the spatial Lagrange current. -/

noncomputable section

open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Integration

open QG.ScalarModel QG.Scalar.Geometry.ADM QG.Scalar.Geometry.Gauge
open QG.Scalar.Fields
open private admTimeWeight shiftCoefficient admCoefficients_smooth
  normedFDeriv admCorner deriv_adm_ray affineTimeShiftCross_eq_admCorner
  from QG.Scalar.Integration.Charts.CanonicalLagrangeCornerEnd
open private det_affine_hasDerivAt matrixD_eq from QG.Scalar.Geometry.Spacetime.MetricDifferential

private def timeCovector (i : Index) : ℝ := if i = 0 then 1 else 0

/-- The isolated first jet of a coordinate-time lapse/shift variation.
The covector has half the time-time entry of the metric jet in its time slot. -/
def GaugeTimeMetricJet (v : Metric4) (p : ScalarModel.Four) (w : Index → ℝ) : Prop :=
  v p = 0 ∧ ∀ k i j, matrixD v k p i j =
    timeCovector k * (timeCovector i * w j + timeCovector j * w i)

private theorem gaugeTime_connectionNumerator {v : Metric4} {p : ScalarModel.Four} {w : Index → ℝ}
    (h : GaugeTimeMetricJet v p w) (b i j : Index) :
    connectionNumerator v p b i j = if i = 0 ∧ j = 0 then 2 * w b else 0 := by
  have he : connectionNumerator v p b i j =
      2 * timeCovector i * timeCovector j * w b := by
    simp only [connectionNumerator, h.2]
    ring
  rw [he]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [timeCovector, hi, hj]

private theorem gaugeTime_connectionVariation {v : Metric4} {p : ScalarModel.Four} {w : Index → ℝ}
    (h : GaugeTimeMetricJet v p w) (g : Metric4) (a i j : Index) :
    connectionVariation g v p a i j =
      if i = 0 ∧ j = 0 then ((g p)⁻¹ *ᵥ w) a else 0 := by
  by_cases hij : i = 0 ∧ j = 0
  · simp only [connectionVariation, h.1, raise, Matrix.mul_zero, neg_zero,
      Matrix.zero_apply, zero_mul, zero_add, gaugeTime_connectionNumerator h, ite_eq_left hij,
      mul_left_comm _ (2 : ℝ), ← Finset.mul_sum, mulVec, dotProduct]
    ring
  · simp [connectionVariation, h.1, raise, gaugeTime_connectionNumerator h, hij]

private theorem gaugeTime_boundaryFlux {v : Source} {p : ScalarModel.Four} {w : Index → ℝ}
    (h : GaugeTimeMetricJet v.1 p w) (hScalar : v.2 p = 0)
    (c : Constants) (g : Metric4) (φ : Function4) (a : Index) :
    einsteinScalarBoundaryFlux c g φ v a p =
      massElement (g p) * (c.gamma⁻¹ *
        ((g p)⁻¹ 0 0 * ((g p)⁻¹ *ᵥ w) a - (g p)⁻¹ 0 a * ((g p)⁻¹ *ᵥ w) 0)) := by
  simp [einsteinScalarBoundaryFlux, hScalar, gaugeTime_connectionVariation h,
    Fin.sum_univ_succ, Fin.succ_ne_zero]

private theorem gaugeTime_hasDerivAt_connectionVariation_background
    {g u v : Metric4} {p : ScalarModel.Four} {w : Index → ℝ}
    (hg : ∀ i j, DifferentiableAt ℝ (fun q => g q i j) p)
    (hv : ∀ i j, DifferentiableAt ℝ (fun q => v q i j) p)
    (h : GaugeTimeMetricJet v p w) (a i j : Index) :
    HasDerivAt (fun s : ℝ => connectionVariation (affineMetric g v s) u p a i j)
      (if i = 0 ∧ j = 0 then ((-raise (g p) (u p)) *ᵥ w) a else 0) 0 := by
  have hBase (s : ℝ) : affineMetric g v s p = g p := by simp [affineMetric, h.1]
  have hD (k a b : Index) : HasDerivAt
      (fun s => matrixD (affineMetric g v s) k p a b) (matrixD v k p a b) 0 := by
    change HasDerivAt (fun s => d4 (affineScalar (fun q => g q a b) (fun q => v q a b) s) k p) _ 0
    simp only [d4_affine (hg a b) (hv a b)]
    exact ((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add _ |>.congr_deriv (one_mul _)
  have hN (b : Index) : HasDerivAt
      (fun s => connectionNumerator (affineMetric g v s) p b i j)
      (connectionNumerator v p b i j) 0 :=
    ((hD i b j).add (hD j b i)).sub (hD b i j)
  have he := (HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) =>
    ((hN b).const_mul ((-raise (g p) (u p)) a b)).add
      (hasDerivAt_const (0 : ℝ) ((g p)⁻¹ a b * connectionNumerator u p b i j))).div_const 2
  simp only [add_zero, gaugeTime_connectionNumerator h] at he
  have hr : (∑ b, (-raise (g p) (u p)) a b *
      (if i = 0 ∧ j = 0 then 2 * w b else 0)) / 2 =
      if i = 0 ∧ j = 0 then ((-raise (g p) (u p)) *ᵥ w) a else 0 := by
    by_cases hij : i = 0 ∧ j = 0
    · simp only [ite_eq_left hij, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum, mulVec, dotProduct]
      ring
    · simp [hij]
  rw [hr] at he
  simpa only [connectionVariation, hBase, Pi.add_apply] using he

private theorem gaugeTime_hasDerivAt_boundaryFlux_background
    {g : Metric4} {φ : Function4} {u v : Source} {p : ScalarModel.Four} {w : Index → ℝ}
    (hg : ∀ i j, DifferentiableAt ℝ (fun q => g q i j) p)
    (hv : ∀ i j, DifferentiableAt ℝ (fun q => v.1 q i j) p)
    (h : GaugeTimeMetricJet v.1 p w) (hScalar : v.2 = 0)
    (c : Constants) (a : Index) :
    HasDerivAt (fun s : ℝ => einsteinScalarBoundaryFlux c (affineMetric g v.1 s)
      (affineScalar φ v.2 s) u a p)
      (massElement (g p) * (c.gamma⁻¹ *
        ((g p)⁻¹ 0 0 * (((-raise (g p) (u.1 p)) *ᵥ w) a) -
          (g p)⁻¹ 0 a * (((-raise (g p) (u.1 p)) *ᵥ w) 0)))) 0 := by
  have hBase (s : ℝ) : affineMetric g v.1 s p = g p := by simp [affineMetric, h.1]
  have hφ (s : ℝ) : affineScalar φ v.2 s = φ := by funext q; simp [affineScalar, hScalar]
  have hΓ (b i j : Index) := gaugeTime_hasDerivAt_connectionVariation_background
    (u := u.1) hg hv h b i j
  have h₁ := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (hΓ a j i).const_mul ((g p)⁻¹ i j)
  have h₂ := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (hΓ j j i).const_mul ((g p)⁻¹ i a)
  have hD := (((h₁.sub h₂).const_mul c.gamma⁻¹).sub
    (hasDerivAt_const (0 : ℝ) (u.2 p * ∑ j, (g p)⁻¹ a j * d4 φ j p))).const_mul (massElement (g p))
  simpa [einsteinScalarBoundaryFlux, hBase, hφ, Fin.sum_univ_succ, Fin.succ_ne_zero] using hD

/-- The spatial Lagrange current is evaluated on one isolated coordinate-time
lapse/shift jet. Inverse and volume rates refer to the other direction. -/
theorem lagrangeCurrent_gaugeTimeMetricJet
    {g : Metric4} {φ : Function4} {u v : Source} {p : ScalarModel.Four} {w : Index → ℝ}
    (hg : ∀ i j, DifferentiableAt ℝ (fun q => g q i j) p)
    (hv : ∀ i j, DifferentiableAt ℝ (fun q => v.1 q i j) p)
    (hG : IsUnit (g p).det) (h : GaugeTimeMetricJet v.1 p w) (hScalar : v.2 = 0)
    (c : Constants) (a : Index)
    {dm : ℝ} (hMass : HasDerivAt (fun s : ℝ => massElement (affineMetric g u.1 s p)) dm 0) :
    einsteinScalarLagrangeCurrent c g φ u v a p =
      c.gamma⁻¹ *
        ((dm * (g p)⁻¹ 0 0 + massElement (g p) * (-raise (g p) (u.1 p)) 0 0) *
          ((g p)⁻¹ *ᵥ w) a -
        (dm * (g p)⁻¹ 0 a + massElement (g p) * (-raise (g p) (u.1 p)) 0 a) *
          ((g p)⁻¹ *ᵥ w) 0) := by
  let G := g p
  let M := -raise (g p) (u.1 p)
  have hI (i j : Index) :
      HasDerivAt (fun s : ℝ => (affineMetric g u.1 s p)⁻¹ i j) (M i j) 0 :=
    hasDerivAt_inverseMetric_entry G (u.1 p) hG i j
  have hW (i : Index) :
      HasDerivAt (fun s : ℝ => ((affineMetric g u.1 s p)⁻¹ *ᵥ w) i) ((M *ᵥ w) i) 0 :=
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (hI i j).mul_const (w j)
  have hD := hMass.mul ((((hI 0 0).mul (hW a)).sub ((hI 0 a).mul (hW 0))).const_mul c.gamma⁻¹)
  have hEq (s : ℝ) := gaugeTime_boundaryFlux h (by simp [hScalar]) c
    (affineMetric g u.1 s) (affineScalar φ u.2 s) a
  have hL := hD.congr_of_eventuallyEq (.of_eq (funext hEq))
  have hR := gaugeTime_hasDerivAt_boundaryFlux_background (φ := φ) (u := u) hg hv h hScalar c a
  rw [einsteinScalarLagrangeCurrent, hL.deriv, hR.deriv, affineMetric_zero]
  simp only [M, Pi.mul_apply, Pi.sub_apply, affineMetric_zero]
  ring

/-- Algebraic cancellation of the lapse/shift time jet. The first two
quotients on the left are the linearized ADM shifts. The factors
`-(dm * K + m * dK)` and `m * K * W₀` are the two lapse-weight rates. -/
theorem affineCorner_gaugeTimeJet_coefficient (γ m dm K T dK dT Wa W₀ : ℝ) (hK : K ≠ 0) :
    (m * K * W₀ * (-dT / K + T * dK / K ^ 2) -
        (-(dm * K + m * dK)) * (Wa - T * W₀ / K)) / γ =
      γ⁻¹ * ((dm * K + m * dK) * Wa - (dm * T + m * dT) * W₀) := by
  field_simp [hK]
  ring

private def gaugeMatrix (w : Index → ℝ) : Tensor :=
  vecMulVec timeCovector w + vecMulVec w timeCovector

private theorem gaugeMatrix_entry (w : Index → ℝ) (i j : Index) :
    gaugeMatrix w i j = timeCovector i * w j + timeCovector j * w i := by
  simp [gaugeMatrix, vecMulVec_apply, mul_comm]

private theorem gaugeMatrix_symm (w : Index → ℝ) : (gaugeMatrix w).IsSymm := by
  ext i j
  simp [gaugeMatrix_entry, add_comm]

private theorem invGauge_trace {G : Tensor} (hs : G.IsSymm) (w : Index → ℝ) :
    (G⁻¹ * gaugeMatrix w).trace = 2 * (G⁻¹ *ᵥ w) 0 := by
  have h0 : timeCovector = Pi.single 0 1 := by
    funext j
    by_cases hj : j = 0 <;> simp [timeCovector, hj]
  rw [gaugeMatrix, mul_add, mul_vecMulVec, mul_vecMulVec, trace_add,
    trace_vecMulVec, trace_vecMulVec, h0, mulVec_single_one, dotProduct_single_one]
  have he : (G⁻¹).col 0 = (G⁻¹) 0 := by
    funext j
    exact hs.inv.apply 0 j
  rw [he]
  change (G⁻¹ *ᵥ w) 0 + (G⁻¹ *ᵥ w) 0 = _
  ring

private theorem invGauge_raise {G : Tensor} (hs : G.IsSymm) (w : Index → ℝ) (j : Index) :
    (-raise G (gaugeMatrix w)) 0 j =
      -(G⁻¹ 0 0 * (G⁻¹ *ᵥ w) j + (G⁻¹ *ᵥ w) 0 * G⁻¹ 0 j) := by
  have h0 : timeCovector = Pi.single 0 1 := by
    funext j
    by_cases hj : j = 0 <;> simp [timeCovector, hj]
  have ht : (G⁻¹)ᵀ = G⁻¹ := hs.inv
  rw [raise, gaugeMatrix, mul_add, mul_vecMulVec, mul_vecMulVec, add_mul,
    vecMulVec_mul, vecMulVec_mul, ← ht, vecMul_transpose, vecMul_transpose, ht, h0,
    mulVec_single_one]
  simp only [Matrix.neg_apply, Matrix.add_apply, vecMulVec_apply, col_apply]
  rw [hs.inv.apply 0 j]

private theorem massElement_affine_hasDerivAt (G U : Tensor) (hG : G.det < 0) :
    HasDerivAt (fun s : ℝ => massElement (G + s • U))
      (massElement G * ((G⁻¹ * U).trace / 2)) 0 := by
  have hD := ((det_affine_hasDerivAt G U (isUnit_iff_ne_zero.mpr hG.ne)).neg.sqrt
    (by simpa using (neg_ne_zero.mpr hG.ne)))
  apply hD.congr_deriv
  change -(G.det * (G⁻¹ * U).trace) / (2 * Real.sqrt (-(G + (0 : ℝ) • U).det)) = _
  rw [zero_smul, add_zero]
  have hm := Real.sq_sqrt (neg_nonneg.mpr hG.le)
  have hn := (Real.sqrt_pos.2 (neg_pos.mpr hG)).ne'
  unfold massElement
  field_simp
  linear_combination -((G⁻¹ * U).trace) * hm

private theorem inverseADM_coefficients {G : Tensor} (hs : G.IsSymm)
    (hh : (spatialBlock G).PosDef) (hL : 0 < blockLapseSq G) (i : Axis) :
    G.det < 0 ∧
      G⁻¹ 0 0 ≠ 0 ∧
      admTimeWeight G = -(massElement G * G⁻¹ 0 0) ∧
      shiftCoefficient i G = -(G⁻¹ 0 i.succ) / G⁻¹ 0 0 := by
  let H := spatialBlock G
  let N := blockLapse G
  let V := shiftOf G
  have hN : 0 < N := Real.sqrt_pos.2 hL
  have hA : assemble H N V = G :=
    reconstruct_of_blocks hs (isUnit_iff_ne_zero.mpr hh.det_pos.ne') hL.le
  have d := inv_assemble_mulVec H N V hh hN (Pi.single 0 1)
  have hk := congrFun d (0 : Index)
  have ht := congrFun d i.succ
  simp [hA, col_apply, Fin.succ_ne_zero] at hk ht
  have hzero : (fun _ : Axis => (0 : ℝ)) = 0 := rfl
  rw [hzero, mulVec_zero, Pi.zero_apply, zero_add] at ht
  have hz : G⁻¹ 0 0 ≠ 0 := by rw [hk]; exact div_ne_zero (neg_ne_zero.mpr (inv_ne_zero hN.ne')) hN.ne'
  have hm : massElement G = N * Real.sqrt H.det := by
    rw [← hA]
    exact massElement_assemble H N V hh hN
  refine ⟨?_,hz,?_,?_⟩
  · rw [← hA, det_assemble _ _ _ (isHermitian_iff_isSymm.mp hh.1)]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hN)) hh.det_pos
  · change Real.sqrt H.det / N = _
    rw [hm, hk]
    field_simp
  · change V i = _
    rw [← hs.inv.apply 0 i.succ, hk, ht]
    field_simp

private theorem admRate_inverse {G U : Tensor}
    (h : ∀ᶠ s : ℝ in 𝓝 0, let A := G + s • U
      A.IsSymm ∧ (spatialBlock A).PosDef ∧ 0 < blockLapseSq A)
    (i : Axis) :
    let m := massElement G
    let dm := m * ((G⁻¹ * U).trace / 2)
    let K := G⁻¹ 0 0
    let T := G⁻¹ 0 i.succ
    let dK := (-raise G U) 0 0
    let dT := (-raise G U) 0 i.succ
    fderiv ℝ admTimeWeight G U = -(dm * K + m * dK) ∧
      fderiv ℝ (shiftCoefficient i) G U = -dT / K + T * dK / K ^ 2 := by
  have hG : G.IsSymm ∧ (spatialBlock G).PosDef ∧ 0 < blockLapseSq G := by
    simpa using h.self_of_nhds
  obtain ⟨hdet,hK,_,_⟩ := inverseADM_coefficients hG.1 hG.2.1 hG.2.2 i
  obtain ⟨hR,hS⟩ := admCoefficients_smooth hG.2.1.det_pos hG.2.2
  have hd := isUnit_iff_ne_zero.mpr hdet.ne
  have hm := massElement_affine_hasDerivAt G U hdet
  have hk := hasDerivAt_inverseMetric_entry G U hd 0 0
  have ht := hasDerivAt_inverseMetric_entry G U hd 0 i.succ
  have hr := (hm.mul hk).neg
  have hv := ht.neg.div hk (by simpa using hK)
  have hrEq := h.mono fun s hs => (inverseADM_coefficients hs.1 hs.2.1 hs.2.2 i).2.2.1
  have hvEq := h.mono fun s hs => (inverseADM_coefficients hs.1 hs.2.1 hs.2.2 i).2.2.2
  have hrD := (hr.congr_of_eventuallyEq hrEq).deriv
  have hvD := (hv.congr_of_eventuallyEq hvEq).deriv
  dsimp only
  constructor
  · calc
      _ = deriv (fun s : ℝ => admTimeWeight (G + s • U)) 0 :=
        (deriv_adm_ray (U := U) (hR.differentiableAt (by decide))).symm
      _ = _ := by simpa only [zero_smul, add_zero] using hrD
  · calc
      _ = deriv (fun s : ℝ => shiftCoefficient i (G + s • U)) 0 :=
        (deriv_adm_ray (U := U) ((hS i).differentiableAt (by decide))).symm
      _ = _ := by
        rw [hvD]
        simp only [Pi.neg_apply, zero_smul, add_zero]
        field_simp [hK]; ring

private theorem admGaugeRay_regular {G : Tensor} (hs : G.IsSymm)
    (hh : (spatialBlock G).PosDef) (hL : 0 < blockLapseSq G) (w : Index → ℝ) :
    ∀ᶠ s : ℝ in 𝓝 0, let A := G + s • gaugeMatrix w
      A.IsSymm ∧ (spatialBlock A).PosDef ∧ 0 < blockLapseSq A := by
  have hreg : ∀ i j, ContDiffOn ℝ ∞ (fun s : ℝ => (G + s • gaugeMatrix w) i j) Set.univ := by
    intro i j
    change ContDiffOn ℝ ∞ (fun s : ℝ => G i j + s * gaugeMatrix w i j) Set.univ
    fun_prop
  obtain ⟨O,ho,h0,_,hpos,_,_,_⟩ := exists_parameterADM_patch isOpen_univ
    (Set.mem_univ (0 : ℝ)) hreg (fun s _ => hs.add ((gaugeMatrix_symm w).smul s))
    (by simpa using hh) (by simpa using hL)
  filter_upwards [ho.mem_nhds h0] with s hn
  exact ⟨hs.add ((gaugeMatrix_symm w).smul s), (hpos s hn).1,
    Real.sqrt_pos.mp (hpos s hn).2.1⟩

private theorem admCorner_gaugeMatrix {G U : Tensor} (w : Index → ℝ) (c : Constants)
    (h : ∀ᶠ s : ℝ in 𝓝 0, let A := G + s • U
      A.IsSymm ∧ (spatialBlock A).PosDef ∧ 0 < blockLapseSq A)
    (i : Axis) :
    let m := massElement G
    let dm := m * ((G⁻¹ * U).trace / 2)
    let K := G⁻¹ 0 0
    let T := G⁻¹ 0 i.succ
    let dK := (-raise G U) 0 0
    let dT := (-raise G U) 0 i.succ
    let W := G⁻¹ *ᵥ w
    admCorner c G U (gaugeMatrix w) i =
      c.gamma⁻¹ * ((dm * K + m * dK) * W i.succ - (dm * T + m * dT) * W 0) := by
  have hG : G.IsSymm ∧ (spatialBlock G).PosDef ∧ 0 < blockLapseSq G := by
    simpa using h.self_of_nhds
  have hK := (inverseADM_coefficients hG.1 hG.2.1 hG.2.2 i).2.1
  obtain ⟨hrU,hvU⟩ := admRate_inverse h i
  obtain ⟨hrW,hvW⟩ := admRate_inverse (admGaugeRay_regular hG.1 hG.2.1 hG.2.2 w) i
  dsimp only at hrU hvU hrW hvW ⊢
  have hRW : fderiv ℝ admTimeWeight G (gaugeMatrix w) =
      massElement G * G⁻¹ 0 0 * (G⁻¹ *ᵥ w) 0 := by
    rw [hrW, invGauge_trace hG.1, invGauge_raise hG.1]
    ring
  have hVW : fderiv ℝ (shiftCoefficient i) G (gaugeMatrix w) =
      (G⁻¹ *ᵥ w) i.succ - G⁻¹ 0 i.succ * (G⁻¹ *ᵥ w) 0 / G⁻¹ 0 0 := by
    rw [hvW, invGauge_raise hG.1, invGauge_raise hG.1]
    field_simp [hK]; ring
  calc
    _ = ((fderiv ℝ admTimeWeight G (gaugeMatrix w)) * (fderiv ℝ (shiftCoefficient i) G U) -
        (fderiv ℝ admTimeWeight G U) * (fderiv ℝ (shiftCoefficient i) G (gaugeMatrix w))) / c.gamma := rfl
    _ = _ := by
      rw [hRW, hVW, hrU, hvU]
      exact affineCorner_gaugeTimeJet_coefficient _ _ _ _ _ _ _ _ _ hK

private theorem lineCorner_hasDerivAt {G U V : ℝ → Tensor} {t : ℝ} {V' : Tensor}
    (hG : DifferentiableAt ℝ G t) (hU : DifferentiableAt ℝ U t)
    (hV : HasDerivAt V V' t) (hV0 : V t = 0)
    (hd : 0 < (spatialBlock (G t)).det) (hL : 0 < blockLapseSq (G t))
    (c : Constants) (i : Axis) :
    HasDerivAt (fun s => admCorner c (G s) (U s) (V s) i)
      (admCorner c (G t) (U t) V' i) t := by
  obtain ⟨hR,hS⟩ := admCoefficients_smooth hd hL
  have hR' := ((hR.fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)).comp t hG
  have hS' := (((hS i).fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)).comp t hG
  have hRV : HasDerivAt (fun s => normedFDeriv admTimeWeight (G s) (V s))
      (normedFDeriv admTimeWeight (G t) V') t := by
    simpa only [normedFDeriv, Function.comp_apply, hV0, map_zero, zero_add] using hR'.hasDerivAt.clm_apply hV
  have hSV : HasDerivAt (fun s => normedFDeriv (shiftCoefficient i) (G s) (V s))
      (normedFDeriv (shiftCoefficient i) (G t) V') t := by
    simpa only [normedFDeriv, Function.comp_apply, hV0, map_zero, zero_add] using hS'.hasDerivAt.clm_apply hV
  have hRU := hR'.hasDerivAt.clm_apply hU.hasDerivAt
  have hSU := hS'.hasDerivAt.clm_apply hU.hasDerivAt
  simpa only [admCorner, normedFDeriv, Function.comp_apply, hV0, map_zero, zero_mul,
    mul_zero, zero_add, add_zero, Pi.mul_apply, Pi.sub_apply] using ((hRV.mul hSU).sub (hRU.mul hSV)).div_const c.gamma

/-- The time derivative of the actual crossed ADM shift equals the spatial
Lagrange current for an isolated lapse/shift time jet on a positive ADM patch. -/
theorem d4_crossedShift_eq_lagrangeCurrent_of_gaugeTimeMetricJet
    {g : Metric4} {φ : Function4} {u v : Source} {p : ScalarModel.Four} {w : Index → ℝ}
    (H : AffineTimePlane g φ u v p)
    (hg : DifferentiableAt ℝ g p) (hu : DifferentiableAt ℝ u.1 p)
    (hv : DifferentiableAt ℝ v.1 p) (h : GaugeTimeMetricJet v.1 p w)
    (hScalar : v.2 = 0) (c : Constants) (i : Axis) :
    d4 (boundaryCrossedShift c g u v i) 0 p =
      einsteinScalarLagrangeCurrent c g φ u v i.succ p := by
  have hG := H.positive _ H.center
  simp only [timePlaneMetric, affineMetric_zero] at hG
  have hdet := (inverseADM_coefficients hG.1 hG.2.1 hG.2.2 i).1
  have hpath := (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hD : fderiv ℝ v.1 p (1,0) = gaugeMatrix w := by
    change fderiv ℝ v.1 p (unit4 0) = _
    rw [← matrixD_eq hv]
    ext a b
    rw [h.2, gaugeMatrix_entry]
    simp [timeCovector]
  have hvT : HasDerivAt (fun t => v.1 (t,p.2)) (gaugeMatrix w) p.1 := by
    have hvt := hv.hasFDerivAt.comp_hasDerivAt p.1 hpath
    change HasDerivAt (fun t => v.1 (t,p.2)) (fderiv ℝ v.1 p (1,0)) p.1 at hvt
    exact hD ▸ hvt
  have hgT := hg.hasFDerivAt.comp_hasDerivAt p.1 hpath
  have huT := hu.hasFDerivAt.comp_hasDerivAt p.1 hpath
  have hC := lineCorner_hasDerivAt hgT.differentiableAt huT.differentiableAt hvT
    h.1 hG.2.1.det_pos hG.2.2 c i
  have hlocal : ∀ᶠ t in 𝓝 p.1, (((0,0),(t,p.2)) : TimePlanePoint) ∈ H.domain := by
    apply (continuousAt_const.prodMk hpath.continuousAt).eventually
    exact H.isOpen.mem_nhds H.center
  have hCEq := hlocal.mono fun t ht => affineTimeShiftCross_eq_admCorner
    (show AffineTimePlane g φ u v (t,p.2) from { H with center := ht }) c i
  have hCD := (hC.congr_of_eventuallyEq hCEq).deriv
  have hline : ∀ᶠ s : ℝ in 𝓝 0, let A := g p + s • u.1 p
      A.IsSymm ∧ (spatialBlock A).PosDef ∧ 0 < blockLapseSq A := by
    have hp : ContinuousAt (fun s : ℝ => (((s,0),p) : TimePlanePoint)) 0 :=
      ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousAt
    have hnear := hp.eventually (H.isOpen.mem_nhds H.center)
    filter_upwards [hnear] with s hs
    simpa only [timePlaneMetric, affineMetric, zero_smul, add_zero] using H.positive _ hs
  rw [show p = (p.1,p.2) from rfl, d4_time
    ((H.affineTimeShiftCross_smooth c i).differentiableAt (by simp)), hCD]
  change admCorner c (g p) (u.1 p) (gaugeMatrix w) i = _
  rw [admCorner_gaugeMatrix w c hline]
  exact (lagrangeCurrent_gaugeTimeMetricJet (φ := φ) (u := u)
    (fun a b => by
      let E : Tensor →ₗ[ℝ] ℝ := ⟨⟨fun M => M a b, fun _ _ => rfl⟩, fun _ _ => rfl⟩
      exact E.toContinuousLinearMap.differentiableAt.comp p hg)
    (fun a b => by
      let E : Tensor →ₗ[ℝ] ℝ := ⟨⟨fun M => M a b, fun _ _ => rfl⟩, fun _ _ => rfl⟩
      exact E.toContinuousLinearMap.differentiableAt.comp p hv)
    (isUnit_iff_ne_zero.mpr hdet.ne) h hScalar c i.succ
    (massElement_affine_hasDerivAt (g p) (u.1 p) hdet)).symm

end QG.Scalar.Integration
