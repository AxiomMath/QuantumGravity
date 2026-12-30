import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackMetricFrame

/-! The Cartesian metric and scalar reconstructed from the physical Bondi
lapse, clock, shift, and screen tensor. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open QG.Scalar.Geometry.Gauge (linear_expansion)
open scoped ContDiff InnerProductSpace Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1250000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

private def seedMasterBackMetricForm (k V r L W : ℝ) (m : Space3) (B : Mat3) :
    FlatFaceRayPoint →L[ℝ] FlatFaceRayPoint →L[ℝ] ℝ :=
  let u := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ QuotientPoint Space3)
  let s := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ QuotientPoint Space3)
  let A := ContinuousLinearMap.snd ℝ QuotientPoint Space3
  let M := (innerSL ℝ m).comp A
  let E (i : Axis) := (EuclideanSpace.proj (𝕜 := ℝ) i).comp A
  (-k) • ((V/r*L+W/r) • u.smulRight u + L • (u.smulRight s+s.smulRight u)) -
    u.smulRight M - M.smulRight u + r^2 • ∑ i : Axis, ∑ j : Axis, B i j • (E i).smulRight (E j)

private theorem seedMasterBackMetricForm_apply (k V r L W : ℝ) (m : Space3) (B : Mat3)
    (v w : FlatFaceRayPoint) :
    seedMasterBackMetricForm k V r L W m B v w =
      -k*((V/r*L+W/r)*v.1.1*w.1.1+L*(v.1.1*w.1.2+v.1.2*w.1.1)) -
        v.1.1*⟪m,w.2⟫_ℝ-w.1.1*⟪m,v.2⟫_ℝ +
        r^2*(∑ i : Axis, ∑ j : Axis, v.2 i*B i j*w.2 j) := by
  simp only [seedMasterBackMetricForm, _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    _root_.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    PiLp.proj_apply, smul_eq_mul]
  have hScreen : (∑ i : Axis, ∑ j : Axis, B i j*(v.2 i*w.2 j)) =
      ∑ i : Axis, ∑ j : Axis, v.2 i*B i j*w.2 j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hScreen]
  ring

/-- The literal inverse polar-frame construction using the differential of
the existing inverse Bondi coordinates. -/
def seedMasterBackMetric (P : SeedDiamondRawInputs e z τ b)
    (L W ψ : FlatFaceRayPoint → ℝ) (m : FlatFaceRayPoint → Space3)
    (B : FlatFaceRayPoint → Mat3) : Source :=
  (fun p =>
    let q := P.bondiReadPoint p
    let F := fderiv ℝ P.bondiReadPoint p
    let K := seedMasterBackMetricForm (P.fields.k q.1) (P.fields.V q.1) q.1.2 (L q) (W q) (m q) (B q)
    Matrix.of fun i j => K (F (unit4 i)) (F (unit4 j)), ψ ∘ P.bondiReadPoint)

private theorem seedMasterBackMetric_eval (P : SeedDiamondRawInputs e z τ b)
    (L W ψ : FlatFaceRayPoint → ℝ) (m : FlatFaceRayPoint → Space3)
    (B : FlatFaceRayPoint → Mat3) (p : Four) (i j : Index) :
    let q := P.bondiReadPoint p
    let v := fderiv ℝ P.bondiReadPoint p (unit4 i)
    let w := fderiv ℝ P.bondiReadPoint p (unit4 j)
    (seedMasterBackMetric P L W ψ m B).1 p i j =
      -P.fields.k q.1*((P.fields.V q.1/q.1.2*L q+W q/q.1.2)*v.1.1*w.1.1 +
        L q*(v.1.1*w.1.2+v.1.2*w.1.1)) -
        v.1.1*⟪m q,w.2⟫_ℝ-w.1.1*⟪m q,v.2⟫_ℝ +
        q.1.2^2*(∑ i : Axis, ∑ j : Axis, v.2 i*B q i j*w.2 j) :=
  seedMasterBackMetricForm_apply ..

private theorem seedMasterBackMetric_pairAux (K : FlatFaceRayPoint →L[ℝ] FlatFaceRayPoint →L[ℝ] ℝ)
    (F : Four →L[ℝ] FlatFaceRayPoint) (v w : Four) :
    metricPair (Matrix.of fun i j => K (F (unit4 i)) (F (unit4 j))) v w = K (F v) (F w) := by
  change _ = (K.comp F) v (F w)
  rw [linear_expansion (K.comp F)]
  simp only [metricPair, Matrix.of_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = at4 v i * ((K (F (unit4 i))).comp F) w
  rw [linear_expansion ((K (F (unit4 i))).comp F), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_eq_mul, ContinuousLinearMap.comp_apply]
  ring

private theorem seedMasterBackMetric_screenSwap (B : Mat3) (hB : B.IsSymm) (u l : Space3) :
    (∑ i : Axis, ∑ j : Axis, u i*B i j*l j) = ∑ i : Axis, ∑ j : Axis, l i*B i j*u j := by
  rw [Finset.sum_comm (f := fun i j => u i*B i j*l j)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : B j i = B i j := congrArg (fun M : Mat3 => M i j) hB
  rw [hij]
  ring

private theorem seedMasterBackMetric_screenRight (B : Mat3) (n u l : Space3)
    (hB : B *ᵥ (fun i => n i) = 0) :
    (∑ i : Axis, ∑ j : Axis, u i*B i j*flatFaceScreen n l j) =
      ∑ i : Axis, ∑ j : Axis, u i*B i j*l j := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hRow : ∑ j : Axis, B i j*n j = 0 := congrFun hB i
  have hEntry (j : Axis) : flatFaceScreen n l j = l j - ⟪n,l⟫_ℝ * n j := rfl
  simp only [hEntry, mul_sub, Finset.sum_sub_distrib]
  have hZero : (∑ j : Axis, u i*B i j*(⟪n,l⟫_ℝ * n j)) = 0 := by
    calc
      _ = (u i*⟪n,l⟫_ℝ)*(∑ j : Axis, B i j*n j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hRow,mul_zero]
  rw [hZero,sub_zero]

/-- Full frame readback. Normal parts of the angular legs drop out against
the tangent shift and the symmetric tangent screen block. -/
theorem seedMasterBackMetric_frame (P : SeedDiamondRawInputs e z τ b)
    (L W ψ : FlatFaceRayPoint → ℝ) (m : FlatFaceRayPoint → Space3)
    (B : FlatFaceRayPoint → Mat3) {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S) (hr : 0 < a.2)
    {n : Space3} (hn : ‖n‖ = 1) (hm : ⟪m (a,n),n⟫_ℝ = 0)
    (hB : (B (a,n)).IsSymm) (hBt : B (a,n) *ᵥ (fun i => n i) = 0)
    (v w : QuotientPoint) (u l : Space3) :
    metricPair ((seedMasterBackMetric P L W ψ m B).1 (radialMap P.q a n))
      (polarFrame P.q a n v u) (polarFrame P.q a n w l) =
      -P.fields.k a*((P.fields.V a/a.2*L (a,n)+W (a,n)/a.2)*v.1*w.1 +
        L (a,n)*(v.1*w.2+v.2*w.1)) -
        v.1*⟪m (a,n),l⟫_ℝ-w.1*⟪m (a,n),u⟫_ℝ +
        a.2^2*(∑ i : Axis, ∑ j : Axis, u i*B (a,n) i j*l j) := by
  dsimp only [seedMasterBackMetric]
  rw [seedMasterBackMetric_pairAux, P.bondiReadPoint_eq ha hr hn,
    P.bondiReadPoint_frame ha hr hn v u, P.bondiReadPoint_frame ha hr hn w l,
    seedMasterBackMetricForm_apply]
  have hTang (t : Space3) : ⟪m (a,n),flatFaceScreen n t⟫_ℝ = ⟪m (a,n),t⟫_ℝ := by
    rw [flatFaceScreen, inner_sub_right, real_inner_smul_right, hm, mul_zero, sub_zero]
  simp only [hTang]
  rw [seedMasterBackMetric_screenRight _ n _ l hBt,
    seedMasterBackMetric_screenSwap _ hB (flatFaceScreen n u) l,
    seedMasterBackMetric_screenRight _ n l u hBt,
    seedMasterBackMetric_screenSwap _ hB l u]

theorem seedMasterBackMetric_scalar (P : SeedDiamondRawInputs e z τ b)
    (L W ψ : FlatFaceRayPoint → ℝ) (m : FlatFaceRayPoint → Space3)
    (B : FlatFaceRayPoint → Mat3) {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S) (hr : 0 < a.2)
    {n : Space3} (hn : ‖n‖ = 1) :
    (seedMasterBackMetric P L W ψ m B).2 (radialMap P.q a n) = ψ (a,n) := by
  change ψ (P.bondiReadPoint (radialMap P.q a n)) = ψ (a,n)
  rw [P.bondiReadPoint_eq ha hr hn]

theorem seedMasterBackMetric_symmetric (P : SeedDiamondRawInputs e z τ b)
    (L W ψ : FlatFaceRayPoint → ℝ) (m : FlatFaceRayPoint → Space3)
    (B : FlatFaceRayPoint → Mat3) (p : Four) (hB : (B (P.bondiReadPoint p)).IsSymm) :
    ((seedMasterBackMetric P L W ψ m B).1 p).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply,seedMasterBackMetric_eval,seedMasterBackMetric_eval]
  rw [seedMasterBackMetric_screenSwap _ hB]
  ring

theorem seedMasterBackMetric_zero (P : SeedDiamondRawInputs e z τ b)
    (L W ψ : FlatFaceRayPoint → ℝ) (m : FlatFaceRayPoint → Space3) (B : FlatFaceRayPoint → Mat3)
    (p : Four) (hL : L (P.bondiReadPoint p) = 0) (hW : W (P.bondiReadPoint p) = 0)
    (hψ : ψ (P.bondiReadPoint p) = 0) (hm : m (P.bondiReadPoint p) = 0)
    (hB : B (P.bondiReadPoint p) = 0) :
    (seedMasterBackMetric P L W ψ m B).1 p = 0 ∧ (seedMasterBackMetric P L W ψ m B).2 p = 0 := by
  refine ⟨?_,hψ⟩
  ext i j
  rw [seedMasterBackMetric_eval]
  simp [hL,hW,hm,hB]

end QG.Scalar.Laboratory
