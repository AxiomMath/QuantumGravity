import QG.Canonical.Faces
import QG.Geometry.Constraints.Variations
import QG.Scalar.Geometry.Spacetime.GaugeCalculus

/-! Orthogonal covariance of the mixed polar components. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply)

set_option autoImplicit false

private theorem polarFrame_rotate (U : Space3 ≃ₗᵢ[ℝ] Space3)
    {q : QuotientPoint → QuotientPoint} {a : QuotientPoint} (hq : DifferentiableAt ℝ q a)
    (n : Space3) (v : QuotientPoint) (u : Space3) :
    polarFrame q a (U n) v (U u) = ((polarFrame q a n v u).1, U (polarFrame q a n v u).2) := by
  let R : Four →L[ℝ] Four := (ContinuousLinearMap.fst ℝ ℝ Space3).prod
    (U.toLinearIsometry.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ Space3))
  have hRadial : (fun b => radialMap q b (U n)) = R ∘ (fun b => radialMap q b n) := by
    funext b
    change ((q b).1, (q b).2 • U n) = ((q b).1, U ((q b).2 • n))
    rw [map_smul]
  have hRay : DifferentiableAt ℝ (fun b => radialMap q b n) a :=
    hq.fst.prodMk (hq.snd.smul_const n)
  change polarFrame q a (U n) v (U u) = R (polarFrame q a n v u)
  simp only [polarFrame, hRadial, (R.hasFDerivAt.comp a hRay.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, map_add]
  congr 1
  change (0, (q a).2 • (U u - ⟪U n,U u⟫_ℝ • U n)) = (0, U ((q a).2 • (u - ⟪n,u⟫_ℝ • n)))
  rw [map_smul, map_sub, map_smul, U.inner_map_map]

theorem stationSpherical_tangent {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b : ℝ} (D : Canonical.Null.Diamond e b z)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) (f g : Metric4) (v a : QuotientPoint)
    (hq : DifferentiableAt ℝ D.q a)
    (h : ∀ n : Angle, ∀ l r : ScalarModel.Four,
      ScalarModel.metricPair (g (radialMap D.q a (U n.val))) (l.1,U l.2) (r.1,U r.2) =
        ScalarModel.metricPair (f (radialMap D.q a n.val)) l r) :
    ∀ n : Angle, WithLp.toLp 2 (Canonical.Null.tangentMix D g a (U n.val) v) =
      U (WithLp.toLp 2 (Canonical.Null.tangentMix D f a n.val v)) := by
  intro n
  let G := f (radialMap D.q a n.val)
  let l := polarFrame D.q a n.val v 0
  let A : Space3 →L[ℝ] Four := (0 : Space3 →L[ℝ] ℝ).prod
    ((D.q a).2 • (ContinuousLinearMap.id ℝ Space3 - (innerSL ℝ n.val).smulRight n.val))
  let L : Space3 →L[ℝ] ℝ := (∑ i : Index, ∑ j : Index, (G i j * at4 l i) • coordinate j).comp A
  let m : Space3 := WithLp.toLp 2 (Canonical.Null.tangentMix D f a n.val v)
  have hAngular (u : Space3) : A u = polarFrame D.q a n.val 0 u := by
    change (0, (D.q a).2 • (u - ⟪n.val,u⟫_ℝ • n.val)) = _
    rw [polarFrame, map_zero, zero_add]
  have hRead (u : Space3) : L u = ScalarModel.metricPair G l (polarFrame D.q a n.val 0 u) := by
    simp only [L, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
      smul_eq_mul, hAngular, coordinate_apply, ScalarModel.metricPair]
  have hInner (u : Space3) : L u = ⟪u,m⟫_ℝ := by
    calc
      L u = ∑ j : Axis, u j * L (axis j) := by
        conv_lhs => rw [← QG.Geometry.axis_sum u, map_sum]
        simp only [map_smul, smul_eq_mul]
      _ = ⟪u,m⟫_ℝ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hRead, Real.inner_apply]
        change u j * m j = _
        ring
  apply PiLp.ext
  intro i
  have hCoord : ⟪U.symm (axis i),m⟫_ℝ = (U m) i := by
    rw [← U.inner_map_map, U.apply_symm_apply]
    simp [axis, EuclideanSpace.inner_single_left]
  change Canonical.Null.tangentMix D g a (U n.val) v i = (U m) i
  rw [← hCoord, ← hInner, hRead]
  have hPair := h n l (polarFrame D.q a n.val 0 (U.symm (axis i)))
  have hLeft := polarFrame_rotate U hq n.val v 0
  have hRight := polarFrame_rotate U hq n.val 0 (U.symm (axis i))
  rw [map_zero] at hLeft
  rw [U.apply_symm_apply] at hRight
  change ScalarModel.metricPair (g (radialMap D.q a (U n.val)))
    (polarFrame D.q a (U n.val) v 0) (polarFrame D.q a (U n.val) 0 (axis i)) = _
  rw [hLeft, hRight]
  exact hPair

end QG.Scalar.Measurements.Stations
