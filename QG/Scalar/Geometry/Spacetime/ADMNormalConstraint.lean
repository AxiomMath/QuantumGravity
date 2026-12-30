import QG.Scalar.Geometry.Spacetime.ADMGauss
import QG.Scalar.Geometry.Spacetime.ADMLegendre
import QG.Geometry.Hamiltonian.SumReduction

/-! The scalar ADM constraint is the normal Einstein–scalar equation. -/

noncomputable section
open Filter QG.ScalarModel QG.Geometry Matrix
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

theorem RegularADM.normalEinstein_eq_stress_of_germ {h : ScalarModel.Four → Mat3} {N φ : Function4}
    {V : Axis → Function4} {t : ℝ} {r : Space3} (H : RegularADM h N V (t,r))
    (c : Constants) (z : Fields) (p : Potentials)
    (hh : (fun y => h (t,y)) =ᶠ[𝓝 r] z.metric c p)
    (hP : (z.momentum c p r).IsSymm)
    (hK : ∀ i j : Axis, secondForm h N V (t,r) i j =
      canonicalSecondForm c.gamma (h (t,r)) (z.momentum c p r) i j)
    (hφ : ∀ i : Axis, d4 φ i.succ (t,r) = partialD z.phi i r)
    (hφn : normalD V φ (t,r) = N (t,r) * (z.pi r / Real.sqrt (h (t,r)).det))
    (hC : SpatialSimilarity.scalarResidual c z p r = 0) :
    let Q := admFrame V (t,r)
    let g := admMetric h N V
    (Qᵀ * ein g (t,r) * Q) 0 0 =
      (c.gamma / 2) * (Qᵀ * stress g φ (t,r) * Q) 0 0 := by
  dsimp only
  rw [H.normalEinstein_gauss, H.normalStress, hφn, scalar3_eq_of_eventuallyEq hh]
  let x : ScalarModel.Four := (t,r)
  have hp := H.positive.self_of_nhds.1
  let P := z.momentum c p r
  let v := Real.sqrt (h x).det
  have hv : v ≠ 0 := (Real.sqrt_pos.mpr hp.det_pos).ne'
  have hγ : c.gamma ≠ 0 :=
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) c.gravity).ne'
  have hForm : Matrix.of (lapseCurvature h V x) =
      N x • canonicalSecondForm c.gamma (h x) P := by
    ext i j
    change lapseCurvature h V x i j = N x * canonicalSecondForm c.gamma (h x) P i j
    rw [← hK i j, secondForm]
    have hn : N x ≠ 0 := H.positive.self_of_nhds.2.ne'
    change lapseCurvature h V x i j = N x * (lapseCurvature h V x i j / N x)
    field_simp
  have he : h x = z.metric c p r := hh.eq_of_nhds
  have htr := canonicalSecondForm_trace hp hP c.gamma (N x)
  let L := (h x)⁻¹ * Matrix.of (lapseCurvature h V x)
  let W := ∑ i : Axis, ∑ j : Axis, (h x)⁻¹ i j * partialD z.phi i r * partialD z.phi j r
  change ((N x)^2 * scalar3 (z.metric c p) r + L.trace^2 - (L * L).trace) / 2 =
    (c.gamma / 2) * (((N x * (z.pi r / v)) ^ 2 + (N x)^2 *
      (∑ i : Axis, ∑ j : Axis, (h x)⁻¹ i j * d4 φ i.succ x * d4 φ j.succ x)) / 2)
  have htr' : L.trace^2 - (L * L).trace =
      -(N x * c.gamma / v)^2 * Hamiltonian.square (h x) P := by
    simpa only [L, hForm, Matrix.mul_smul] using htr
  have hC' : c.gamma / v * Hamiltonian.square (h x) P -
      v / c.gamma * scalar3 (z.metric c p) r + (z.pi r)^2 / (2 * v) + v / 2 * W = 0 := by
    simpa only [v, W, P, he, Hamiltonian.square, SpatialSimilarity.scalarResidual] using hC
  have hSc : scalar3 (z.metric c p) r =
      (c.gamma / v)^2 * Hamiltonian.square (h x) P +
        (c.gamma / 2) * ((z.pi r / v)^2 + W) := by
    apply (mul_right_inj' (show v / c.gamma ≠ 0 from div_ne_zero hv hγ)).mp
    have hs₂ : v / c.gamma * ((c.gamma / v)^2 * Hamiltonian.square (h x) P +
        (c.gamma / 2) * ((z.pi r / v)^2 + W)) =
        c.gamma / v * Hamiltonian.square (h x) P + (z.pi r)^2 / (2 * v) + v / 2 * W := by
      field_simp
      ring
    rw [hs₂]
    linarith only [hC']
  have hB : (∑ i : Axis, ∑ j : Axis, (h x)⁻¹ i j * d4 φ i.succ x * d4 φ j.succ x) = W :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hφ i, hφ j]
  rw [hB, hSc, add_sub_assoc, htr']
  ring

theorem RegularADM.normalEinstein_eq_stress {h : ScalarModel.Four → Mat3} {N φ : Function4}
    {V : Axis → Function4} {t : ℝ} {r : Space3} (H : RegularADM h N V (t,r))
    (c : Constants) (z : Fields) (p : Potentials)
    (hh : (fun y => h (t,y)) = z.metric c p)
    (hP : (z.momentum c p r).IsSymm)
    (hK : ∀ i j : Axis, secondForm h N V (t,r) i j =
      canonicalSecondForm c.gamma (h (t,r)) (z.momentum c p r) i j)
    (hφ : ∀ i : Axis, d4 φ i.succ (t,r) = partialD z.phi i r)
    (hφn : normalD V φ (t,r) = N (t,r) * (z.pi r / Real.sqrt (h (t,r)).det))
    (hC : SpatialSimilarity.scalarResidual c z p r = 0) :
    let Q := admFrame V (t,r)
    let g := admMetric h N V
    (Qᵀ * ein g (t,r) * Q) 0 0 =
      (c.gamma / 2) * (Qᵀ * stress g φ (t,r) * Q) 0 0 :=
  H.normalEinstein_eq_stress_of_germ c z p (hh.eventuallyEq) hP hK hφ hφn hC

end QG.Scalar.Geometry.ADM
