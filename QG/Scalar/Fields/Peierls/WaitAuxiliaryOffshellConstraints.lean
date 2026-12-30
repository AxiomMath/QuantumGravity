import QG.Scalar.Geometry.Spacetime.ADMNormalConstraint
import QG.Scalar.Geometry.Spacetime.ADMMixedConstraint

/-! Off-shell normal and mixed Einstein residuals in canonical variables. -/

noncomputable section

open Filter QG.ScalarModel QG.Geometry Matrix
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

/-- The normal Einstein residual before imposing the scalar constraint. -/
theorem RegularADM.normalEinstein_sub_stress_eq_constraint {h : ScalarModel.Four → Mat3} {N φ : Function4}
    {V : Axis → Function4} {t : ℝ} {r : Space3} (H : RegularADM h N V (t,r))
    (c : Constants) (z : Fields) (p : Potentials)
    (hh : (fun y => h (t,y)) = z.metric c p)
    (hP : (z.momentum c p r).IsSymm)
    (hK : ∀ i j : Axis, secondForm h N V (t,r) i j =
      canonicalSecondForm c.gamma (h (t,r)) (z.momentum c p r) i j)
    (hφ : ∀ i : Axis, d4 φ i.succ (t,r) = partialD z.phi i r)
    (hφn : normalD V φ (t,r) = N (t,r) * (z.pi r / Real.sqrt (h (t,r)).det)) :
    let Q := admFrame V (t,r)
    let g := admMetric h N V
    (Qᵀ * ein g (t,r) * Q) 0 0 -
      (c.gamma / 2) * (Qᵀ * stress g φ (t,r) * Q) 0 0 =
      -(N (t,r))^2 * c.gamma / (2 * Real.sqrt (h (t,r)).det) *
        SpatialSimilarity.scalarResidual c z p r := by
  dsimp only
  rw [H.normalEinstein_gauss, H.normalStress, hφn, hh]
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
  have he : h x = z.metric c p r := congrFun hh r
  have htr := canonicalSecondForm_trace hp hP c.gamma (N x)
  let L := (h x)⁻¹ * Matrix.of (lapseCurvature h V x)
  let W := ∑ i : Axis, ∑ j : Axis, (h x)⁻¹ i j * partialD z.phi i r * partialD z.phi j r
  change ((N x)^2 * scalar3 (z.metric c p) r + L.trace^2 - (L * L).trace) / 2 -
      (c.gamma / 2) * (((N x * (z.pi r / v)) ^ 2 + (N x)^2 *
        (∑ i : Axis, ∑ j : Axis, (h x)⁻¹ i j * d4 φ i.succ x * d4 φ j.succ x)) / 2) =
    -(N x)^2 * c.gamma / (2 * v) * SpatialSimilarity.scalarResidual c z p r
  have htr' : L.trace^2 - (L * L).trace =
      -(N x * c.gamma / v)^2 * Hamiltonian.square (h x) P := by
    simpa only [L, hForm, Matrix.mul_smul] using htr
  have hB : (∑ i : Axis, ∑ j : Axis, (h x)⁻¹ i j * d4 φ i.succ x * d4 φ j.succ x) = W :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hφ i, hφ j]
  rw [hB, add_sub_assoc, htr']
  have hC : SpatialSimilarity.scalarResidual c z p r =
      c.gamma / v * Hamiltonian.square (h x) P -
        v / c.gamma * scalar3 (z.metric c p) r + (z.pi r)^2 / (2 * v) + v / 2 * W := by
    simp only [v, W, P, he, Hamiltonian.square, SpatialSimilarity.scalarResidual]
  rw [hC]
  field_simp
  ring

/-- The mixed Einstein residual before imposing the momentum constraint. -/
theorem RegularADM.ricciMixed_sub_matter_eq_constraint {h : ScalarModel.Four → Mat3} {N φ : Function4}
    {V : Axis → Function4} {t : ℝ} {r : Space3} (H : RegularADM h N V (t,r))
    (c : Constants) (z : Fields) (p : Potentials)
    (hmetric : (fun y => h (t,y)) = z.metric c p)
    (hh : MatSmooth 1 (z.metric c p)) (hP : MatSmooth 1 (z.momentum c p))
    (hPs : ∀ y, (z.momentum c p y).IsSymm) (hp : ∀ y, (z.metric c p y).PosDef)
    (hK : ∀ y i j, secondForm h N V (t,y) i j =
      canonicalSecondForm c.gamma (h (t,y)) (z.momentum c p y) i j)
    (hφ : ∀ i : Axis, d4 φ i.succ (t,r) = partialD z.phi i r)
    (hφn : normalD V φ (t,r) = N (t,r) * (z.pi r / Real.sqrt (h (t,r)).det))
    (j : Axis) :
    let Q := admFrame V (t,r)
    let g := admMetric h N V
    (Qᵀ * ScalarModel.ricci g (t,r) * Q) 0 j.succ -
      (c.gamma / 2) * (normalD V φ (t,r) * d4 φ j.succ (t,r)) =
      -(N (t,r)) * c.gamma / (2 * Real.sqrt (h (t,r)).det) *
        SpatialSimilarity.momentumResidual c z p r j := by
  dsimp only
  let M := fun y => (z.metric c p y)⁻¹ *
    canonicalSecondForm c.gamma (z.metric c p y) (z.momentum c p y)
  have hM (a b : Axis) : (fun y => mixedSecondForm h N V (t,y) a b) =
      fun y => M y a b := by
    funext y
    have he : h (t,y) = z.metric c p y := congrFun hmetric y
    simp only [mixedSecondForm, mixedLapseCurvature, mulVec, dotProduct, Finset.sum_div,
      mul_div_assoc, M, Matrix.mul_apply, ← he, ← hK y, secondForm]
  have hD (a b i : Axis) :
      d4 (fun q => mixedSecondForm h N V q a b) i.succ (t,r) =
        entryD M i a b r := by
    rw [d4_space ((H.mixedSecondForm_smooth a b).differentiableAt one_ne_zero), hM]
    rfl
  have hGamma (a b d : Axis) :
      sliceConnection h (t,r) a b d = gamma3 (z.metric c p) r a b d := by
    rw [(H.sliceConnection_restrict a b d).eq_of_nhds, hmetric]
  have hMix :
      ((admFrame V (t,r))ᵀ * ScalarModel.ricci (admMetric h N V) (t,r) * admFrame V (t,r)) 0 j.succ =
        N (t,r) * codazzi3 (z.metric c p) M r j := by
    rw [H.ricci_codazzi]
    simp only [codazzi3, hD, hGamma, congrFun (hM _ _) r]
  rw [hMix, codazzi3_canonical hh hP (fun y => isHermitian_iff_isSymm.mp (hp y).1) hPs hp,
    hφn, hφ j, congrFun hmetric r]
  let B := ∑ u, z.metric c p r j u *
    ∑ i, (entryD (z.momentum c p) i u i r +
      ∑ l, gamma3 (z.metric c p) r u i l * z.momentum c p r i l)
  let v := Real.sqrt (z.metric c p r).det
  have hC : SpatialSimilarity.momentumResidual c z p r j =
      (-2 : ℝ) * B + z.pi r * partialD z.phi j r := rfl
  rw [hC]
  change N (t,r) * (c.gamma / v * B) -
    (c.gamma / 2) * (N (t,r) * (z.pi r / v) * partialD z.phi j r) =
    -(N (t,r)) * c.gamma / (2 * v) * (-2 * B + z.pi r * partialD z.phi j r)
  ring

end QG.Scalar.Geometry.ADM
