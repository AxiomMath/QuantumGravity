import QG.Scalar.Fields.Peierls.WaitHomogeneousConstraints
import QG.Scalar.Fields.Peierls.WaitAuxiliaryLegendreSlice

/-! The four constraint components in the same ADM frame used for restoration. -/

noncomputable section

open Matrix QG.ScalarModel QG.Geometry
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open QG.Scalar.Geometry.ADM
open QG.Canonical.ProperChange
open private tensorLegendreRate_symm from QG.Scalar.Fields.Peierls.WaitAuxiliaryLegendreSlice

/-- The exact off-shell ADM pair of constraint identities for a
regular spacetime and its own canonical Legendre variables. -/
theorem framedEinsteinResidual_constraints {h : ScalarModel.Four → Mat3} {N φ : Function4}
    {V : Axis → Function4} {t : ℝ} {r : Space3} (H : RegularADM h N V (t,r))
    (c : Constants) (z : Fields) (p : Potentials)
    (hmetric : (fun y => h (t,y)) = z.metric c p)
    (hh : MatSmooth 1 (z.metric c p)) (hP : MatSmooth 1 (z.momentum c p))
    (hPs : ∀ y, (z.momentum c p y).IsSymm) (hp : ∀ y, (z.metric c p y).PosDef)
    (hK : ∀ y i j, secondForm h N V (t,y) i j =
      canonicalSecondForm c.gamma (h (t,y)) (z.momentum c p y) i j)
    (hφ : ∀ i : Axis, d4 φ i.succ (t,r) = partialD z.phi i r)
    (hφn : normalD V φ (t,r) = N (t,r) * (z.pi r / Real.sqrt (h (t,r)).det)) :
    let Q := admFrame V (t,r)
    let g := admMetric h N V
    let E := Qᵀ * (ein g (t,r) - (c.gamma / 2) • stress g φ (t,r)) * Q
    E 0 0 = -(N (t,r))^2 * c.gamma / (2 * Real.sqrt (h (t,r)).det) *
      SpatialSimilarity.scalarResidual c z p r ∧
      ∀ j : Axis, E 0 j.succ = -(N (t,r)) * c.gamma / (2 * Real.sqrt (h (t,r)).det) *
        SpatialSimilarity.momentumResidual c z p r j := by
  dsimp only
  refine ⟨?_,fun j => ?_⟩
  · rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul]
    exact H.normalEinstein_sub_stress_eq_constraint c z p hmetric (hPs r) (hK r) hφ hφn
  · rw [framedEinsteinResidual_mixed H c j]
    exact H.ricciMixed_sub_matter_eq_constraint c z p hmetric hh hP hPs hp hK hφ hφn j

/-- The framed constraints for the ADM data obtained by taking the
Legendre momenta of the given spacetime. The tensor and scalar
velocity relations are discharged by those very definitions. -/
theorem framedEinsteinResidual_legendreConstraints {h : ScalarModel.Four → Mat3} {N φ : Function4}
    {V : Axis → Function4} {t : ℝ}
    (H : ∀ r : Space3, RegularADM h N V (t,r))
    (hφ : ∀ r : Space3, DifferentiableAt ℝ φ (t,r))
    (hP : ∀ r i j, ContDiffAt ℝ 1 (fun q => tensorLegendreRate c h N V q i j) (t,r))
    (r : Space3) :
    let A : SliceData := (fun y => h (t,y),fun y => tensorLegendreRate c h N V (t,y),
      fun y => φ (t,y),fun y => scalarLegendreRate h N V φ (t,y))
    let Q := admFrame V (t,r)
    let g := admMetric h N V
    let E := Qᵀ * (ein g (t,r) - (c.gamma / 2) • stress g φ (t,r)) * Q
    E 0 0 = -(N (t,r))^2 * c.gamma / (2 * Real.sqrt (h (t,r)).det) *
      SpatialSimilarity.scalarResidual c (sliceFields c A) slicePotentials r ∧
      ∀ j : Axis, E 0 j.succ = -(N (t,r)) * c.gamma / (2 * Real.sqrt (h (t,r)).det) *
        SpatialSimilarity.momentumResidual c (sliceFields c A) slicePotentials r j := by
  intro A Q g E
  have hγ : c.gamma ≠ 0 :=
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 16) Real.pi_pos) c.gravity).ne'
  have hh := sliceFields_metric c A
  have hp := sliceFields_momentum c A
  have hline (y : Space3) : ContDiffAt ℝ 1 (fun x : Space3 => (t,x)) y :=
    contDiffAt_const.prodMk contDiffAt_id
  have hHs : MatSmooth 1 ((sliceFields c A).metric c slicePotentials) := by
    rw [hh]
    intro i j
    exact contDiff_iff_contDiffAt.mpr fun y =>
      (((H y).spatial i j).of_le (by decide)).comp y (hline y)
  have hPs : MatSmooth 1 ((sliceFields c A).momentum c slicePotentials) := by
    rw [hp]
    intro i j
    exact contDiff_iff_contDiffAt.mpr fun y => (hP y i j).comp y (hline y)
  have hPos (y : Space3) : (h (t,y)).PosDef := (H y).positive.self_of_nhds.1
  have hSym (y : Space3) : ((sliceFields c A).momentum c slicePotentials y).IsSymm := by
    rw [hp]
    exact tensorLegendreRate_symm (H y)
  have hK (y : Space3) (i j : Axis) : secondForm h N V (t,y) i j =
      canonicalSecondForm c.gamma (h (t,y)) ((sliceFields c A).momentum c slicePotentials y) i j := by
    rw [hp]
    exact (congrArg (fun M : Mat3 => M i j)
      (canonicalSecondForm_legendreMomentum c.gamma _ _ hγ (hPos y))).symm
  have hφspace (i : Axis) : d4 φ i.succ (t,r) = partialD (sliceFields c A).phi i r :=
    d4_space (hφ r) i
  have hφnormal : normalD V φ (t,r) =
      N (t,r) * ((sliceFields c A).pi r / Real.sqrt (h (t,r)).det) := by
    change normalD V φ (t,r) =
      N (t,r) * ((Real.sqrt (h (t,r)).det / N (t,r) * normalD V φ (t,r)) /
        Real.sqrt (h (t,r)).det)
    have hn := (H r).positive.self_of_nhds.2.ne'
    have hv := (Real.sqrt_pos.mpr (hPos r).det_pos).ne'
    field_simp
  exact framedEinsteinResidual_constraints (H r) c (sliceFields c A) slicePotentials
    hh.symm hHs hPs hSym (fun y => by rw [hh]; exact hPos y) hK hφspace hφnormal

end QG.Scalar.Fields
