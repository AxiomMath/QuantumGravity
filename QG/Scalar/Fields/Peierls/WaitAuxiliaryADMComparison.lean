import QG.Scalar.Fields.Peierls.WaitAuxiliaryFramedPair

/-! The covariant density of a compact ADM probe before linearization. -/

noncomputable section

open Filter Matrix QG.ScalarModel QG.Geometry
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

open private diagBlocks from QG.Scalar.Geometry.Spacetime.ADMGauss
open private shiftFrame_col_space from QG.Scalar.Geometry.Spacetime.ADMFrame

/-- Pair the covariant Euler tensor against a slice test in the four
lapse, shift and spatial-metric components after substituting both
Legendre velocities. -/
theorem RegularADM.auxiliaryEulerPair_eq_rateDefects
    {h P : ScalarModel.Four → Mat3} {N φ : Function4} {V : Axis → Function4}
    {t : ℝ} {r : Space3} (H : RegularADM h N V (t,r))
    (c : Constants) (z : Fields) (p : Potentials)
    (hh : (fun y => h (t,y)) = z.metric c p)
    (hP : (fun y => P (t,y)) = z.momentum c p)
    (hPd : ∀ i j, DifferentiableAt ℝ (fun q => P q i j) (t,r))
    (hSmooth : MatSmooth 1 (z.metric c p)) (hPSmooth : MatSmooth 1 (z.momentum c p))
    (hPs : ∀ y, (z.momentum c p y).IsSymm) (hPos : ∀ y, (z.metric c p y).PosDef)
    (hK : ∀ i j : Axis, (fun q => secondForm h N V q i j) =ᶠ[𝓝 (t,r)]
      fun q => canonicalSecondForm c.gamma (h q) (P q) i j)
    (hKS : ∀ y i j, secondForm h N V (t,y) i j =
      canonicalSecondForm c.gamma (h (t,y)) (z.momentum c p y) i j)
    (hφ : ∀ i : Axis, d4 φ i.succ (t,r) = partialD z.phi i r)
    (hφn : normalD V φ (t,r) = N (t,r) * (z.pi r / Real.sqrt (h (t,r)).det))
    (D dH : Mat3) (dN : ℝ) (dV : Axis → ℝ) (M : Tensor)
    (hVelocity : ∀ i j : Axis, HasDerivAt (fun s => P (s,r) i j)
      ((Hamiltonian.generator c z p (fun y => N (t,y)) (fun a y => V a (t,y)) r).momentum i j +
        D i j) t)
    (hProbe : let Q := admFrame V (t,r)
      Qᵀ * M * Q = Matrix.of (Fin.cases (Fin.cases (-2 * N (t,r) * dN) (h (t,r) *ᵥ dV))
        fun i => Fin.cases ((h (t,r) *ᵥ dV) i) (dH i))) :
    let x : ScalarModel.Four := (t,r)
    let g := admMetric h N V
    contract (ScalarModel.fieldEq c g φ x).1 M * massElement (g x) =
      -(dot3 D dH + dN * SpatialSimilarity.scalarResidual c z p r +
        ∑ i : Axis, dV i * SpatialSimilarity.momentumResidual c z p r i) := by
  dsimp only
  let x : ScalarModel.Four := (t,r)
  let g := admMetric h N V
  let Q := admFrame V x
  let T := ein g x - (c.gamma / 2) • stress g φ x
  have hγ : c.gamma ≠ 0 :=
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) c.gravity).ne'
  have hg := H.symmetry.self_of_nhds
  have hDyad : (scalarDyad φ x).IsSymm := by
    ext i j
    simp [scalarDyad, mul_comm]
  have hTS : T.IsSymm := by
    unfold T
    rw [← traceAdjust_ricciResidual]
    exact (H.ricci_symmetry.sub (hDyad.smul _)).sub (hg.smul _)
  have hEq : (ScalarModel.fieldEq c g φ x).1 = raise (g x) ((-c.gamma⁻¹) • T) := by
    change raise (g x) ((-c.gamma⁻¹) • ein g x + (2 : ℝ)⁻¹ • stress g φ x) =
      raise (g x) ((-c.gamma⁻¹) • T)
    congr 1
    unfold T
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [hEq]
  apply adm_auxiliary_residual_pair (h x) (N x) c.gamma (fun i => V i x)
    H.positive.self_of_nhds.1 H.positive.self_of_nhds.2 hγ T M hTS dH dN dV
    D (SpatialSimilarity.scalarResidual c z p r) (SpatialSimilarity.momentumResidual c z p r) _ hProbe
  change (Qᵀ * T * Q) 0 0 = _ ∧
    (∀ j : Axis, (Qᵀ * T * Q) 0 j.succ = _) ∧
    ∀ i j : Axis, (Qᵀ * T * Q) i.succ j.succ = _
  refine ⟨?_, ?_, ?_⟩
  · rw [show Qᵀ * T * Q = (Qᵀ * ein g x * Q) -
        (c.gamma / 2) • (Qᵀ * stress g φ x * Q) by
        simp only [T, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]]
    exact H.normalEinstein_sub_stress_eq_constraint c z p hh (hPs r) (hKS r) hφ hφn
  · intro j
    have hG : Qᵀ * g x * Q = diagBlocks (-(N x)^2) (h x) :=
      admFrame_metric x (isHermitian_iff_isSymm.mp H.positive.self_of_nhds.1.1)
    have hTD : Qᵀ * T * Q =
        Qᵀ * ricciResidual c g φ x * Q -
        (contract (g x)⁻¹ (ricciResidual c g φ x) / 2) • (Qᵀ * g x * Q) := by
      rw [show T = _ from (traceAdjust_ricciResidual c g φ x).symm]
      rw [traceAdjust, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hTD, hG, Matrix.sub_apply, Matrix.smul_apply]
    simp only [diagBlocks, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply, smul_eq_mul,
      mul_zero, sub_zero]
    unfold ricciResidual
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show Qᵀ * scalarDyad φ x * Q = _ from frameScalarDyad]
    exact H.ricciMixed_sub_matter_eq_constraint c z p hh hSmooth hPSmooth hPs hPos hKS hφ hφn j
  · intro i j
    have hCol (j : Axis) : (fun k => Q k j.succ) = Pi.single j.succ 1 := shiftFrame_col_space _ j
    have hEntry : (Qᵀ * T * Q) i.succ j.succ = T i.succ j.succ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      simp_rw [show ∀ j : Axis, ∀ k, Q k j.succ = (Pi.single j.succ 1 : Form4) k from
        fun j k => congrFun (hCol j) k]
      simp [Pi.single_apply, ite_mul, mul_ite]
    rw [hEntry]
    exact H.spatialEinstein_sub_stress_eq_rateDefect c z p hh hP hPd
      (congrFun hP r ▸ hPs r) hK hφ hφn D hVelocity i j

end QG.Scalar.Geometry.ADM
