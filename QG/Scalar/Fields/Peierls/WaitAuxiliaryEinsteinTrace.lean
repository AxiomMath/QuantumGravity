import QG.Scalar.Geometry.Spacetime.ADMGauss
import QG.Scalar.Fields.Peierls.WaitAuxiliaryOffshellSpatial
import QG.Scalar.Fields.Peierls.WaitAuxiliaryOffshellConstraints

/-! Cancel the scalar constraint term in the spatial Einstein residual. -/

noncomputable section

open Filter QG.ScalarModel QG.Geometry Matrix
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

open private contract_frame diagBlocks diagBlocks_inv diagBlocks_contract from
  QG.Scalar.Geometry.Spacetime.ADMGauss
open private shiftFrame_col_space from QG.Scalar.Geometry.Spacetime.ADMFrame

/-- The spatial Einstein residual is the lowered momentum-rate defect.
The scalar constraint correction in the spatial Ricci residual cancels
the contribution of the double-normal residual under trace reversal. -/
theorem RegularADM.spatialTraceAdjust_eq_rateDefect {h : ScalarModel.Four → Mat3} {N : Function4}
    {V : Axis → Function4} {x : ScalarModel.Four} (H : RegularADM h N V x) (S : Tensor)
    (A : Mat3) (a : ℝ)
    (hSpace : ∀ i j : Axis, S i.succ j.succ = traceReverse3 (h x) (h x)⁻¹ A i j - a * h x i j)
    (hNormal : let Q := admFrame V x
      (Qᵀ * traceAdjust (admMetric h N V x) S * Q) 0 0 = -2 * (N x)^2 * a)
    (i j : Axis) :
    traceAdjust (admMetric h N V x) S i.succ j.succ = A i j := by
  let G := admMetric h N V x
  let Q := admFrame V x
  let L := (Qᵀ * S * Q) 0 0
  let B := (h x)⁻¹
  let R := (B * A).trace
  let d := contract G⁻¹ S
  have hh : (h x).IsSymm := isHermitian_iff_isSymm.mp H.positive.self_of_nhds.1.1
  have hb : IsUnit (h x).det := isUnit_iff_ne_zero.mpr H.positive.self_of_nhds.1.det_pos.ne'
  have hn : N x ≠ 0 := H.positive.self_of_nhds.2.ne'
  have hQB : Qᵀ * G * Q = diagBlocks (-(N x)^2) (h x) := admFrame_metric x hh
  have hSpaceFrame (u v : Axis) : (Qᵀ * S * Q) u.succ v.succ = S u.succ v.succ := by
    have hCol (j : Axis) : (fun k => Q k j.succ) = Pi.single j.succ 1 := shiftFrame_col_space _ j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [show ∀ j : Axis, ∀ k, Q k j.succ = (Pi.single j.succ 1 : Form4) k from
      fun j k => congrFun (hCol j) k]
    simp [Pi.single_apply, ite_mul, mul_ite]
  have htr (M : Mat3) : (∑ u : Axis, ∑ v : Axis, B u v * M u v) = (B * M).trace := by
    change dot3 B M = (B * M).trace
    rw [dot3_trace]
    exact congrArg (fun T : Mat3 => (T * M).trace) hh.inv.eq
  have hCT : d = (-(N x)^2)⁻¹ * L + (-R / 2 - 3 * a) := by
    rw [show d = contract (Qᵀ * G * Q)⁻¹ (Qᵀ * S * Q) from
      (contract_frame Q G S (shiftFrame_isUnit_det _) H.symmetry.self_of_nhds).symm,
      hQB, diagBlocks_inv (neg_ne_zero.mpr (pow_ne_zero _ hn)) hb, diagBlocks_contract]
    simp_rw [hSpaceFrame, hSpace]
    rw [show (∑ u : Axis, ∑ v : Axis, B u v *
      (traceReverse3 (h x) B A u v - a * h x u v)) =
      ∑ u : Axis, ∑ v : Axis, B u v *
        (traceReverse3 (h x) B A - a • h x) u v from rfl, htr]
    have hI : B * h x = 1 := Matrix.nonsing_inv_mul _ hb
    simp only [traceReverse3, Matrix.mul_sub, Matrix.mul_smul, hI, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, R, L]
    ring
  have hNormal' : L + (d / 2) * (N x)^2 = -2 * (N x)^2 * a := by
    change (Qᵀ * traceAdjust G S * Q) 0 0 = _ at hNormal
    rw [traceAdjust, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hQB] at hNormal
    change L - (d / 2) * (-(N x)^2) = _ at hNormal
    linarith only [hNormal]
  have hFinal : d / 2 = -R / 2 - a := by
    have hp := congrArg (fun b : ℝ => (N x)^2 * b) hCT
    field_simp [hn] at hp
    apply (mul_left_cancel₀ (pow_ne_zero 2 hn))
    linear_combination hp / 2 - hNormal'
  change S i.succ j.succ - (d / 2) * h x i j = A i j
  rw [hSpace, hFinal]
  simp only [traceReverse3, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, R]
  ring

/-- The trace adjustment of the Ricci residual is the Einstein residual. -/
theorem traceAdjust_ricciResidual (c : Constants) (g : Metric4) (φ : Function4) (x : ScalarModel.Four) :
    traceAdjust (g x) (ricciResidual c g φ x) = ein g x - (c.gamma / 2) • stress g φ x := by
  have hcontract :
      contract (g x)⁻¹ (ricciResidual c g φ x) =
        contract (g x)⁻¹ (ScalarModel.ricci g x) - (c.gamma / 2) * contract (g x)⁻¹ (scalarDyad φ x) := by
    simp only [ricciResidual, contract, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold traceAdjust
  rw [hcontract]
  ext i j
  simp only [ricciResidual, ein, stress, scalarDyad, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The spatial Einstein-matter residual with the Legendre velocities
substituted is the lowered canonical momentum-rate defect. -/
theorem RegularADM.spatialEinstein_sub_stress_eq_rateDefect
    {h P : ScalarModel.Four → Mat3} {N φ : Function4} {V : Axis → Function4}
    {t : ℝ} {r : Space3} (H : RegularADM h N V (t,r))
    (c : Constants) (z : Fields) (p : Potentials)
    (hh : (fun y => h (t,y)) = z.metric c p)
    (hP : (fun y => P (t,y)) = z.momentum c p)
    (hPd : ∀ i j, DifferentiableAt ℝ (fun q => P q i j) (t,r))
    (hPs : (P (t,r)).IsSymm)
    (hK : ∀ i j : Axis, (fun q => secondForm h N V q i j) =ᶠ[𝓝 (t,r)]
      fun q => canonicalSecondForm c.gamma (h q) (P q) i j)
    (hφ : ∀ i : Axis, d4 φ i.succ (t,r) = partialD z.phi i r)
    (hφn : normalD V φ (t,r) = N (t,r) * (z.pi r / Real.sqrt (h (t,r)).det))
    (Dₚ : Mat3)
    (hVelocity : ∀ i j : Axis, HasDerivAt (fun s => P (s,r) i j)
      ((Hamiltonian.generator c z p (fun y => N (t,y)) (fun a y => V a (t,y)) r).momentum i j +
        Dₚ i j) t) (i j : Axis) :
    let x : ScalarModel.Four := (t,r)
    let g := admMetric h N V
    (ein g x - (c.gamma / 2) • stress g φ x) i.succ j.succ =
      ((c.gamma / (N x * Real.sqrt (h x).det)) • (h x * Dₚ * h x)) i j := by
  dsimp only
  let x : ScalarModel.Four := (t,r)
  let g := admMetric h N V
  let Q := admFrame V x
  let v := Real.sqrt (h x).det
  let C := SpatialSimilarity.scalarResidual c z p r
  let A : Mat3 := (c.gamma / (N x * v)) • (h x * Dₚ * h x)
  have hn : N x ≠ 0 := H.positive.self_of_nhds.2.ne'
  have hv : v ≠ 0 := (Real.sqrt_pos.mpr H.positive.self_of_nhds.1.det_pos).ne'
  have hA : (N x) • A = (c.gamma / v) • (h x * Dₚ * h x) := by
    unfold A
    rw [smul_smul]
    congr 1
    field_simp
  have hSpace (i j : Axis) :
      ricciResidual c g φ x i.succ j.succ =
        traceReverse3 (h x) (h x)⁻¹ A i j - c.gamma / (4 * v) * C * h x i j := by
    have hs := H.ricciSpatial_sub_matter_eq_defects c z p hh hP hPd hPs hK hφ Dₚ hVelocity i j
    dsimp only at hs
    change N x * ricciResidual c g φ x i.succ j.succ =
      traceReverse3 (h x) (h x)⁻¹ ((c.gamma / v) • (h x * Dₚ * h x)) i j -
        N x * c.gamma / (4 * v) * C * h x i j at hs
    rw [← hA] at hs
    simp only [traceReverse3, Matrix.mul_smul, Matrix.trace_smul, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul] at hs ⊢
    apply (mul_right_inj' hn).mp
    linear_combination hs
  have hNormal : (Qᵀ * traceAdjust (g x) (ricciResidual c g φ x) * Q) 0 0 =
      -2 * (N x)^2 * (c.gamma / (4 * v) * C) := by
    have hs := H.normalEinstein_sub_stress_eq_constraint c z p hh (congrFun hP r ▸ hPs)
      (fun i j => (hK i j).eq_of_nhds.trans (by rw [congrFun hP r])) hφ hφn
    dsimp only at hs
    rw [traceAdjust_ricciResidual, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    change _ = -2 * (N x)^2 * (c.gamma / (4 * v) * C)
    linear_combination hs
  rw [← traceAdjust_ricciResidual]
  exact H.spatialTraceAdjust_eq_rateDefect (ricciResidual c g φ x) A
    (c.gamma / (4 * v) * C) hSpace hNormal i j

end QG.Scalar.Geometry.ADM
