import QG.Scalar.Geometry.Spacetime.ADMDerivatives

/-! The double-normal Einstein component from the spatial curvature contraction. -/

noncomputable section
open Filter QG.ScalarModel Matrix
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

private theorem contract_trace (A B : Tensor) : contract A B = (Aᵀ * B).trace := by
  simp only [contract, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem contract_frame (Q g T : Tensor) (hQ : IsUnit Q.det) (hg : g.IsSymm) :
    contract (Qᵀ * g * Q)⁻¹ (Qᵀ * T * Q) = contract g⁻¹ T := by
  have hG : (Qᵀ * g * Q).IsSymm := by
    change (Qᵀ * g * Q)ᵀ = _
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hg.eq, Matrix.mul_assoc]
  rw [contract_trace, contract_trace, Matrix.transpose_nonsing_inv, hG.eq,
    Matrix.transpose_nonsing_inv, hg.eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have he :
      Q⁻¹ * (g⁻¹ * (Qᵀ)⁻¹) * (Qᵀ * T * Q) = Q⁻¹ * (g⁻¹ * T * Q) := calc
    _ = Q⁻¹ * (g⁻¹ * ((Qᵀ)⁻¹ * Qᵀ) * T * Q) := by noncomm_ring
    _ = _ := by rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_transpose Q hQ), Matrix.mul_one]
  rw [he, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one]

private def diagBlocks (v : ℝ) (h : Mat3) : Tensor :=
  Matrix.of (Fin.cases (Fin.cases v 0) fun i => Fin.cases 0 (h i))

private theorem diagBlocks_mul (v w : ℝ) (h k : Mat3) :
    diagBlocks v h * diagBlocks w k = diagBlocks (v * w) (h * k) := by
  ext a b
  simp only [diagBlocks, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_succ (n := 3)]
  induction a using Fin.cases <;> induction b using Fin.cases <;>
    simp only [Fin.cases_zero, Fin.cases_succ, Pi.zero_apply,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rfl

private theorem diagBlocks_one : diagBlocks 1 1 = 1 := by
  ext a b
  refine Fin.cases (fun b => ?_) (fun a b => ?_) a b
  · refine Fin.cases ?_ (fun b => ?_) b
    · simp [diagBlocks]
    · simp [diagBlocks, Matrix.one_apply_ne (Fin.succ_ne_zero b).symm]
  · refine Fin.cases ?_ (fun b => ?_) b
    · simp [diagBlocks, Matrix.one_apply_ne (Fin.succ_ne_zero a)]
    · change (1 : Mat3) a b = (1 : Tensor) a.succ b.succ
      simp [Matrix.one_apply]

private theorem diagBlocks_inv {v : ℝ} {h : Mat3} (hv : v ≠ 0) (hh : IsUnit h.det) :
    (diagBlocks v h)⁻¹ = diagBlocks v⁻¹ h⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [diagBlocks_mul, mul_inv_cancel₀ hv, Matrix.mul_nonsing_inv _ hh, diagBlocks_one]

private theorem diagBlocks_contract (v : ℝ) (h : Mat3) (T : Tensor) :
    contract (diagBlocks v h) T = v * T 0 0 + ∑ i : Axis, ∑ j : Axis, h i j * T i.succ j.succ := by
  simp only [contract, Fin.sum_univ_succ (n := 3), diagBlocks, Matrix.of_apply,
    Fin.cases_zero, Fin.cases_succ, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add]

theorem frameScalarDyad {φ : Function4} {V : Axis → Function4} {x : Four} :
    let Q := admFrame V x
    let d : Form4 := Fin.cases (normalD V φ x) (fun a => d4 φ a.succ x)
    Qᵀ * scalarDyad φ x * Q = Matrix.of (fun i j => d i * d j) := by
  dsimp only
  let D := fun a => d4 φ a x
  let Q := admFrame V x
  have hrow : D ᵥ* Q = Fin.cases (normalD V φ x) (fun a => D a.succ) := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [vecMul, dotProduct, Fin.sum_univ_succ]
      change D 0 * 1 + ∑ k : Axis, D k.succ * -V k x = _
      simp only [one_mul, Fin.cases_zero, normalD, D, sub_eq_add_neg, mul_comm (d4 φ _ _),
        neg_mul, Finset.sum_neg_distrib]
    · have he (b : Index) : Q b j.succ = (Pi.single j.succ 1 : Form4) b := by
        refine Fin.cases ?_ (fun k => ?_) b
        · simp [Q, admFrame, shiftFrame, eq_comm (a := (0 : Index)), Fin.succ_ne_zero]
        · change (1 : Mat3) k j = (Pi.single j.succ 1 : Form4) k.succ
          simp [Matrix.one_apply, Pi.single_apply]
      simp [vecMul, dotProduct, he, Pi.single_apply, mul_ite]
  change Qᵀ * scalarDyad φ x * Q =
    Matrix.of (fun i j => (Fin.cases (normalD V φ x) (fun a => D a.succ) : Form4) i *
      Fin.cases (normalD V φ x) (fun a => D a.succ) j)
  calc
    _ = Matrix.of (fun i j => (D ᵥ* Q) i * (D ᵥ* Q) j) := by
      ext i j
      simp only [scalarDyad, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ = _ := by rw [hrow]

namespace RegularADM
variable {h : Four → Mat3} {N : Function4} {V : Axis → Function4} {x : Four}
  (H : RegularADM h N V x)
include H

private theorem normalRicci :
    let Q := admFrame V x
    let g := admMetric h N V
    let R := fun i j => frameCurvature g (admFrame V) i j x
    (Qᵀ * ScalarModel.ricci g x * Q) 0 0 =
      -((N x)^2 * ∑ i : Axis, ∑ j : Axis, (h x)⁻¹ i j * R 0 j.succ 0 i.succ) := by
  dsimp only
  let g := admMetric h N V
  let Q := admFrame V
  let R := fun i j => frameCurvature g Q i j x
  let M := frameMetric g Q x
  have hm : M = diagBlocks (-(N x)^2) (h x) :=
    admFrame_metric x (isHermitian_iff_isSymm.mp H.positive.self_of_nhds.1.1)
  have hh : (h x).IsSymm := isHermitian_iff_isSymm.mp H.positive.self_of_nhds.1.1
  have hh' : IsUnit (h x).det := isUnit_iff_ne_zero.mpr H.positive.self_of_nhds.1.det_pos.ne'
  have he (a : Axis) :
      (fun b : Axis => R a.succ 0 b.succ 0) =
        (N x)^2 • ((h x)⁻¹ *ᵥ fun b => R a.succ 0 0 b.succ) := by
    have hv : h x *ᵥ (fun b : Axis => R a.succ 0 b.succ 0) =
        (N x)^2 • (fun b : Axis => R a.succ 0 0 b.succ) := by
      funext b
      have hs := congrArg (fun A : Tensor => A 0 b.succ) (H.curvature_skew a.succ 0)
      change ((R a.succ 0)ᵀ * M + M * R a.succ 0) 0 b.succ = 0 at hs
      rw [hm] at hs
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ (n := 3),
        diagBlocks, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply, mul_zero,
        zero_mul, Finset.sum_const_zero, zero_add, add_zero] at hs
      change (∑ j, h x b j * R a.succ 0 j.succ 0) = (N x)^2 * R a.succ 0 0 b.succ
      have hswap : (∑ j : Axis, h x b j * R a.succ 0 j.succ 0) =
          ∑ j : Axis, R a.succ 0 j.succ 0 * h x j b :=
        Finset.sum_congr rfl fun k _ => by rw [hh.apply k b, mul_comm]
      rw [hswap]
      exact eq_of_sub_eq_zero (by simpa only [neg_mul, sub_eq_add_neg] using hs)
    have hs := congrArg (fun v : Axis → ℝ => (h x)⁻¹ *ᵥ v) hv
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hh', one_mulVec, mulVec_smul] at hs
  rw [H.ricci 0 0, Fin.sum_univ_succ (n := 3)]
  have hz : R 0 0 = 0 := by
    have hn := frameCurvature_antisymm g Q 0 0 x
    change R 0 0 = -(R 0 0) at hn
    ext a b
    have he := congrArg (fun A : Tensor => A a b) hn
    simp only [Matrix.neg_apply] at he
    change R 0 0 a b = (0 : ℝ)
    linarith only [he]
  have heach (i : Axis) : R i.succ 0 i.succ 0 =
      -((N x)^2 * ∑ j : Axis, (h x)⁻¹ i j * R 0 i.succ 0 j.succ) := by
    have hs := congrFun (he i) i
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at hs
    have ha (j : Axis) : R i.succ 0 0 j.succ = -R 0 i.succ 0 j.succ :=
      congrArg (fun A : Tensor => A 0 j.succ) (frameCurvature_antisymm g Q i.succ 0 x)
    simpa only [ha, mul_neg, Finset.sum_neg_distrib] using hs
  change R 0 0 0 0 + ∑ a : Axis, R a.succ 0 a.succ 0 = _
  simp only [hz, Matrix.zero_apply, zero_add, heach, Finset.sum_neg_distrib, ← Finset.mul_sum]
  apply congrArg (fun v : ℝ => -((N x)^2 * v))
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hh.inv.apply j i]

/-- The Einstein tensor's double-normal component is the double spatial trace of
the four-dimensional curvature, multiplied by half the squared lapse. -/
theorem normalEinstein :
    let Q := admFrame V x
    let g := admMetric h N V
    (Qᵀ * ein g x * Q) 0 0 =
      ((N x)^2 / 2) * ∑ i : Axis, ∑ j : Axis, (h x)⁻¹ i j *
        (∑ a : Axis, frameCurvature g (admFrame V) a.succ j.succ x a.succ i.succ) := by
  dsimp only
  let g := admMetric h N V
  let Q := admFrame V
  let S := (Q x)ᵀ * ScalarModel.ricci g x * Q x
  let R := fun i j => frameCurvature g Q i j x
  let M := frameMetric g Q x
  have hm : M = diagBlocks (-(N x)^2) (h x) :=
    admFrame_metric x (isHermitian_iff_isSymm.mp H.positive.self_of_nhds.1.1)
  have hh : IsUnit (h x).det := isUnit_iff_ne_zero.mpr H.positive.self_of_nhds.1.det_pos.ne'
  have hn : N x ≠ 0 := H.positive.self_of_nhds.2.ne'
  have hct : contract (g x)⁻¹ (ScalarModel.ricci g x) =
      (-(N x)^2)⁻¹ * S 0 0 + ∑ i : Axis, ∑ j : Axis, (h x)⁻¹ i j * S i.succ j.succ := by
    calc
      _ = contract M⁻¹ S :=
        (contract_frame (Q x) (g x) (ScalarModel.ricci g x)
          (shiftFrame_isUnit_det fun k => V k x) H.symmetry.self_of_nhds).symm
      _ = _ := by rw [hm, diagBlocks_inv (neg_ne_zero.mpr (pow_ne_zero _ hn)) hh, diagBlocks_contract]
  have hnorm : S 0 0 = -((N x)^2 * ∑ i : Axis, ∑ j : Axis, (h x)⁻¹ i j * R 0 j.succ 0 i.succ) :=
    H.normalRicci
  have hss (i j : Axis) : S i.succ j.succ = R 0 j.succ 0 i.succ +
      ∑ a : Axis, R a.succ j.succ a.succ i.succ := by
    change ((Q x)ᵀ * ScalarModel.ricci g x * Q x) i.succ j.succ = _
    rw [H.ricci i.succ j.succ, Fin.sum_univ_succ (n := 3)]
  have hEin : ((Q x)ᵀ * ein g x * Q x) 0 0 =
      S 0 0 - (contract (g x)⁻¹ (ScalarModel.ricci g x) / 2) * (-(N x)^2) := by
    unfold ein
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    change S 0 0 - (contract (g x)⁻¹ (ScalarModel.ricci g x) / 2) * M 0 0 = _
    rw [hm]
    rfl
  rw [hEin, hct, hnorm]
  simp only [hss, mul_add, Finset.sum_add_distrib]
  field_simp
  ring


/-- The lapse-scaled normal component of the scalar stress tensor. -/
theorem normalStress (φ : Function4) :
    let Q := admFrame V x
    (Qᵀ * stress (admMetric h N V) φ x * Q) 0 0 =
      (normalD V φ x ^ 2 + (N x)^2 *
        (∑ i : Axis, ∑ j : Axis, (h x)⁻¹ i j * d4 φ i.succ x * d4 φ j.succ x)) / 2 := by
  dsimp only
  let Q := admFrame V x
  let g := admMetric h N V
  let S := scalarDyad φ x
  let M := frameMetric g (admFrame V) x
  let b := normalD V φ x
  let W := ∑ i : Axis, ∑ j : Axis, (h x)⁻¹ i j * d4 φ i.succ x * d4 φ j.succ x
  have hm : M = diagBlocks (-(N x)^2) (h x) :=
    admFrame_metric x (isHermitian_iff_isSymm.mp H.positive.self_of_nhds.1.1)
  have hh : IsUnit (h x).det := isUnit_iff_ne_zero.mpr H.positive.self_of_nhds.1.det_pos.ne'
  have hn : N x ≠ 0 := H.positive.self_of_nhds.2.ne'
  have hct : contract (g x)⁻¹ S = (-(N x)^2)⁻¹ * (b * b) + W := calc
    _ = contract M⁻¹ (Qᵀ * S * Q) :=
      (contract_frame Q (g x) S (shiftFrame_isUnit_det fun k => V k x)
        H.symmetry.self_of_nhds).symm
    _ = _ := by
      rw [hm, diagBlocks_inv (neg_ne_zero.mpr (pow_ne_zero _ hn)) hh, diagBlocks_contract]
      rw [show Qᵀ * S * Q = _ from frameScalarDyad]
      simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, ← mul_assoc, b, W]
  have hstress : stress g φ x = S - (contract (g x)⁻¹ S / 2) • g x := rfl
  change (Qᵀ * stress g φ x * Q) 0 0 = (b^2 + (N x)^2 * W) / 2
  rw [hstress, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  change (Qᵀ * S * Q) 0 0 - (contract (g x)⁻¹ S / 2) * M 0 0 = _
  rw [hct, hm, show Qᵀ * S * Q = _ from frameScalarDyad]
  change b * b - (((-(N x)^2)⁻¹ * (b * b) + W) / 2) * (-(N x)^2) = _
  field_simp
  ring


omit H in
theorem normalEinstein_gauss {t : ℝ} {r : Space3} (H : RegularADM h N V (t, r)) :
    let p := (t, r)
    let Q := admFrame V p
    let L := (h p)⁻¹ * Matrix.of (lapseCurvature h V p)
    (Qᵀ * ein (admMetric h N V) p * Q) 0 0 =
      ((N p)^2 * scalar3 (fun y => h (t, y)) r + L.trace^2 - (L * L).trace) / 2 := by
  dsimp only
  let p : Four := (t, r)
  let B := (h p)⁻¹
  let K : Mat3 := Matrix.of (lapseCurvature h V p)
  let L := B * K
  have hL (i j : Axis) : mixedLapseCurvature h V p i j = L i j := rfl
  have hK (i j : Axis) : lapseCurvature h V p i j = K i j := rfl
  have hb : B.IsSymm := (isHermitian_iff_isSymm.mp H.positive.self_of_nhds.1.1).inv
  have hk (i j : Axis) : K i j = K j i := H.lapseCurvature_symm i j
  have hG (i j : Axis) :
      (∑ a : Axis, frameCurvature (admMetric h N V) (admFrame V) a.succ j.succ p a.succ i.succ) =
        ricci3 (fun y => h (t, y)) r i j +
          (∑ a : Axis, (L a a * K j i - L a j * K a i)) / (N p)^2 := by
    have hs (a : Axis) := frameCurvature_gauss (x := p) H.connection_germ a i a j
    simp only [hs, hL, hK, Finset.sum_add_distrib, Finset.sum_div]
    rw [show (∑ a : Axis, sliceCurvature h p a i a j) = _ from H.sliceRicci i j]
  have hf : (∑ i : Axis, ∑ j : Axis, B i j *
        (∑ a : Axis, (L a a * K j i))) = L.trace ^ 2 := by
    simp only [← Finset.sum_mul, mul_left_comm (B _ _), ← Finset.mul_sum]
    have ht : (∑ i : Axis, ∑ j : Axis, B i j * K j i) = L.trace := rfl
    change L.trace * (∑ i : Axis, ∑ j : Axis, B i j * K j i) = _
    rw [ht, pow_two]
  have hr : (∑ i : Axis, ∑ j : Axis, B i j *
        (∑ a : Axis, L a j * K a i)) = (L * L).trace := by
    simp only [Finset.mul_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j : Axis, ∑ a : Axis, ∑ i : Axis, B i j * (L a j * K a i) := by
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
        change (∑ i, B i j * (L a j * K a i)) = L a j * (∑ i, B j i * K i a)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hb.apply j i, hk a i]; ring
  rw [H.normalEinstein]
  change ((N p)^2 / 2) * (∑ i : Axis, ∑ j : Axis, B i j *
      (∑ a : Axis, frameCurvature (admMetric h N V) (admFrame V) a.succ j.succ p a.succ i.succ)) =
    ((N p)^2 * scalar3 (fun y => h (t, y)) r + L.trace ^ 2 - (L * L).trace) / 2
  simp only [hG, mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div,
    mul_sub, Finset.sum_sub_distrib, hf, hr]
  change (N p)^2 / 2 * scalar3 (fun y => h (t, y)) r +
    ((N p)^2 / 2 * L.trace ^ 2 - (N p)^2 / 2 * (L * L).trace) / (N p)^2 = _
  have hn : N p ≠ 0 := H.positive.self_of_nhds.2.ne'
  field_simp [hn]
  ring

end RegularADM
end QG.Scalar.Geometry.ADM
