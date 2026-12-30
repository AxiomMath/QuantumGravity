import QG.Scalar.Measurements.Area.Focusing.AreaFocusingShapeVariation
import Mathlib.Data.Matrix.Block

/-! Trace on the two-dimensional screen of the original affine null ray. -/

noncomputable section

open Matrix QG.ScalarModel
open scoped Matrix

namespace QG.Scalar.Laboratory

private def nullGram (n : Space3) : Tensor :=
  Matrix.of (Fin.cases (Fin.cases 0 n) (fun i => Fin.cases (n i) (fun j => (1 : Mat3) i j)))

private def nullGramDual (n : Space3) : Tensor :=
  Matrix.of (Fin.cases (Fin.cases (-1) n) (fun i => Fin.cases (n i) (fun j => Project n i j)))

open private project_as_rank_one normal_dot_normal project_mul_self project_transpose from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

private theorem nullGram_mul_dual (n : Space3) (hn : ‖n‖ = 1) :
    nullGram n * nullGramDual n = 1 := by
  have hsum : ∑ j : Axis, n j * n j = 1 := normal_dot_normal n hn
  have hP (i j : Axis) : Project n i j = (1 : Mat3) i j - n i * n j := by
    rw [project_as_rank_one n hn, Matrix.sub_apply, Matrix.vecMulVec_apply]
  ext a b
  simp only [Matrix.mul_apply]
  rw [Fin.sum_univ_succ]
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a,rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b,rfl⟩
  · simpa only [nullGram, nullGramDual, Matrix.of_apply, Fin.cases_zero,
      Fin.cases_succ, zero_mul, zero_add, Matrix.one_apply, ite_true] using hsum
  · simp only [nullGram, nullGramDual, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      zero_mul, zero_add, hP, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul,
      hsum, one_mul]
    simp [Matrix.one_apply, mul_ite, (Fin.succ_ne_zero b).symm]
  · simp [nullGram, nullGramDual, Matrix.one_apply]
  · simp [nullGram, nullGramDual, Matrix.one_apply, ite_mul, hP]

private theorem nullFrame_dual_left {g F : Tensor} {n : Space3} (hn : ‖n‖ = 1)
    (hGram : Fᵀ * g * F = nullGram n) :
    IsUnit F.det ∧ nullGramDual n * (Fᵀ * g) = F⁻¹ := by
  have hInv : IsUnit (Fᵀ * g * F).det := by
    have h := congrArg Matrix.det (nullGram_mul_dual n hn)
    rw [← hGram, Matrix.det_mul, Matrix.det_one] at h
    exact isUnit_iff_ne_zero.mpr fun h0 => by simp [h0] at h
  have hF : IsUnit F.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_mul] at hInv
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hInv).2
  have hLeft : nullGramDual n * (Fᵀ * g) = F⁻¹ := by
    have hRight := congrArg (fun M : Tensor => M * (nullGramDual n)) hGram
    rw [nullGram_mul_dual n hn] at hRight
    have hdu := congrArg (fun B : Tensor => (Fᵀ * g * F)⁻¹ * B) hRight
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hInv, Matrix.one_mul,
      Matrix.mul_one] at hdu
    have hdual : nullGramDual n * (Fᵀ * g * F) = 1 := by
      rw [hdu, Matrix.nonsing_inv_mul _ hInv]
    have hr := congrArg (fun T : Tensor => T * F⁻¹) hdual
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hF, Matrix.mul_one,
      Matrix.one_mul] using hr
  exact ⟨hF,hLeft⟩

/-- For a frame consisting of the null generator and three transported
orthonormal spatial columns, the trace of an endomorphism preserving the
null screen is the projected spatial trace. The two null contractions
are exactly the zero row and column of the covariant matrix. -/
theorem affineNullFrame_trace {g F A : Tensor} {n : Space3} (hn : ‖n‖ = 1)
    (h00 : (Fᵀ * g * F) 0 0 = 0)
    (h0s : ∀ i : Axis, (Fᵀ * g * F) 0 i.succ = n i)
    (hs0 : ∀ i : Axis, (Fᵀ * g * F) i.succ 0 = n i)
    (hss : ∀ i j : Axis, (Fᵀ * g * F) i.succ j.succ = (1 : Mat3) i j)
    (hRow : ∀ i, (Fᵀ * g * A * F) 0 i = 0)
    (hCol : ∀ i, (Fᵀ * g * A * F) i 0 = 0) :
    A.trace = (Project n * Matrix.of (fun i j : Axis =>
      (Fᵀ * g * A * F) i.succ j.succ)).trace := by
  have hGram : Fᵀ * g * F = nullGram n := by
    ext i j
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i,rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩ <;>
      simp [nullGram,h00,h0s,hs0,hss]
  obtain ⟨hF,hLeft⟩ := nullFrame_dual_left hn hGram
  let B := Fᵀ * g * A * F
  have hTrace : (nullGramDual n * B).trace = A.trace := by
    change (nullGramDual n * (Fᵀ * g * A * F)).trace = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hLeft, Matrix.trace_mul_comm _ F]
    simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hF, Matrix.one_mul]
  have hReduced : (nullGramDual n * B).trace = (Project n *
      Matrix.of (fun i j : Axis => B i.succ j.succ)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Fin.sum_univ_succ]
    have hp (i : Index) : B i 0 = 0 := hCol i
    have hq (i : Index) : B 0 i = 0 := hRow i
    simp only [hp, mul_zero, Finset.sum_const_zero, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_succ]
    simp [hq, nullGramDual]
  exact hTrace.symm.trans hReduced

/-- Metric pairing of generator-orthogonal columns is reproduced by the
Euclidean spatial projection in the transported spatial frame. -/
theorem affineNullFrame_projected_product {ι κ : Type*} {g F : Tensor}
    {n : Space3} (hn : ‖n‖ = 1) (hSym : g.IsSymm)
    (h00 : (Fᵀ * g * F) 0 0 = 0)
    (h0s : ∀ i : Axis, (Fᵀ * g * F) 0 i.succ = n i)
    (hs0 : ∀ i : Axis, (Fᵀ * g * F) i.succ 0 = n i)
    (hss : ∀ i j : Axis, (Fᵀ * g * F) i.succ j.succ = (1 : Mat3) i j)
    (X : Matrix Index ι ℝ) (Y : Matrix Index κ ℝ)
    (hX0 : ∀ j, (Fᵀ * g * X) 0 j = 0)
    (hY0 : ∀ j, (Fᵀ * g * Y) 0 j = 0) :
    let L := Matrix.of fun (i : Axis) (j : ι) => (Fᵀ * g * X) i.succ j
    let R := Matrix.of fun (i : Axis) (j : κ) => (Fᵀ * g * Y) i.succ j
    Xᵀ * g * Y = Lᵀ * Project n * R := by
  intro L R
  have hGram : Fᵀ * g * F = nullGram n := by
    ext i j
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i,rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩ <;>
      simp [nullGram,h00,h0s,hs0,hss]
  obtain ⟨hF,hLeft⟩ := nullFrame_dual_left hn hGram
  let Z := Fᵀ * g * X
  let W := Fᵀ * g * Y
  have hH : Zᵀ * nullGramDual n * W = Xᵀ * g * Y := by
    have hY : nullGramDual n * W = F⁻¹ * Y := by
      change nullGramDual n * ((Fᵀ * g) * Y) = _
      rw [← Matrix.mul_assoc, hLeft]
    calc
      Zᵀ * nullGramDual n * W = Zᵀ * (F⁻¹ * Y) := by rw [Matrix.mul_assoc, hY]
      _ = Xᵀ * g * Y := by
        simp only [Z, Matrix.transpose_mul, hSym.eq, Matrix.transpose_transpose, ← Matrix.mul_assoc]
        rw [Matrix.mul_assoc (Xᵀ * g), Matrix.mul_assoc (Xᵀ * g),
          Matrix.mul_nonsing_inv _ hF, Matrix.one_mul]
  rw [← hH]
  ext a b
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fin.sum_univ_succ]
  have hx : Z 0 a = 0 := hX0 a
  have hy : W 0 b = 0 := hY0 b
  simp only [hx, zero_mul, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  simp only [nullGramDual, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, hy, mul_zero, zero_add]
  rfl

/-- The projected tidal action closes on the original tangent Jacobi columns.
The normal identity padded onto the Jacobi matrix has zero tidal rate. -/
theorem affineNullFrame_projected_action {g F A : Tensor} {n : Space3}
    (hn : ‖n‖ = 1)
    (h00 : (Fᵀ * g * F) 0 0 = 0)
    (h0s : ∀ i : Axis, (Fᵀ * g * F) 0 i.succ = n i)
    (hs0 : ∀ i : Axis, (Fᵀ * g * F) i.succ 0 = n i)
    (hss : ∀ i j : Axis, (Fᵀ * g * F) i.succ j.succ = (1 : Mat3) i j)
    (Y : Matrix Index Axis ℝ)
    (hY0 : ∀ j, (Fᵀ * g * Y) 0 j = 0)
    (hCol : ∀ i, (Fᵀ * g * A * F) i 0 = 0) :
    let P := Project n
    let M := P * Matrix.of (fun (i j : Axis) => (Fᵀ * g * Y) i.succ j) + (1-P)
    let T := P * Matrix.of (fun (i j : Axis) => (Fᵀ * g * A * F) i.succ j.succ) * P
    P * Matrix.of (fun (i j : Axis) => (Fᵀ * g * A * Y) i.succ j) = T * M := by
  intro P M T
  have hGram : Fᵀ * g * F = nullGram n := by
    ext i j
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i,rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩ <;>
      simp [nullGram,h00,h0s,hs0,hss]
  obtain ⟨hF,hLeft⟩ := nullFrame_dual_left hn hGram
  let B := Fᵀ * g * A * F
  let W := Fᵀ * g * Y
  let S := Matrix.of fun (i j : Axis) => B i.succ j.succ
  let R := Matrix.of fun (i j : Axis) => W i.succ j
  have hY : nullGramDual n * W = F⁻¹ * Y := by
    change nullGramDual n * ((Fᵀ * g) * Y) = _
    rw [← Matrix.mul_assoc, hLeft]
  have hFactor : B * (nullGramDual n * W) = Fᵀ * g * A * Y := by
    rw [hY]
    change ((Fᵀ * g * A) * F) * (F⁻¹ * Y) = _
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (Fᵀ * g * A), Matrix.mul_nonsing_inv _ hF, mul_one]
  have hProjected :
      Matrix.of (fun (i j : Axis) => (Fᵀ * g * A * Y) i.succ j) = S * (P * R) := by
    rw [← hFactor]
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Fin.sum_univ_succ]
    have hc : B i.succ 0 = 0 := hCol i.succ
    simp only [hc, zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fin.sum_univ_succ]
    have hw : W 0 j = 0 := hY0 j
    simp only [nullGramDual, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, hw, mul_zero, zero_add]
    rfl
  rw [hProjected]
  change P * (S * (P * R)) = (P * S * P) * (P * R + (1-P))
  have hP : P * P = P := project_mul_self n hn
  simp only [mul_add, mul_sub, mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc P P,
    hP]
  rw [sub_self, add_zero]

/-- The original angular Gram matrix is the Gram of the projected
Jacobi matrix, with the identity on the padded normal direction. -/
theorem affineNullFrame_padded_gram {g F : Tensor} {n : Space3}
    (hn : ‖n‖ = 1) (hSym : g.IsSymm)
    (h00 : (Fᵀ * g * F) 0 0 = 0)
    (h0s : ∀ i : Axis, (Fᵀ * g * F) 0 i.succ = n i)
    (hs0 : ∀ i : Axis, (Fᵀ * g * F) i.succ 0 = n i)
    (hss : ∀ i j : Axis, (Fᵀ * g * F) i.succ j.succ = (1 : Mat3) i j)
    (Y : Matrix Index Axis ℝ) (hY0 : ∀ j, (Fᵀ * g * Y) 0 j = 0) :
    let P := Project n
    let M := P * Matrix.of (fun (i j : Axis) => (Fᵀ * g * Y) i.succ j) + (1-P)
    Mᵀ * M = Yᵀ * g * Y + (1-P) := by
  intro P M
  let S : Mat3 := Matrix.of fun i j => (Fᵀ * g * Y) i.succ j
  have hP : P * P = P := project_mul_self n hn
  have hPt : Pᵀ = P := project_transpose n hn
  have hGram : Yᵀ * g * Y = Sᵀ * P * S :=
    affineNullFrame_projected_product hn hSym h00 h0s hs0 hss Y Y hY0 hY0
  have hPN : P * (1-P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have hNP : (1-P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have hNN : (1-P) * (1-P) = 1-P := by rw [mul_sub, mul_one, hNP, sub_zero]
  change (P * S + (1-P))ᵀ * (P * S + (1-P)) = _
  rw [hGram, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_sub,
    Matrix.transpose_one, hPt, add_mul, mul_add (Sᵀ * P), mul_add (1-P),
    Matrix.mul_assoc Sᵀ P (P*S), ← Matrix.mul_assoc P P S, hP,
    ← Matrix.mul_assoc Sᵀ P S, Matrix.mul_assoc Sᵀ P (1-P), hPN, mul_zero,
    ← Matrix.mul_assoc (1-P) P S, hNP, zero_mul, hNN, add_zero, zero_add]

end QG.Scalar.Laboratory
