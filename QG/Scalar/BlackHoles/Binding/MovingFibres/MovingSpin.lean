import QG.Canonical.BlackHoles.ReserveFibre
import Mathlib.Logic.Equiv.Fintype
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Order.Interval.Finset.Fin

/-! The frozen even symmetric power in its normalized magnetic basis. -/

noncomputable section

open scoped Classical ComplexConjugate
open QG.Canonical.ReserveFibre

namespace QG.Scalar.Binding.MovingSpin

abbrev Word (d : ℕ) := Fin d → Fin 2
abbrev Weight (d : ℕ) := Fin (d + 1)

private def zeros {d : ℕ} (u : Word d) : Finset (Fin d) :=
  Finset.univ.filter fun i => u i = 0

private def weight {d : ℕ} (u : Word d) : Weight d :=
  ⟨(zeros u).card, Nat.lt_succ_of_le <| by
    simpa only [zeros, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_filter_le Finset.univ (fun i => u i = 0))⟩

private def magnetic {d : ℕ} (m : Weight d) : Finset (Word d) :=
  Finset.univ.filter fun u => (zeros u).card = m.val

private theorem mem_magnetic {d : ℕ} (u : Word d) (m : Weight d) :
    u ∈ magnetic m ↔ weight u = m := by
  simp [magnetic, weight, Fin.ext_iff]

private theorem magnetic_nonempty {d : ℕ} (m : Weight d) : (magnetic m).Nonempty := by
  have hm : m.val ≤ d := Nat.le_of_lt_succ m.isLt
  let u : Word d := fun i => if i.val < m.val then 0 else 1
  let e : {i : Fin d // i.val < m.val} ≃ Fin m.val :=
    { toFun := fun i => ⟨i.val.val, i.property⟩
      invFun := fun j => ⟨⟨j.val, j.isLt.trans_le hm⟩, j.isLt⟩
      left_inv := fun i => Subtype.ext (Fin.ext rfl)
      right_inv := fun _ => Fin.ext rfl }
  refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have hfilter : zeros u = Finset.univ.filter (fun i : Fin d => i.val < m.val) := by
    ext i
    by_cases hi : i.val < m.val <;> simp [zeros, u, hi]
  rw [hfilter, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]

private theorem weight_perm {d : ℕ} (u : Word d) (p : Equiv.Perm (Fin d)) :
    weight (u ∘ p) = weight u := by
  apply Fin.ext
  change (zeros (u ∘ p)).card = (zeros u).card
  simp_rw [zeros, Finset.card_filter]
  exact Equiv.sum_comp p (fun i => if u i = 0 then (1 : ℕ) else 0)

private theorem exists_word_perm {d : ℕ} (u v : Word d) (h : weight u = weight v) :
    ∃ p : Equiv.Perm (Fin d), u ∘ p = v := by
  have hc : Fintype.card {i : Fin d // v i = 0} = Fintype.card {i : Fin d // u i = 0} := by
    simp only [Fintype.card_subtype]
    exact (congrArg Fin.val h).symm
  let e := Fintype.equivOfCardEq hc
  refine ⟨e.extendSubtype, ?_⟩
  funext i
  by_cases hi : v i = 0
  · exact (e.extendSubtype_mem i hi).trans hi.symm
  · have hu := e.extendSubtype_not_mem i hi
    exact (Fin.eq_one_of_ne_zero _ hu).trans (Fin.eq_one_of_ne_zero _ hi).symm

private def scale {d : ℕ} (m : Weight d) : ℂ :=
  (Real.sqrt ((magnetic m).card : ℝ) : ℂ)

private theorem scale_ne_zero {d : ℕ} (m : Weight d) : scale m ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.2 (by exact_mod_cast (magnetic_nonempty m).card_pos)).ne'

private theorem scale_mul_self {d : ℕ} (m : Weight d) :
    scale m * scale m = ((magnetic m).card : ℂ) := by
  rw [scale, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

private theorem filter_magnetic {d : ℕ} (m : Weight d) :
    Finset.univ.filter (· ∈ magnetic m) = magnetic m := by
  ext u
  simp

/-- Isometric inclusion of the normalized weight indicators into all tensor words. -/
def magneticBasis (d : ℕ) : Matrix (Word d) (Weight d) ℂ :=
  fun u m => if u ∈ magnetic m then (scale m)⁻¹ else 0

private theorem star_magneticBasis {d : ℕ} (u : Word d) (m : Weight d) :
    star (magneticBasis d u m) = magneticBasis d u m := by
  by_cases h : u ∈ magnetic m <;> simp [magneticBasis, h, scale]

private theorem magneticBasis_gram (d : ℕ) :
    (magneticBasis d).conjTranspose * magneticBasis d = 1 := by
  ext m n
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_magneticBasis, Matrix.one_apply]
  by_cases hmn : m = n
  · subst n
    simp only [ite_true]
    have he (u : Word d) : magneticBasis d u m * magneticBasis d u m =
        if u ∈ magnetic m then (scale m)⁻¹ * (scale m)⁻¹ else 0 := by
      by_cases h : u ∈ magnetic m <;> simp [magneticBasis, h]
    simp_rw [he]
    rw [← Finset.sum_filter, filter_magnetic]
    simp only [Finset.sum_const, nsmul_eq_mul, ← scale_mul_self m]
    field_simp [scale_ne_zero m]
  · rw [ite_eq_right hmn]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hm : u ∈ magnetic m
    · have hn : u ∉ magnetic n := fun hn => hmn
        (((mem_magnetic u m).mp hm).symm.trans ((mem_magnetic u n).mp hn))
      simp [magneticBasis, hn]
    · simp [magneticBasis, hm]

/-- The tensor product of a two-by-two matrix on the finite word space. -/
def wordMatrix (d : ℕ) (A : SpinMatrix) : Matrix (Word d) (Word d) ℂ :=
  fun u v => ∏ i, A (u i) (v i)

theorem wordMatrix_mul (d : ℕ) (A C : SpinMatrix) :
    wordMatrix d (A * C) = wordMatrix d A * wordMatrix d C := by
  ext u v
  simp only [wordMatrix, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem wordMatrix_one (d : ℕ) : wordMatrix d 1 = 1 := by
  ext u v
  by_cases h : u = v
  · subst v
    simp [wordMatrix]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem wordMatrix_conjTranspose (d : ℕ) (A : SpinMatrix) :
    wordMatrix d A.conjTranspose = (wordMatrix d A).conjTranspose := by
  ext u v
  simp [wordMatrix, Matrix.conjTranspose_apply]

theorem continuous_wordMatrix (d : ℕ) : Continuous (wordMatrix d) :=
  continuous_matrix fun u v => continuous_finsetProd _ fun i _ =>
    continuous_id.matrix_elem (u i) (v i)

private theorem sum_right_basis {d : ℕ} (A : SpinMatrix) (u : Word d) (m : Weight d) :
    (wordMatrix d A * magneticBasis d) u m =
      ∑ v ∈ magnetic m, wordMatrix d A u v * (scale m)⁻¹ := by
  simp only [Matrix.mul_apply, magneticBasis, mul_ite, mul_zero]
  rw [← Finset.sum_filter, filter_magnetic]

private theorem sum_left_basis {d : ℕ} {ι : Type*} (M : Matrix (Word d) ι ℂ)
    (m : Weight d) (i : ι) :
    ((magneticBasis d).conjTranspose * M) m i =
      ∑ u ∈ magnetic m, (scale m)⁻¹ * M u i := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_magneticBasis]
  simp only [magneticBasis, ite_mul, zero_mul]
  rw [← Finset.sum_filter, filter_magnetic]

private theorem wordMatrix_basis_perm {d : ℕ} (A : SpinMatrix) (u : Word d)
    (p : Equiv.Perm (Fin d)) (m : Weight d) :
    (wordMatrix d A * magneticBasis d) (u ∘ p) m =
      (wordMatrix d A * magneticBasis d) u m := by
  let e : Equiv.Perm (Word d) := Equiv.arrowCongr p.symm (Equiv.refl _)
  have he (v : Word d) : e v = v ∘ p := by
    funext i
    simp [e]
  simp only [Matrix.mul_apply]
  rw [← Equiv.sum_comp e (fun v => wordMatrix d A (u ∘ p) v * magneticBasis d v m)]
  apply Finset.sum_congr rfl
  intro v _
  rw [he]
  have hprod : wordMatrix d A (u ∘ p) (v ∘ p) = wordMatrix d A u v :=
    Equiv.prod_comp p (fun i => A (u i) (v i))
  rw [hprod]
  simp only [magneticBasis, mem_magnetic, weight_perm]

private theorem wordMatrix_basis_constant {d : ℕ} (A : SpinMatrix)
    (u v : Word d) (h : weight u = weight v) (m : Weight d) :
    (wordMatrix d A * magneticBasis d) u m = (wordMatrix d A * magneticBasis d) v m := by
  obtain ⟨p, rfl⟩ := exists_word_perm u v h
  exact (wordMatrix_basis_perm A u p m).symm

private theorem magnetic_projection_fixes {d : ℕ} {ι : Type*} (M : Matrix (Word d) ι ℂ)
    (h : ∀ u v, weight u = weight v → ∀ i, M u i = M v i) :
    magneticBasis d * ((magneticBasis d).conjTranspose * M) = M := by
  ext u i
  have hB (m : Weight d) : magneticBasis d u m =
      if m = weight u then (scale (weight u))⁻¹ else 0 := by
    by_cases hm : m = weight u
    · subst m
      simp [magneticBasis, mem_magnetic]
    · simp [magneticBasis, mem_magnetic, hm, Ne.symm hm]
  rw [Matrix.mul_apply]
  simp only [hB, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum_left_basis]
  have he (v : Word d) (hv : v ∈ magnetic (weight u)) : M v i = M u i :=
    h v u ((mem_magnetic v (weight u)).mp hv) i
  rw [Finset.sum_congr rfl (fun v hv => congrArg ((scale (weight u))⁻¹ * ·) (he v hv))]
  simp only [Finset.sum_const, nsmul_eq_mul, ← scale_mul_self (weight u)]
  field_simp [scale_ne_zero (weight u)]

/-- The symmetric tensor representation as a matrix on all magnetic weights. -/
def symmetricPower (d : ℕ) (A : SpinMatrix) : Matrix (Weight d) (Weight d) ℂ :=
  (magneticBasis d).conjTranspose * (wordMatrix d A * magneticBasis d)

theorem symmetricPower_intertwines (d : ℕ) (A : SpinMatrix) :
    magneticBasis d * symmetricPower d A = wordMatrix d A * magneticBasis d :=
  magnetic_projection_fixes _ (wordMatrix_basis_constant A)

theorem symmetricPower_mul (d : ℕ) (A C : SpinMatrix) :
    symmetricPower d (A * C) = symmetricPower d A * symmetricPower d C := by
  calc
    _ = (magneticBasis d).conjTranspose * (wordMatrix d A * (wordMatrix d C * magneticBasis d)) := by
      simp only [symmetricPower, wordMatrix_mul, Matrix.mul_assoc]
    _ = (magneticBasis d).conjTranspose * (wordMatrix d A * (magneticBasis d * symmetricPower d C)) := by
      rw [symmetricPower_intertwines]
    _ = _ := by simp only [symmetricPower, Matrix.mul_assoc]

theorem symmetricPower_one (d : ℕ) : symmetricPower d 1 = 1 := by
  rw [symmetricPower, wordMatrix_one, Matrix.one_mul, magneticBasis_gram]

theorem symmetricPower_conjTranspose (d : ℕ) (A : SpinMatrix) :
    symmetricPower d A.conjTranspose = (symmetricPower d A).conjTranspose := by
  simp only [symmetricPower, wordMatrix_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem symmetricPower_unitary (d : ℕ) (A : SpinMatrix) (h : A.conjTranspose * A = 1) :
    (symmetricPower d A).conjTranspose * symmetricPower d A = 1 := by
  rw [← symmetricPower_conjTranspose, ← symmetricPower_mul, h, symmetricPower_one]

theorem continuous_symmetricPower (d : ℕ) : Continuous (symmetricPower d) :=
  continuous_const.matrix_mul ((continuous_wordMatrix d).matrix_mul continuous_const)

theorem symmetricPower_even_neg (J : ℕ) (A : SpinMatrix) :
    symmetricPower (2 * J) (-A) = symmetricPower (2 * J) A := by
  have hword : wordMatrix (2 * J) (-A) = wordMatrix (2 * J) A := by
    ext u v
    simp only [wordMatrix, Matrix.neg_apply]
    calc
      (∏ i, -A (u i) (v i)) = ∏ i, (-1 : ℂ) * A (u i) (v i) :=
        Finset.prod_congr rfl fun _ _ => (neg_one_mul _).symm
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
        norm_num
  rw [symmetricPower, symmetricPower, hword]

/-- The frozen double sum is the normalized magnetic matrix coefficient. -/
theorem spinEntry_eq (g : Rotation) (J : ℕ) (m n : Weight (2 * J)) :
    spinEntry g J m.val n.val = symmetricPower (2 * J) g.spin m n := by
  rw [symmetricPower, sum_left_basis]
  simp_rw [sum_right_basis]
  change (∑ u ∈ magnetic m, ∑ v ∈ magnetic n, wordMatrix (2 * J) g.spin u v) /
      (Real.sqrt (((magnetic m).card : ℝ) * (magnetic n).card) : ℂ) =
    ∑ u ∈ magnetic m, (scale m)⁻¹ * (∑ v ∈ magnetic n, wordMatrix (2 * J) g.spin u v * (scale n)⁻¹)
  rw [Real.sqrt_mul (by positivity), Complex.ofReal_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, ← Finset.sum_mul, ← Finset.mul_sum, scale]
  ring

/-- The canonical spin matrix on the complete magnetic range. -/
def spinMatrix (g : Rotation) (J : ℕ) : Matrix (Weight (2 * J)) (Weight (2 * J)) ℂ :=
  fun m n => spinEntry g J m.val n.val

theorem spinMatrix_eq (g : Rotation) (J : ℕ) : spinMatrix g J = symmetricPower (2 * J) g.spin :=
  Matrix.ext fun m n => spinEntry_eq g J m n

theorem spinMatrix_id {g : Rotation} (h : g.spin = 1) (J : ℕ) :
    spinMatrix g J = 1 := by
  rw [spinMatrix_eq, h, symmetricPower_one]

theorem spinMatrix_comp {g h k : Rotation} (hm : k.spin = g.spin * h.spin) (J : ℕ) :
    spinMatrix k J = spinMatrix g J * spinMatrix h J := by
  rw [spinMatrix_eq, spinMatrix_eq, spinMatrix_eq, hm, symmetricPower_mul]

theorem spinMatrix_unitary (g : Rotation) (J : ℕ) :
    (spinMatrix g J).conjTranspose * spinMatrix g J = 1 := by
  rw [spinMatrix_eq]
  exact symmetricPower_unitary _ _ g.unitary

theorem spinMatrix_neg_lift {g h : Rotation} (hneg : h.spin = -g.spin) (J : ℕ) :
    spinMatrix h J = spinMatrix g J := by
  rw [spinMatrix_eq, spinMatrix_eq, hneg, symmetricPower_even_neg]

@[simp] theorem spinEntry_zero (g : Rotation) : spinEntry g 0 0 0 = 1 := by
  simp [spinEntry]

/-- The identity lift on spinors and physical momentum. -/
def identity : Rotation where
  spin := 1
  unitary := by simp
  determinant := Matrix.det_one
  momentum := LinearIsometryEquiv.refl ℝ _
  covers _ := by simp

/-- Compose the spin lifts and the spatial rotations in the same order. -/
def compose (g h : Rotation) : Rotation where
  spin := g.spin * h.spin
  unitary := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = h.spin.conjTranspose * ((g.spin.conjTranspose * g.spin) * h.spin) := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [g.unitary, Matrix.one_mul, h.unitary]
  determinant := by rw [Matrix.det_mul, g.determinant, h.determinant, mul_one]
  momentum := h.momentum.trans g.momentum
  covers k := by
    rw [LinearIsometryEquiv.trans_apply, g.covers, h.covers, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- The other spin lift of the same momentum rotation. -/
def negativeLift (g : Rotation) : Rotation where
  spin := -g.spin
  unitary := by simpa using g.unitary
  determinant := by norm_num [Matrix.det_neg, g.determinant]
  momentum := g.momentum
  covers k := by simpa using g.covers k

@[simp] theorem spinMatrix_identity (J : ℕ) : spinMatrix identity J = 1 :=
  spinMatrix_id rfl J

theorem spinMatrix_compose (g h : Rotation) (J : ℕ) :
    spinMatrix (compose g h) J = spinMatrix g J * spinMatrix h J :=
  spinMatrix_comp rfl J

@[simp] theorem spinMatrix_negativeLift (g : Rotation) (J : ℕ) :
    spinMatrix (negativeLift g) J = spinMatrix g J :=
  spinMatrix_neg_lift rfl J

/-- The same symmetric power defines a unitary representation of the full spin group. -/
def representation (d : ℕ) :
    Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.unitaryGroup (Weight d) ℂ where
  toFun A := ⟨symmetricPower d A.val, Matrix.mem_unitaryGroup_iff'.mpr
    (symmetricPower_unitary d A.val (Matrix.mem_unitaryGroup_iff'.mp A.property.1))⟩
  map_one' := Subtype.ext (symmetricPower_one d)
  map_mul' A C := Subtype.ext (symmetricPower_mul d A.val C.val)

end QG.Scalar.Binding.MovingSpin
