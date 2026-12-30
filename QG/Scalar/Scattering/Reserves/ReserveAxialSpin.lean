import QG.Scalar.Scattering.Reserves.ReserveAxialBands
import QG.Scalar.Scattering.SoftLimits.Packets.SoftTensor
import QG.Scalar.Scattering.Trees.Vertices.TreeScale
import QG.Scalar.Scattering.Radial.OccupationRadialReturnNorm

/-! Nonzero screened even and odd spin columns in the transverse part of a
fixed rest fibre. The odd column places its scalar on the unique largest leg. -/

noncomputable section
open Set MeasureTheory
open scoped Classical InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel
open QG.Scalar.Fields (transverse project_rank_one real_inner_sum inner_transverse)

open private transverse_sq from QG.Scalar.Fields.Returns.Laws.RareSymbol
open private project_transverse from QG.Scalar.Scattering.Trees.Vertices.Projection
open private project_dilate from QG.Scalar.Scattering.Trees.Vertices.TreeScale

private def reserveAxialTensor (P k : Space3) : Mat3 :=
  TTproject k (Matrix.of fun a b => P a * P b)

private def reserveAxialTT (P k : Space3) : Fibre :=
  Sum.elim (fun a : Axis × Axis => (reserveAxialTensor P k a.1 a.2 : ℂ)) (fun _ => 0)

private theorem reserveAxialTT_screen (P : Space3) {k : Space3} (hk : k ≠ 0) :
    Screen k (reserveAxialTT P k) := by
  let y := transverse k P
  have hT (i j : Axis) : reserveAxialTensor P k i j =
      y i * y j - ‖y‖ ^ 2 / 2 * Project k i j := project_rank_one k P hk i j
  have htr : ∑ i, reserveAxialTensor P k i i = 0 := by
    simp_rw [hT, Finset.sum_sub_distrib, ← Finset.mul_sum, ← pow_two,
      ← EuclideanSpace.real_norm_sq_eq, project_trace hk]
    ring
  have htrans (j : Axis) : ∑ i, k i * reserveAxialTensor P k i j = 0 := by
    have hy : ∑ i, k i * y i = 0 := by rw [← real_inner_sum]; exact inner_transverse k P hk
    have h (i : Axis) : k i * reserveAxialTensor P k i j =
        (k i * y i) * y j - (k i * Project k i j) * (‖y‖ ^ 2 / 2) := by
      rw [hT]
      ring
    simp_rw [h, Finset.sum_sub_distrib, ← Finset.sum_mul, hy, project_transverse hk j, zero_mul, sub_zero]
  refine ⟨fun i j => ?_, ?_, fun j => ?_⟩
  · change (reserveAxialTensor P k i j : ℂ) = reserveAxialTensor P k j i
    rw [hT, hT, project_symm k i j, mul_comm (y i) (y j)]
  · change (∑ i, (reserveAxialTensor P k i i : ℂ)) = 0
    exact_mod_cast htr
  · change (∑ i, (k i : ℂ) * (reserveAxialTensor P k i j : ℂ)) = 0
    exact_mod_cast htrans j

private theorem reserve_transverse_pos {P k : Space3} (hk : k ≠ 0)
    (h : |⟪P,k⟫_ℝ| < ‖P‖ * ‖k‖) : 0 < ‖transverse k P‖ := by
  have hs := (sq_lt_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg P) (norm_nonneg k))).mpr h
  rw [sq_abs, mul_pow, real_inner_comm] at hs
  have hn : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have h' := (div_lt_iff₀ (pow_pos hn 2)).mpr hs
  have hsq : 0 < ‖transverse k P‖ ^ 2 := by
    rw [transverse_sq k P hk]
    exact sub_pos.mpr h'
  exact norm_pos_iff.mpr (fun hzero => (ne_of_gt hsq) (by simp [hzero]))

private theorem reserveAxialTT_nonzero {P k : Space3} (hk : k ≠ 0)
    (h : |⟪P,k⟫_ℝ| < ‖P‖ * ‖k‖) : reserveAxialTT P k ≠ 0 := by
  let a := ‖k‖⁻¹
  let l := a • k
  have hn : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have ha : 0 < a := inv_pos.mpr hn
  have hl : ‖l‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    exact inv_mul_cancel₀ hn.ne'
  have htrans : transverse l P = transverse k P := by
    unfold l
    simp only [transverse, real_inner_smul_left, norm_smul, Real.norm_of_nonneg ha.le, smul_smul]
    congr 2
    field_simp [ha.ne', hn.ne']
  have ht : reserveAxialTensor P l = reserveAxialTensor P k := by
    change TTproject (a • k) _ = TTproject k _
    simp only [TTproject, project_dilate a ha k]
  have ht' : 0 < ‖reserveAxialTensor P k‖ ^ 2 := by
    rw [← ht]
    change 0 < ‖TTproject l (Matrix.of fun i j => P i * P j)‖ ^ 2
    rw [tt_rank_one_norm_sq l P hl, htrans]
    exact div_pos (pow_pos (reserve_transverse_pos hk h) _) (by norm_num)
  intro hz
  have hz' : reserveAxialTensor P k = 0 := by
    ext i j
    have he : (reserveAxialTensor P k i j : ℂ) = 0 := congrFun hz (tt i j)
    exact_mod_cast he
  rw [hz', norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at ht'
  exact (lt_irrefl _ ht')

private def reserveAxialScalar : Fibre := fun a => if a = sc then 1 else 0

private theorem reserveAxialScalar_screen (k : Space3) : Screen k reserveAxialScalar := by
  simp [Screen, reserveAxialScalar, tt, sc]

private def reserveAxialFactor {n : ℕ} (P : Space3) (q : Shell n)
    (odd : Bool) (i k : Fin n) : Fibre :=
  if odd = true ∧ k = i then reserveAxialScalar else reserveAxialTT P (q k)

/-- Even parity uses only tensor legs. Odd parity uses the scalar at the
chosen leg and the same covariant tensor on the other legs. -/
def reserveAxialSpinColumn {n : ℕ} (P : Space3) (q : Shell n)
    (odd : Bool) (i : Fin n) (a : Spins n) : ℂ :=
  ∏ k, reserveAxialFactor P q odd i k (a k)

theorem reserveAxialSpinColumn_screen {n : ℕ} (P : Space3) {q : Shell n}
    (hq : ∀ k, q k ≠ 0) (odd : Bool) (i : Fin n) :
    SpinScreened q (reserveAxialSpinColumn P q odd i) := by
  intro l a
  let r := ∏ k ∈ Finset.univ.erase l, reserveAxialFactor P q odd i k (a k)
  have hf : Screen (q l) (reserveAxialFactor P q odd i l) := by
    unfold reserveAxialFactor
    split
    · exact reserveAxialScalar_screen _
    · exact reserveAxialTT_screen P (hq l)
  have he : (fun b => reserveAxialSpinColumn P q odd i (Function.update a l b)) =
      r • reserveAxialFactor P q odd i l := by
    funext b
    simp only [reserveAxialSpinColumn, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), Function.update_self, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [he]
  exact Boson.screen_smul r hf

theorem reserveAxialSpinColumn_nonzero {n : ℕ} (P : Space3) {q : Shell n}
    (hq : ∀ k, q k ≠ 0) (htrans : ∀ k, |⟪P,q k⟫_ℝ| < ‖P‖ * ‖q k‖)
    (odd : Bool) (i : Fin n) :
    reserveAxialSpinColumn P q odd i ≠ 0 := by
  have hf (k : Fin n) : reserveAxialFactor P q odd i k ≠ 0 := by
    unfold reserveAxialFactor
    split
    · intro h
      have he := congrFun h sc
      simp [reserveAxialScalar] at he
    · exact reserveAxialTT_nonzero (hq k) (htrans k)
  have hw (k : Fin n) : ∃ a, reserveAxialFactor P q odd i k a ≠ 0 := by
    by_contra! h
    exact hf k (funext fun a => h a)
  choose a ha using hw
  intro h
  exact Finset.prod_ne_zero_iff.mpr (fun k _ => ha k) (congrFun h a)

/-- The nonzero spin coordinates have exactly the intended scalar set,
uniformly over the whole admissible shape patch. -/
theorem reserveAxialSpinColumn_scalar_iff {n : ℕ} (P : Space3) (q : Shell n)
    (odd : Bool) (i : Fin n) (a : Spins n) (ha : reserveAxialSpinColumn P q odd i a ≠ 0)
    (k : Fin n) : a k = sc ↔ odd = true ∧ k = i := by
  have hk := Finset.prod_ne_zero_iff.mp ha k (Finset.mem_univ k)
  unfold reserveAxialFactor at hk
  by_cases h : odd = true ∧ k = i
  · have hs : a k = sc := by
      by_contra hs
      exact hk (by rw [ite_eq_left h]; simp [reserveAxialScalar, hs])
    exact iff_of_true hs h
  · have hs : a k ≠ sc := by
      intro he
      exact hk (by simp [h, he, reserveAxialTT, sc])
    exact iff_of_false hs h

theorem reserveAxialSpinColumn_perm {n : ℕ} (P : Space3) (q : Shell n)
    (odd : Bool) (i : Fin n) (a : Spins n) (σ : Equiv.Perm (Fin n)) :
    reserveAxialSpinColumn P (q ∘ σ) odd (σ.symm i) (a ∘ σ) =
      reserveAxialSpinColumn P q odd i a := by
  unfold reserveAxialSpinColumn
  rw [← Equiv.prod_comp σ (fun k => reserveAxialFactor P q odd i k (a k))]
  apply Finset.prod_congr rfl
  intro k _
  simp only [reserveAxialFactor, Function.comp_apply]
  simp only [show k = σ.symm i ↔ σ k = i from
    ⟨fun h => by rw [h, σ.apply_symm_apply], fun h => by rw [← h, σ.symm_apply_apply]⟩]

end QG.Scalar.Scattering
