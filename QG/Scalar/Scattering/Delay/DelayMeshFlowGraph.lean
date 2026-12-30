import QG.Scalar.Scattering.Delay.DelayMeshFlowRun
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The full derivative graph of the orthogonal exponential group. -/

noncomputable section

open Filter NormedSpace ContinuousLinearMap
open scoped Topology InnerProductSpace Classical

namespace QG.Scalar.Scattering

open ScalarModel Canonical.RadialDelay

variable {c : Constants} {x : Realized c} {M : UpperMesh}

open private Piece P correction correction_support correction_summable from QG.Scalar.Scattering.Delay.DelayMeshUnitary
open private meshExpPiece meshExpPiece_deriv meshExpPiece_unitary meshExpPiece_support from QG.Scalar.Scattering.Delay.DelayMeshFlowRun

private theorem meshProjection_hasSum (d : Design c M) (v : x.H.E) :
    HasSum (fun i => P d i v) (∑' i, P d i v) ∧
      ‖∑' i, P d i v‖ ^ 2 = ∑' i, ‖P d i v‖ ^ 2 :=
  delayPiece_hasSum_normSq x d (fun i => delayPna_idempotent x d i.1 i.2 v)
    (delayPiece_norm_sq_summable x d v)

private theorem meshProjection_norm_le (d : Design c M) (v : x.H.E) :
    ‖∑' i, P d i v‖ ≤ ‖v‖ := by
  let y := ∑' i, P d i v
  have hinner (i : Piece) : ⟪P d i v, v⟫_ℂ = (‖P d i v‖ : ℂ)^2 := by
    calc
      _ = ⟪P d i (P d i v), v⟫_ℂ := by rw [delayPna_idempotent]
      _ = ⟪P d i v, P d i v⟫_ℂ := by
        rw [← (P d i).adjoint_inner_right, (delayPna_selfAdjoint x d i.1 i.2).adjoint_eq]
      _ = _ := inner_self_eq_norm_sq_to_K _
  have hh := Complex.reCLM.hasSum ((innerSL ℂ v).hasSum (meshProjection_hasSum d v).1)
  have he : (⟪y, v⟫_ℂ).re = ‖y‖ ^ 2 := by
    rw [← inner_conj_symm y v, Complex.conj_re]
    change (⟪v, y⟫_ℂ).re = ‖∑' i, P d i v‖ ^ 2
    rw [(meshProjection_hasSum d v).2]
    exact (hh.congr_fun (fun i => by
      symm
      change (⟪v, P d i v⟫_ℂ).re = _
      rw [← inner_conj_symm v (P d i v), Complex.conj_re, hinner,
        ← Complex.ofReal_pow, Complex.ofReal_re])).tsum_eq.symm
  have h := (Complex.re_le_norm ⟪y, v⟫_ℂ).trans (norm_inner_le_norm y v)
  rw [he, pow_two] at h
  change ‖y‖ ≤ ‖v‖
  by_cases hy : y = 0
  · simpa only [hy, norm_zero] using norm_nonneg v
  · exact le_of_mul_le_mul_left h (norm_pos_iff.mpr hy)

private def meshProjection (d : Design c M) : Op x.H :=
  ({ toFun := fun v => ∑' i, P d i v
     map_add' := fun u v => by simp only [map_add, (meshProjection_hasSum d u).1.summable.tsum_add
       (meshProjection_hasSum d v).1.summable]
     map_smul' := fun a v => by simp only [map_smul, RingHom.id_apply,
       (meshProjection_hasSum d v).1.summable.tsum_const_smul] } : x.H.E →ₗ[ℂ] x.H.E).mkContinuous 1
    (fun v => by
      change ‖∑' i, P d i v‖ ≤ 1 * ‖v‖
      simpa only [one_mul] using meshProjection_norm_le d v)

private theorem meshProjection_fixed (d : Design c M) (i : Piece) (v : x.H.E)
    (h : P d i v = v) : meshProjection d v = v := by
  change ∑' j, P d j v = v
  rw [tsum_eq_single i (fun j hj => by rw [← h, delayPna_disjoint x d hj]), h]

private theorem meshProjection_piece (d : Design c M) (i : Piece) (v : x.H.E) :
    P d i (meshProjection d v) = P d i v := by
  change P d i (∑' j, P d j v) = P d i v
  rw [(P d i).map_tsum (meshProjection_hasSum d v).1.summable,
    tsum_eq_single i (fun j hj => delayPna_disjoint x d hj.symm v), delayPna_idempotent]

private theorem meshExpPiece_increment_le (X : Piece → Op x.H)
    (hX : ∀ i, X i ∈ skewAdjoint (Op x.H)) (i : Piece) (v : x.H.E) (t : ℝ) :
    ‖meshExpPiece X t i v - v‖ ≤ |t| * ‖X i v‖ := by
  let g (r : ℝ) := meshExpPiece X (r * t) i v
  have hg (r : ℝ) : HasDerivAt g (t • meshExpPiece X (r * t) i (X i v)) r := by
    simpa only [g, one_mul, Function.comp_def, id_eq] using (meshExpPiece_deriv X i v (r*t)).scomp r
      ((hasDerivAt_id r).mul_const t)
  have hb (r : ℝ) : ‖t • meshExpPiece X (r * t) i (X i v)‖ ≤ |t| * ‖X i v‖ := by
    rw [norm_smul, Real.norm_eq_abs, (meshExpPiece X (r * t) i).norm_map_of_mem_unitary
      (meshExpPiece_unitary X hX (r * t) i)]
  simpa only [g, one_mul, zero_mul, meshExpPiece, zero_smul, exp_zero, one_apply_eq_self] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' (fun r _ => (hg r).hasDerivWithinAt) (fun r _ => hb r)

private theorem delayMeshRun_increment_fixed (d : Design c M) (X : Piece → Op x.H)
    (hX : ∀ i, X i ∈ skewAdjoint (Op x.H))
    (hP : ∀ i, P d i * X i = X i ∧ X i * P d i = X i) (t : ℝ) (v : x.H.E) :
    meshProjection d (delayMeshRun d X hX hP t v - v) = delayMeshRun d X hX hP t v - v := by
  let C := correction (meshExpPiece X t)
  have he : delayMeshRun d X hX hP t v - v = ∑' i, C i v := by
    change (v + ∑' i, C i v) - v = _
    abel
  rw [he, (meshProjection d).map_tsum (correction_summable d _ (meshExpPiece_unitary X hX t)
    (meshExpPiece_support d X hP t) v)]
  exact tsum_congr fun i => meshProjection_fixed d i _
    (DFunLike.congr_fun (correction_support d _ (meshExpPiece_support d X hP t) i).1 v)

/-- The derivative is characterized by the bounded generator on each
piece and vanishes on the orthogonal complement of all pieces. -/
theorem delayMeshRun_hasDerivAt_iff (d : Design c M) (X : Piece → Op x.H)
    (hX : ∀ i, X i ∈ skewAdjoint (Op x.H))
    (hP : ∀ i, P d i * X i = X i ∧ X i * P d i = X i) (v y : x.H.E) :
    HasDerivAt (fun t => delayMeshRun d X hX hP t v) y 0 ↔
      meshProjection d y = y ∧ ∀ i, P d i y = X i v := by
  constructor
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · have h₁ := h.sub_const v
      have h₂ := ((meshProjection d).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h₁
      change HasDerivAt (fun t => meshProjection d (delayMeshRun d X hX hP t v - v))
        (meshProjection d y) 0 at h₂
      simp only [delayMeshRun_increment_fixed] at h₂
      exact h₂.unique h₁
    · have h₁ := ((P d i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
      change HasDerivAt (fun t => P d i (delayMeshRun d X hX hP t v)) (P d i y) 0 at h₁
      simp only [delayMeshRun_piece] at h₁
      have h₂ := meshExpPiece_deriv X i (P d i v) 0
      simp only [meshExpPiece, zero_smul, exp_zero, one_apply_eq_self] at h₂
      exact (h₁.unique h₂).trans (DFunLike.congr_fun (hP i).2 v)
  · rintro ⟨hy, hpieces⟩
    let C := fun t => correction (meshExpPiece X t)
    let f (t : ℝ) (i : Piece) := t⁻¹ • C t i v - P d i y
    have hf (t : ℝ) (i : Piece) : P d i (f t i) = f t i := by
      dsimp only [f, C]
      rw [map_sub, map_smul_of_tower, delayPna_idempotent, ← mul_apply_eq_comp]
      rw [DFunLike.congr_fun (correction_support d _ (meshExpPiece_support d X hP t) i).1 v]
    have hnorm (t : ℝ) (i : Piece) : ‖t⁻¹ • C t i v‖ ≤ ‖P d i y‖ := by
      by_cases ht : t = 0
      · simp [ht]
      · rw [hpieces, norm_smul, Real.norm_eq_abs, abs_inv]
        exact (mul_le_mul_of_nonneg_left (meshExpPiece_increment_le X hX i v t) (by positivity)).trans_eq
          (by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul])
    have hb (t : ℝ) (i : Piece) : ‖f t i‖ ^ 2 ≤ 4 * ‖P d i y‖ ^ 2 := by
      calc
        _ ≤ (2 * ‖P d i y‖)^2 := pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add (hnorm t i) le_rfl)) 2
        _ = _ := by ring
    have ht (i : Piece) : Tendsto (fun t => f t i) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h := (meshExpPiece_deriv X i v 0).tendsto_slope_zero
      simpa only [zero_add, f, C, correction, sub_apply, one_apply_eq_self, meshExpPiece, zero_smul, exp_zero,
        ← hpieces, sub_self] using h.sub_const (X i v)
    have hsum := delayPiece_sum_tendsto x d hf ((delayPiece_norm_sq_summable x d y).mul_left 4) hb ht
    have h := hsum.add_const y
    rw [zero_add] at h
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    simp only [zero_add]
    refine h.congr fun t => ?_
    change (∑' i, f t i) + y = t⁻¹ • (delayMeshRun d X hX hP t v - delayMeshRun d X hX hP 0 v)
    rw [delayMeshRun_zero]
    have hs := correction_summable d (meshExpPiece X t) (meshExpPiece_unitary X hX t)
      (meshExpPiece_support d X hP t) v
    rw [show ∑' i, f t i = (∑' i, t⁻¹ • C t i v) - meshProjection d y from
      (hs.const_smul (t⁻¹)).tsum_sub (meshProjection_hasSum d y).1.summable,
      hy, sub_add_cancel, hs.tsum_const_smul]
    congr 1
    change (∑' i, C t i v) = (v + ∑' i, C t i v) - v
    abel

theorem delayMeshRun_derivative_closed (d : Design c M) (X : Piece → Op x.H)
    (hX : ∀ i, X i ∈ skewAdjoint (Op x.H))
    (hP : ∀ i, P d i * X i = X i ∧ X i * P d i = X i) :
    IsClosed {z : x.H.E × x.H.E | HasDerivAt (fun t => delayMeshRun d X hX hP t z.1) z.2 0} := by
  simp only [delayMeshRun_hasDerivAt_iff]
  refine (isClosed_eq ((meshProjection d).continuous.comp continuous_snd) continuous_snd).inter ?_
  change IsClosed {z : x.H.E × x.H.E | ∀ i : Piece, P d i z.2 = X i z.1}
  rw [Set.ofPred_forall]
  exact isClosed_iInter (fun i : Piece =>
    isClosed_eq ((P d i).continuous.comp continuous_snd) ((X i).continuous.comp continuous_fst))

end QG.Scalar.Scattering
