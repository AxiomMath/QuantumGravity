import QG.Scalar.Scattering.SoftLimits.Packets.SoftReference

/-! Soft tensor cancellation for signed null momenta, including alignment. -/

noncomputable section

open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering

open ScalarModel
open QG.Scalar.Fields (transverse)
open private norm_transverse_sq from QG.Scalar.Scattering.SoftLimits.Packets.SoftTensor
open private abs_entry_le_frobenius from QG.Scalar.Scattering.SoftLimits.Packets.SoftReference

/-- Reversing all four components reverses the soft tensor. -/
theorem softSignedTT_neg (p : Four) (l : Space3) : Tsoft (-p) l = -Tsoft p l := by
  have hgap : (-p).1 - ⟪(-p).2, l⟫_ℝ = -(p.1 - ⟪p.2, l⟫_ℝ) := by
    simp only [Prod.fst_neg, Prod.snd_neg, inner_neg_left]
    ring
  unfold Tsoft
  rw [hgap, inv_neg, neg_smul]
  simp only [Prod.snd_neg, PiLp.neg_apply, neg_mul_neg]

/-- A signed null momentum has exact transverse cancellation even when the
gap is zero. The soft tensor entries are bounded by twice its absolute energy. -/
theorem softSignedTT (p : Four) (hp : minkowski p p = 0) (l : Space3) (hl : ‖l‖ = 1)
    (i j : Axis) :
    TTproject l (Matrix.of fun b d => p.2 b * p.2 d) i j =
      (p.1 - ⟪p.2, l⟫_ℝ) * Tsoft p l i j ∧ |Tsoft p l i j| ≤ 2 * |p.1| := by
  let d := p.1 - ⟪p.2, l⟫_ℝ
  let Q := TTproject l (Matrix.of fun b c => p.2 b * p.2 c)
  have hsq : p.1 ^ 2 = ‖p.2‖ ^ 2 := by
    rw [minkowski, real_inner_self_eq_norm_sq] at hp
    nlinarith only [hp]
  have habs : |p.1| = ‖p.2‖ := by
    simpa only [abs_of_nonneg (norm_nonneg p.2)] using (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
  constructor
  · change Q i j = d * Tsoft p l i j
    by_cases hd : d = 0
    · have he : p.1 = ⟪p.2, l⟫_ℝ := sub_eq_zero.mp hd
      have htrans : ‖transverse l p.2‖ = 0 := by
        apply sq_eq_zero_iff.mp
        rw [norm_transverse_sq l p.2 hl, ← hsq, real_inner_comm p.2 l, he, sub_self]
      have hQsq : ‖Q‖ ^ 2 = 0 := by
        simpa [htrans] using tt_rank_one_norm_sq l p.2 hl
      have hQ : Q = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hQsq)
      rw [hQ, hd, Matrix.zero_apply, zero_mul]
    · change Q i j = d * (d⁻¹ • Q) i j
      rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  · refine (abs_entry_le_frobenius (Tsoft p l) i j).trans ?_
    by_cases hf : 0 ≤ p.1
    · rw [abs_of_nonneg hf] at habs ⊢
      exact norm_Tsoft_le p habs l hl
    · have hn : p.1 < 0 := lt_of_not_ge hf
      have henergy : (-p).1 = ‖(-p).2‖ := by
        simpa only [Prod.fst_neg, Prod.snd_neg, norm_neg, abs_of_neg hn] using habs
      have hb := norm_Tsoft_le (-p) henergy l hl
      rwa [softSignedTT_neg, norm_neg, Prod.fst_neg, ← abs_of_neg hn] at hb

end QG.Scalar.Scattering
