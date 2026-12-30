import QG.Scalar.Scattering.Trees.Vertices.Projection
import QG.Scalar.Scattering.Trees.Vertices.MixedPairSource
import QG.Scalar.Scattering.Trees.Vertices.TreeWardLinearJet

/-! The transverse tensor symbol in the marked soft-pole numerator. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel

open private padded eta_padded_eta spatial_second_contraction
  from QG.Scalar.Scattering.Trees.Vertices.MixedPairSource

private theorem project_rank_one_slot (l x : Space3) (i j : Axis) :
    mixedPairContraction (TTproject l (symmetricBasis i j)) x x =
      TTproject l (Matrix.of fun b d => x b * x d) i j := by
  let P := Project l
  let R : Mat3 := Matrix.of fun b d => x b * x d
  let u (b : Axis) := ∑ d, P b d * x d
  let s := ∑ d, ∑ b, x b * P b d * x d
  have hPR (b d : Axis) : (P * R) b d = u b * x d := by
    simp only [Matrix.mul_apply, R, Matrix.of_apply, u, Finset.sum_mul, mul_assoc]
  have hPRP : (P * R * P) i j = u i * u j := by
    rw [Matrix.mul_apply]
    simp only [hPR]
    rw [show u j = ∑ d, P j d * x d from rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [show P d j = P j d from project_symm l d j]
    ring
  have hTrace : (P * R).trace = s := by
    simp only [Matrix.trace, Matrix.diag_apply, hPR, u, s, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => ?_
    rw [show P d b = P b d from project_symm l d b]
    ring
  have hProject : TTproject l R i j = u i * u j - (s / 2) * P i j := by
    change (P * R * P) i j - ((P * R).trace / 2) * P i j = _
    rw [hPRP, hTrace]
  have hProduct (i j : Axis) :
      (∑ d, ∑ b, x b * (P b i * P d j) * x d) = u i * u j := by
    simp only [u, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => ?_
    rw [show P b i = P i b from project_symm l b i,
      show P d j = P j d from project_symm l d j]
    ring
  have hTraceProduct :
      (∑ d, ∑ b, x b * (P b d * P i j) * x d) = s * P i j := by
    simp only [s, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by ring
  have hSlot (b d : Axis) :
      x b * TTproject l (symmetricBasis i j) b d * x d =
        (x b * (P b i * P d j) * x d + x b * (P b j * P d i) * x d -
          x b * (P b d * P i j) * x d) / 2 := by
    rw [ttBasis_apply]
    change x b * ((P b i * P d j + P b j * P d i - P b d * P i j) / 2) * x d = _
    ring
  change mixedPairContraction (TTproject l (symmetricBasis i j)) x x = TTproject l R i j
  simp_rw [mixedPairContraction, Finset.sum_mul, hSlot, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hProduct i j, hProduct j i, hTraceProduct, hProject]
  ring

theorem softTT_symbol {ι : Type} [DecidableEq ι] (c : Constants)
    (k : ι → Four) (a : ι) (l : Space3) (i j : Axis) :
    let p := derivativeMultiplier k {a}
    let K := (c.vertex : ℂ) • (basisMode l (.inl (i,j))).1
    (-(∑ u, ∑ v, flatRaise K u v * p u * p v)) =
      (c.vertex : ℂ) *
        (TTproject l (Matrix.of fun b d => (k a).2 b * (k a).2 d) i j : ℝ) := by
  let p := derivativeMultiplier k {a}
  let T := TTproject l (symmetricBasis i j)
  let K := (c.vertex : ℂ) • padded T
  change -(∑ u, ∑ v, flatRaise K u v * p u * p v) = _
  have hK : flatRaise K = K := eta_padded_eta _ _
  rw [hK, ← project_rank_one_slot]
  simp only [K, p, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
  convert spatial_second_contraction k a (c.vertex : ℂ) T using 1
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

end QG.Scalar.Scattering
