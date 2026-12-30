import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.LinearMap
import QG.ScalarModel.BlackHoles.RegularEnergy

/-! Passing spectral cutoff leakage on finitely many vector derivatives
to the corresponding finite real matrix-element derivative. -/

noncomputable section
open scoped ContDiff

namespace QG.Scalar.Geometry.NativeCountJets

variable {D E V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A fixed contractive cutoff needs smallness only on the finitely many
vector derivatives used in the comparison. The second sequence is the
actual derivative leakage after applying the cutoff. -/
theorem sandwich_iteratedFDeriv_le (B : E →L[ℝ] E →L[ℝ] V) (T : E →L[ℝ] E)
    (hT : ‖T‖ ≤ 1) {u : D → E} {k : ℕ} (hu : ContDiff ℝ k u) (p : D)
    {A L : ℕ → ℝ}
    (hA : ∀ i ≤ k, ‖iteratedFDeriv ℝ i u p‖ ≤ A i)
    (hL : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun q => T (u q) - u q) p‖ ≤ L i) :
    ‖iteratedFDeriv ℝ k (fun q => B (T (u q)) (T (u q)) - B (u q) (u q)) p‖ ≤
      ‖B‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (A i * L (k-i) + L i * A (k-i)) := by
  let v := T ∘ u
  let w := v - u
  have hv : ContDiff ℝ k v := T.contDiff.comp hu
  have hw : ContDiff ℝ k w := hv.sub hu
  have hAv (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i v p‖ ≤ A i :=
    (T.norm_iteratedFDeriv_comp_left hu.contDiffAt (by exact_mod_cast hi)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hT).trans (hA i hi))
  let F (q : D) := B (v q) (w q)
  let G (q : D) := B (w q) (u q)
  have hSplit : (fun q => B (T (u q)) (T (u q)) - B (u q) (u q)) = F + G := by
    funext q
    change B (v q) (v q) - B (u q) (u q) = B (v q) (v q - u q) + B (v q - u q) (u q)
    rw [map_sub, map_sub, sub_apply, sub_add_sub_cancel]
  have hF : ContDiff ℝ k F := B.isBoundedBilinearMap.contDiff.comp (hv.prodMk hw)
  have hG : ContDiff ℝ k G := B.isBoundedBilinearMap.contDiff.comp (hw.prodMk hu)
  rw [hSplit, iteratedFDeriv_add_apply hF.contDiffAt hG.contDiffAt]
  apply (norm_add_le _ _).trans
  refine (add_le_add (B.norm_iteratedFDeriv_le_of_bilinear hv hw p le_rfl)
    (B.norm_iteratedFDeriv_le_of_bilinear hw hu p le_rfl)).trans ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  have hB : 0 ≤ ‖B‖ := norm_nonneg B
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) hB
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hk' : k - i ≤ k := Nat.sub_le _ _
  have hLA : 0 ≤ L i := (norm_nonneg _).trans (hL i hi')
  have hAA : 0 ≤ A i := (norm_nonneg _).trans (hA i hi')
  rw [mul_add]
  simp only [mul_assoc]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul (hAv i hi') (hL _ hk') (norm_nonneg _) hAA) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul (hL i hi') (hA _ hk') (norm_nonneg _) hLA) (by positivity))

open ScalarModel
open scoped InnerProductSpace

local instance {H : Hilbert} : InnerProductSpace ℝ H.E := InnerProductSpace.rclikeToReal ℂ H.E

private def realMiddle {H : Hilbert} (M : Op H) : H.E →L[ℝ] H.E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ H.E H.E ℝ).flip (M.restrictScalars ℝ)).comp (innerSL ℝ)

private theorem realMiddle_norm_le {H : Hilbert} (M : Op H) : ‖realMiddle M‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  change |(⟪x, M y⟫_ℂ).re| ≤ ‖M‖ * ‖x‖ * ‖y‖
  calc
    _ ≤ ‖⟪x, M y⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖x‖ * (‖M‖ * ‖y‖) := (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (M.le_opNorm y) (norm_nonneg x))
    _ = _ := by ring

/-- This applies directly to the installed cutoff read once the operator
sandwich and the finite list of cutoff bounds on vector derivatives are supplied. -/
theorem real_sandwich_iteratedFDeriv_le {H : Hilbert} {T M Z : Op H}
    (hZ : Z = T * M * T) (hAdj : T.adjoint = T) (hT : ‖T‖ ≤ 1)
    {u : D → H.E} {k : ℕ} (hu : ContDiff ℝ k u) (p : D) {A L : ℕ → ℝ}
    (hA : ∀ i ≤ k, ‖iteratedFDeriv ℝ i u p‖ ≤ A i)
    (hL : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun q => T (u q) - u q) p‖ ≤ L i) :
    ‖iteratedFDeriv ℝ k (fun q => (ev (u q) Z).re - (ev (u q) M).re) p‖ ≤
      ‖M‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (A i * L (k-i) + L i * A (k-i)) := by
  have hQ : (fun q => (ev (u q) Z).re - (ev (u q) M).re) =
      fun q => realMiddle M (T (u q)) (T (u q)) - realMiddle M (u q) (u q) := by
    funext q
    rw [hZ]
    unfold ev
    simp only [mul_apply_eq_comp]
    rw [← ContinuousLinearMap.adjoint_inner_left, hAdj]
    rfl
  rw [hQ]
  refine (sandwich_iteratedFDeriv_le (realMiddle M) (T.restrictScalars ℝ) (by simpa using hT)
    hu p hA hL).trans ?_
  refine mul_le_mul_of_nonneg_right (realMiddle_norm_le M) (Finset.sum_nonneg fun i hi => ?_)
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hAM (a : ℕ) (ha : a ≤ k) : 0 ≤ A a := (norm_nonneg _).trans (hA _ ha)
  have hLM (a : ℕ) (ha : a ≤ k) : 0 ≤ L a := (norm_nonneg _).trans (hL _ ha)
  exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (hAM i hi') (hLM _ (Nat.sub_le _ _)))
    (mul_nonneg (hLM i hi') (hAM _ (Nat.sub_le _ _))))

end QG.Scalar.Geometry.NativeCountJets
