import QG.Scalar.Measurements.NullFaces.Operators.FaceClippedDuhamel
import QG.Scalar.Measurements.NullFaces.Operators.FacePassiveUnusedComparison

/-! The same exponential and cut estimates on the full idle writer column. -/

noncomputable section
open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Recognition QG.Witness

variable {Y : Hilbert}

open private faceAuxiliaryAmplifyUnitary from QG.Scalar.Measurements.NullFaces.Operators.FacePassiveUnusedComparison

theorem faceClippedAmplify_selfAdjoint (B : Op Y) (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (amplify ℕ B : Op (joint Y ℕ)) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪amplify ℕ B x,y⟫_ℂ = ⟪x,amplify ℕ B y⟫_ℂ
  rw [← (lp.hasSum_inner (𝕜 := ℂ) (amplify ℕ B x) y).tsum_eq,
    ← (lp.hasSum_inner (𝕜 := ℂ) x (amplify ℕ B y)).tsum_eq]
  exact tsum_congr fun j => (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB) (x j) (y j)

theorem faceClippedColumn_evaluation (B : Op Y) (hB : IsSelfAdjoint B) (t : ℝ)
    (v : (joint Y ℕ).E) (j : ℕ) :
    faceClippedUnitary (H := joint Y ℕ) (amplify (H := Y) (K := Y) ℕ B)
      (faceClippedAmplify_selfAdjoint (Y := Y) B hB) t v j =
      faceClippedUnitary B hB t (v j) := by
  let E : Between (joint Y ℕ) Y := lp.evalCLM ℂ (fun _ : ℕ => Y.E) 2 j
  exact (faceClippedUnitary_intertwines (H := joint Y ℕ) (K := Y) (amplify ℕ B) B
    (faceClippedAmplify_selfAdjoint B hB) hB E (fun _ => rfl) t v).symm

theorem faceClippedColumn_tendsto (P R : Op Y) (hP : P * P = P) (B : ℕ → Op Y) {M : ℝ}
    (hM : 0 ≤ M)
    (hLimit : ∀ x, P x = x → Tendsto (fun n => B n x) atTop (𝓝 (R x)))
    (hBound : ∀ n x, P x = x → ‖B n x - R x‖ ≤ M * ‖x‖)
    (v : (joint Y ℕ).E) (hv : ∀ j, P (v j) = v j) :
    Tendsto (fun n => amplify ℕ (B n) v) atTop (𝓝 (amplify ℕ R v)) := by
  let T (n : ℕ) : Op Y := (B n - R).comp P
  have hFix (x : Y.E) : P (P x) = P x := DFunLike.congr_fun hP x
  have hBoundT (n : ℕ) : ‖T n‖ ≤ M * ‖P‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg P))
    intro x
    change ‖B n (P x) - R (P x)‖ ≤ _
    exact (hBound n (P x) (hFix x)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (P.le_opNorm x) hM)
  have hStrong (x : Y.E) : Tendsto (fun n => T n x) atTop (𝓝 ((0 : Op Y) x)) := by
    simpa only [T, ContinuousLinearMap.comp_apply, sub_apply, zero_apply, sub_self] using
      (hLimit (P x) (hFix x)).sub (tendsto_const_nhds (x := R (P x)))
  have hAmp := amplifyLimits (R := ℕ) hBoundT hStrong v
  have hZero : amplify ℕ (0 : Op Y) v = 0 := lp.ext (funext fun j => zero_apply (v j))
  rw [hZero] at hAmp
  have hDiff (n : ℕ) : amplify ℕ (T n) v = amplify ℕ (B n) v - amplify ℕ R v := by
    apply lp.ext
    funext j
    change B n (P (v j)) - R (P (v j)) = _
    rw [hv j]
    rfl
  simp only [hDiff] at hAmp
  simpa only [sub_add_cancel, zero_add] using hAmp.add (tendsto_const_nhds (x := amplify ℕ R v))

theorem faceClippedColumn_bound (B R P : Op Y) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ x, P x = x → ‖B x - R x‖ ≤ M * ‖x‖)
    (v : (joint Y ℕ).E) (hv : ∀ j, P (v j) = v j) :
    ‖amplify ℕ B v - amplify ℕ R v‖ ≤ M * ‖v‖ :=
  idleBound hM fun j => hBound (v j) (hv j)

end QG.Scalar.Laboratory
