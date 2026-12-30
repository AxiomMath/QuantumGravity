import QG.Spectral.Powers
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! Extending an exact sequence of removal rows from a dense set. -/

noncomputable section

open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Fields

open ScalarModel

theorem hasSum_norm_sq_of_dense_rows {H : Hilbert} (A : ℕ → Op H)
    (R : H.E → ℝ) (hR : Continuous R) {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ v, R v ≤ K^2 * ‖v‖^2)
    {V : Set H.E} (hV : Dense V)
    (hEq : ∀ v ∈ V, HasSum (fun i => ‖A i v‖^2) (R v)) :
    ∀ v, HasSum (fun i => ‖A i v‖^2) (R v) := by
  have hFin (s : Finset ℕ) (v : H.E) : ∑ i ∈ s, ‖A i v‖^2 ≤ R v := by
    have hL : Continuous (fun v : H.E => ∑ i ∈ s, ‖A i v‖^2) :=
      continuous_finsetSum _ fun i _ => (A i).continuous.norm.pow _
    have hc : IsClosed {v : H.E | ∑ i ∈ s, ‖A i v‖^2 ≤ R v} := isClosed_le hL hR
    refine closure_minimal (fun x hx => ?_) hc (hV v)
    change ∑ i ∈ s, ‖A i x‖^2 ≤ R x
    rw [← (hEq x hx).tsum_eq]
    exact (hEq x hx).summable.sum_le_tsum s (fun i _ => sq_nonneg _)
  have hSum (v : H.E) : Summable (fun i => ‖A i v‖^2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) (fun s => hFin s v)
  let B : H.E →ₗ[ℂ] lp (fun _ : ℕ => H.E) 2 :=
    { toFun := fun v => ⟨fun i => A i v, memℓp_gen (by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hSum v)⟩
      map_add' := by intro x y; apply lp.ext; funext i; exact map_add (A i) x y
      map_smul' := by intro a x; apply lp.ext; funext i; exact map_smul (A i) a x }
  have hNorm (v : H.E) : ‖B v‖^2 = ∑' i, ‖A i v‖^2 := by
    change ‖B v‖^2 = ∑' i, ‖(B v) i‖^2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) (B v)
  have hB (v : H.E) : ‖B v‖ ≤ K * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
    rw [hNorm, mul_pow]
    exact ((hSum v).tsum_le_of_sum_le fun s => hFin s v).trans (hBound v)
  let T := B.mkContinuous K hB
  have hCont : Continuous (fun v : H.E => ‖B v‖^2) := T.continuous.norm.pow _
  intro v
  have hAll : ‖B v‖^2 = R v := by
    have hc : IsClosed {v : H.E | ‖B v‖^2 = R v} := isClosed_eq hCont hR
    refine closure_minimal (fun x hx => ?_) hc (hV v)
    change ‖B x‖^2 = R x
    rw [hNorm, (hEq x hx).tsum_eq]
  rw [hNorm] at hAll
  exact hAll ▸ (hSum v).hasSum

end QG.Scalar.Fields
