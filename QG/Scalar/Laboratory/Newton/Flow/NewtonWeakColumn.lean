import QG.Spectral.Calculus

/-! The weak centred-charge test yields a nearby column in the maximal graph. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Recognition QG.Spectral

private theorem norm_le_of_inner_self {H : Hilbert} {v : H.E} {B : ℝ}
    (hB : 0 ≤ B) (h : ‖⟪v, v⟫_ℂ‖ ≤ B * ‖v‖) : ‖v‖ ≤ B := by
  rcases eq_or_lt_of_le (norm_nonneg v) with hv | hv
  · simpa only [← hv] using hB
  · apply le_of_mul_le_mul_right _ hv
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v), pow_two] at h
    exact h

/-- The components below and above absolute centred charge `L` control the
graph output and the discarded norm, respectively. -/
theorem newton_weak_column {H : Hilbert} (A : Spectral H Four) {a L D : ℝ}
    (hL : 0 < L) (hD : 0 ≤ D) (u : H.E)
    (test : ∀ v y, Graph (A.mult fun p => ((p.1 - a : ℝ) : ℂ)) v y →
      ‖⟪y, u⟫_ℂ‖ ≤ D * (‖v‖ + ‖y‖ / L)) :
    ∃ w z, ‖u - w‖ ≤ 2 * D / L ∧
      Graph (A.mult fun p => ((p.1 - a : ℝ) : ℂ)) w z ∧ ‖z‖ ≤ 2 * D := by
  let q : Four → ℂ := fun p => ((p.1 - a : ℝ) : ℂ)
  have hq : Measurable q := by dsimp [q]; fun_prop
  let s : Set Four := {p | ‖q p‖ ≤ L}
  have hs : MeasurableSet s := measurableSet_le hq.norm measurable_const
  let w := A.P s u
  let d := A.P sᶜ u
  let f := q * ind s
  let z := A.bounded f u
  have hfBound (p : Four) : ‖f p‖ ≤ L := by
    by_cases hp : p ∈ s
    · simpa [f, ind, hp] using (show ‖q p‖ ≤ L from hp)
    · simp [f, ind, hp, hL.le]
  have hf : IsBoundedBorel f := ⟨hq.mul (indBB hs).1, L, hfBound⟩
  have hGraph : Graph (A.mult q) w z := by
    simpa only [boundedInd A hs] using multOnBounded A hq (indBB hs) hf u
  refine ⟨w, z, ?_, hGraph, ?_⟩
  · let r : Four → ℂ := sᶜ.indicator (fun p => (q p)⁻¹)
    have hrBound (p : Four) : ‖r p‖ ≤ L⁻¹ := by
      by_cases hp : p ∈ s
      · simpa [r, hp] using (inv_nonneg.mpr hL.le)
      · have hLp : L < ‖q p‖ := lt_of_not_ge hp
        change ‖sᶜ.indicator (fun p => (q p)⁻¹) p‖ ≤ L⁻¹
        rw [indicator_of_mem (show p ∈ sᶜ from hp), norm_inv]
        exact (inv_le_inv₀ (hL.trans hLp) hL).mpr hLp.le
    have hr : IsBoundedBorel r := ⟨hq.inv.indicator hs.compl, L⁻¹, hrBound⟩
    have hInv : q * r = ind sᶜ := by
      ext p
      by_cases hp : p ∈ s
      · simp [r, ind, hp]
      · have hLp : L < ‖q p‖ := lt_of_not_ge hp
        have hn : q p ≠ 0 := norm_pos_iff.mp (hL.trans hLp)
        simp [r, ind, hp, hn]
    have hQR : IsBoundedBorel (q * r) := hInv.symm ▸ indBB hs.compl
    have hId : A.P sᶜ d = d := by
      simpa only [d, inter_self, mul_apply_eq_comp] using
        (DFunLike.congr_fun (A.inter sᶜ sᶜ hs.compl hs.compl) u).symm
    have hHigh : Graph (A.mult q) (A.bounded r d) d := by
      simpa only [hInv, boundedInd A hs.compl, hId] using multOnBounded A hq hr hQR d
    have hSplit : ind sᶜ + ind s = (1 : Four → ℂ) := by
      ext p
      by_cases hp : p ∈ s <;> simp [ind, hp]
    have hSum : u - w = d := by
      apply sub_eq_iff_eq_add.mpr
      have hadd := graphAdd (indBB hs.compl).1 (indBB hs).1
        (graphBounded A (indBB hs.compl) u) (graphBounded A (indBB hs) u)
      rw [hSplit, boundedInd A hs.compl, boundedInd A hs] at hadd
      exact graphUnique (graphOne A u) hadd
    have hInner : ⟪d, u⟫_ℂ = ⟪d, d⟫_ℂ := calc
      _ = ⟪A.P sᶜ d, u⟫_ℂ := by rw [hId]
      _ = ⟪d, d⟫_ℂ := by
        simpa only [(A.symm _ hs.compl).adjoint_eq, d] using
          ContinuousLinearMap.adjoint_inner_left (A.P sᶜ) u d
    rw [hSum]
    apply norm_le_of_inner_self (div_nonneg (mul_nonneg zero_le_two hD) hL.le)
    calc
      ‖⟪d, d⟫_ℂ‖ = ‖⟪d, u⟫_ℂ‖ := by rw [hInner]
      _ ≤ D * (‖A.bounded r d‖ + ‖d‖ / L) := test _ _ hHigh
      _ ≤ D * (L⁻¹ * ‖d‖ + ‖d‖ / L) := by
        apply mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hD
        exact (A.bounded r).le_of_opNorm_le (boundedNorm A hr (inv_nonneg.mpr hL.le) hrBound) d
      _ = (2 * D / L) * ‖d‖ := by simp only [div_eq_mul_inv]; ring
  · have hSq : q * f = f * f := by
      ext p
      by_cases hp : p ∈ s <;> simp [f, ind, hp]
    have hQF : IsBoundedBorel (q * f) := hSq.symm ▸ bbMul hf hf
    have hLow : Graph (A.mult q) z (A.bounded f z) := by
      simpa only [z, hSq, ← boundedMul A hf hf] using multOnBounded A hq hf hQF u
    have hStar : star f = f := by
      ext p
      by_cases hp : p ∈ s <;> simp [f, q, ind, hp]
    have hInner : ⟪A.bounded f z, u⟫_ℂ = ⟪z, z⟫_ℂ := by
      simpa only [boundedAdj A hf, hStar, z] using
        ContinuousLinearMap.adjoint_inner_left (A.bounded f) u z
    apply norm_le_of_inner_self (mul_nonneg zero_le_two hD)
    calc
      ‖⟪z, z⟫_ℂ‖ = ‖⟪A.bounded f z, u⟫_ℂ‖ := by rw [hInner]
      _ ≤ D * (‖z‖ + ‖A.bounded f z‖ / L) := test _ _ hLow
      _ ≤ D * (‖z‖ + (L * ‖z‖) / L) := by
        apply mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hL.le)) hD
        exact (A.bounded f).le_of_opNorm_le (boundedNorm A hf hL.le hfBound) z
      _ = (2 * D) * ‖z‖ := by rw [mul_comm L ‖z‖, mul_div_cancel_right₀ _ hL.ne']; ring

end QG.Scalar.Laboratory
