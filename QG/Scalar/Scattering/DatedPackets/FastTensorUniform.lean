import QG.Scalar.Scattering.DatedPackets.FastTensorParity

/-! The parity inequalities use a single constant on all normalized
legs, including both choices of the sign of the time component. -/

noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise

namespace QG.Scalar.Scattering.FastTensor

open ScalarModel Boson

open private half quarter wave wave_bound half_norm half_mixed
  from QG.Scalar.Scattering.DatedPackets.FastTensorTurns
open private axial wave_half wave_odd wave_even wave_central
  from QG.Scalar.Scattering.DatedPackets.FastTensorParity

private theorem even_comparison {B δ : ℝ} (hB : 0 < B)
    (hQ : ∀ x : CubicJet, ‖quarter.jet x‖ ≤ B * ‖x‖) (v m : CubicJet)
    (hd : ‖v-m‖ ≤ 252 * δ^2) (hm : ‖m + quarter.jet m‖ ≤ 648 * δ^2) :
    ‖v + quarter.jet v‖ ≤ (900 + 252 * B) * δ^2 := by
  have hq : ‖quarter.jet (v-m)‖ ≤ B * (252 * δ^2) :=
    (hQ _).trans (mul_le_mul_of_nonneg_left hd hB.le)
  rw [show v + quarter.jet v = v - m + quarter.jet (v-m) + (m+quarter.jet m) by
    rw [map_sub]; abel]
  apply (norm_add_le _ _).trans
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add hd hq)) hm).trans_eq (by ring)

private theorem parity :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ), 0 ≤ δ →
      ∀ (A : MetricMatrix) (f : Axis → ℂ) (t : ℂ),
      Aᵀ = A → A.trace = 0 → (∀ i j, ‖A i j‖ ≤ 18) →
      (∀ i, ‖A 2 i‖ ≤ 54 * δ) → ‖A 2 2‖ ≤ 162 * δ^2 →
      (∀ i, ‖f i‖ ≤ 1) → (∀ i, i ≠ 2 → ‖f i‖ ≤ δ) → ‖t‖ ≤ 1 →
      let z := wave A f t
      let v := z + half.jet z
      ‖v‖ ≤ C ∧ ‖quarter.jet v‖ ≤ C ∧ ‖z - half.jet z‖ ≤ C * δ ∧
        ‖v + quarter.jet v‖ ≤ C * δ^2 := by
  obtain ⟨B, hB, hQ⟩ := quarter.jet.toContinuousLinearMap.bound
  let C := 900 + 252 * B
  have hC : 900 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, by linarith, ?_⟩
  intro δ hδ A f t hs htr hA hm hc hf ho ht z v
  have ha : ‖A‖ ≤ 18 := (Matrix.norm_le_iff (by norm_num)).mpr hA
  have hb := (half_norm A).trans ha
  have hS : ‖A + half.mat A‖ ≤ 36 :=
    (norm_add_le _ _).trans (by linarith)
  have hD := half_mixed hδ hs hm
  let e := axial f
  let o := f - e
  have he (i : Axis) : ‖e i‖ ≤ 1 := by
    simp only [e, axial]
    split_ifs
    · exact hf i
    · simp
  have h₁ (i : Axis) : ‖o i‖ ≤ min δ 1 := by
    by_cases hi : i = 2
    · simpa only [o, e, Pi.sub_apply, axial, ite_eq_left hi, sub_self, norm_zero] using
        (le_min hδ zero_le_one)
    · simpa only [o, e, Pi.sub_apply, axial, ite_eq_right hi, sub_zero] using le_min (ho i hi) (hf i)
  have h₂ (i : Axis) : ‖(e-o) i‖ ≤ 1 := by
    by_cases hi : i = 2
    · simpa only [o, e, Pi.sub_apply, axial, ite_eq_left hi, sub_self, sub_zero] using hf i
    · simpa only [o, e, Pi.sub_apply, axial, ite_eq_right hi, sub_zero, zero_sub, norm_neg] using hf i
  have heq : e + o = f := by dsimp only [o]; abel
  have hz : half.jet z = wave (half.mat A) (e-o) t := wave_half A f t
  have hv : ‖v‖ ≤ 36 := by
    unfold v
    rw [hz]
    exact (norm_add_le _ _).trans ((add_le_add ((wave_bound hf ht).trans ha)
      ((wave_bound h₂ ht).trans hb)).trans_eq (by norm_num))
  refine ⟨hv.trans (by linarith), (hQ v).trans ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hv hB.le).trans (by dsimp only [C]; linarith)
  · have h := wave_odd hδ he h₁ ht hS hD
    rw [heq] at h
    rw [hz]
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hδ)
  · have h := wave_even t hδ he (fun i => (h₁ i).trans (min_le_left _ _)) hS hD
    rw [heq] at h
    refine even_comparison hB hQ v (wave (A + half.mat A) e t) ?_ ?_
    · unfold v
      rw [hz]
      exact h
    · exact (wave_central hf ht hs htr).trans (by linarith)

end QG.Scalar.Scattering.FastTensor
