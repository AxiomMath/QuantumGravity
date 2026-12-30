import QG.ScalarModel.WordArray

/-! Recombination of broad limits and splitting finite operator sums at two cuts. -/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel

set_option autoImplicit false

theorem broad_limit_pair {H : Hilbert} (S U : Unitary H H) (A B T R : ℕ → H.E)
    {z w a b : H.E} (hz : Tendsto T atTop (𝓝 z)) (hw : Tendsto R atTop (𝓝 w))
    (ha : Tendsto (fun k => A k - T k) atTop (𝓝 a))
    (hb : Tendsto (fun k => B k - R k) atTop (𝓝 b))
    (F p : H.E) {ε η δ : ℝ} (h₁ : ‖(z - U (S.symm w)) - F‖ ≤ ε)
    (h₂ : ‖F - U p‖ ≤ η) (h₃ : ‖a - U (S.symm b)‖ ≤ δ) :
    ∃ x y : H.E, Tendsto A atTop (𝓝 x) ∧ Tendsto B atTop (𝓝 y) ∧
      ‖x - U (S.symm y) - U p‖ ≤ ε + η + δ := by
  have hA : Tendsto A atTop (𝓝 (z + a)) :=
    (hz.add ha).congr fun k => by rw [add_comm, sub_add_cancel]
  have hB : Tendsto B atTop (𝓝 (w + b)) :=
    (hw.add hb).congr fun k => by rw [add_comm, sub_add_cancel]
  refine ⟨z + a, w + b, hA, hB, ?_⟩
  have hRecombine : z + a - U (S.symm (w + b)) - U p =
      ((z - U (S.symm w) - F) + (F - U p)) + (a - U (S.symm b)) := by
    simp only [map_add]
    abel
  rw [hRecombine]
  have hFirst : ‖(z - U (S.symm w) - F) + (F - U p)‖ ≤ ε + η :=
    (norm_add_le _ _).trans (add_le_add h₁ h₂)
  exact (norm_add_le _ _).trans (add_le_add hFirst h₃)

theorem broad_cut_sum {H : Hilbert} (A : ℕ → Op H) (s : ℕ → ℝ) (l u : ℝ)
    (I : Finset ℕ) :
    let K := I.filter fun i => s i < u
    let J := K.filter fun i => s i < l
    let M := K.filter fun i => l ≤ s i
    let N := I.filter fun i => u ≤ s i
    (∑ i ∈ I, A i) = (∑ i ∈ K, A i) + (∑ i ∈ N, A i) ∧
      (∑ i ∈ K, A i) = (∑ i ∈ J, A i) + (∑ i ∈ M, A i) := by
  intro K J M N
  constructor
  · simpa only [K, N, not_lt] using
      (Finset.sum_filter_add_sum_filter_not I (fun i => s i < u) A).symm
  · simpa only [J, M, not_lt] using
      (Finset.sum_filter_add_sum_filter_not K (fun i => s i < l) A).symm

end QG.Scalar.Dynamics.Radiation
