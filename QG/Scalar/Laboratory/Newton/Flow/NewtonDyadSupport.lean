import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedSum
import QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorMass

/-! A common finite support for the physical signed scalar. -/

noncomputable section

open Filter

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- One finite list contains every near dyad up to the energy ceiling.
For energies within a factor of two of the reference, the mass profile
vanishes outside the reference near list, so both finite sums agree. -/
theorem newton_dyad_support {L B : ℝ} (hL : 0 < L) (_hB : 0 < B) :
    ∃ I : Finset ℕ,
      (∀ {e : ℝ}, 0 < e → e ≤ B → ∀ {i : ℕ},
        (L * e / 4 ≤ c.mass * a * scale i ∧ c.mass * a * scale i ≤ 4 * (L * e)) → i ∈ I) ∧
      ∀ (f : Amp),
        let e := normAmp (toEnergy c f) ^ 2
        0 < e → e ≤ B → ∀ {J : Finset ℕ},
          (∀ i, i ∈ J ↔ L * e / 4 ≤ c.mass * a * scale i ∧
            c.mass * a * scale i ≤ 4 * (L * e)) →
          J ⊆ I ∧ ∀ g : Amp, e / 2 ≤ normAmp (toEnergy c g) ^ 2 →
            normAmp (toEnergy c g) ^ 2 ≤ 2 * e →
            (∀ i ∉ J, newtonSignedValue d P g L i = 0) ∧
              (∑ i ∈ I, newtonSignedValue d P g L i) = ∑ i ∈ J, newtonSignedValue d P g L i := by
  have hMassPos : 0 < c.mass * a := mul_pos
    (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) A.a_pos
  have hTop : Tendsto scale atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hTop.eventually_gt_atTop (4 * (L * B) / (c.mass * a)))
  have hNear {e : ℝ} (he : e ≤ B) {i : ℕ}
      (hi : c.mass * a * scale i ≤ 4 * (L * e)) : i ∈ Finset.range n := by
    have hScale : scale i ≤ 4 * (L * B) / (c.mass * a) := by
      rw [le_div_iff₀ hMassPos, mul_comm (scale i)]
      exact hi.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hL.le) (by norm_num))
    exact Finset.mem_range.mpr (lt_of_not_ge fun hi' => (hn i hi').not_ge hScale)
  refine ⟨Finset.range n, ?_, ?_⟩
  · intro e _ he i hi
    exact hNear he hi.2
  intro f e _ he J hJ
  have hSubset : J ⊆ Finset.range n := by
    intro i hi
    exact hNear he ((hJ i).mp hi).2
  refine ⟨hSubset, ?_⟩
  intro g hLow hHigh
  have hZero (i : ℕ) (hi : i ∉ J) : newtonSignedValue d P g L i = 0 := by
    have hMass : movingOrderedWaitTaylorMassProfile c a
        (L / scale i * normAmp (toEnergy c g) ^ 2) = 0 := by
      by_contra hActive
      obtain ⟨hlo, hhi⟩ := movingOrderedWaitTaylorMassProfile_support c A.a_pos hActive
      have hScale : 0 < scale i := by unfold scale; positivity
      have hDyad := mul_pos hMassPos hScale
      change (5 / 8 : ℝ) * (c.mass * a) < L / scale i * normAmp (toEnergy c g) ^ 2 at hlo
      change L / scale i * normAmp (toEnergy c g) ^ 2 < (7 / 4 : ℝ) * (c.mass * a) at hhi
      rw [div_mul_eq_mul_div L (scale i) (normAmp (toEnergy c g) ^ 2)] at hlo hhi
      have hlo' := (lt_div_iff₀ hScale).mp hlo
      have hhi' := (div_lt_iff₀ hScale).mp hhi
      have hLow' := mul_le_mul_of_nonneg_left hLow hL.le
      have hHigh' := mul_le_mul_of_nonneg_left hHigh hL.le
      apply hi ((hJ i).mpr ⟨?_, ?_⟩)
      · linarith only [hhi', hLow', hDyad]
      · linarith only [hlo', hHigh', hDyad]
    rw [newtonSignedValue, newtonDyadValue]
    split
    · simp only [newtonGramTerm, newtonGramValue, hMass, zero_mul,
        zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    · rfl
  refine ⟨hZero, (Finset.sum_subset hSubset ?_).symm⟩
  intro i _ hi
  exact hZero i hi

end QG.Scalar.Laboratory
