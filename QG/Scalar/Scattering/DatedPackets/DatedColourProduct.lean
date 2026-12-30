import QG.Scalar.Scattering.DatedPackets.DatedColourTerm
import QG.Scalar.Scattering.DatedPackets.DatedRotation

/-! The marked polynomial uses the chronological colour product. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ContDiff

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition Spectral

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {G : Spectrum x.H}

/-- Leave part of an arbitrary positive exponent loss for a second
estimate on the output of the first. -/
theorem datedScale_pair {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ 0 < 1-η ∧ ∀ L : ℝ, 1 ≤ L →
      1 / L ^ (1-η) = L ^ (-1+η) ∧ L ^ (-1+η) ≤ L ^ (-1+ε) ∧
      (L ^ (1-η)) ^ (-1+η) ≤ L ^ (-1+ε) := by
  let η := min (ε/2) (1/2)
  have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hη₁ : η ≤ 1/2 := min_le_right _ _
  have hη₂ : η ≤ ε/2 := min_le_left _ _
  refine ⟨η,hη,by linarith,fun L hL => ?_⟩
  have hpos := zero_le_one.trans hL
  refine ⟨?_,Real.rpow_le_rpow_of_exponent_le hL (by linarith),?_⟩
  · rw [one_div, ← Real.rpow_neg hpos, show -(1-η) = -1+η by ring]
  · rw [← Real.rpow_mul hpos]
    apply Real.rpow_le_rpow_of_exponent_le hL
    nlinarith [sq_nonneg η]

def datedColourPair {H : Hilbert} (c : Constants) (G : Fin 2 → Spectrum H)
    (i j : ℕ) (v : H.E) : H.E :=
  datedColourTerm c (G 1) j (datedColourTerm c (G 0) i v)

/-- The two colours are truncated at total degree d. -/
def datedColourSum {H : Hilbert} (c : Constants) (G : Fin 2 → Spectrum H)
    (d : ℕ) (v : H.E) : H.E :=
  ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d-i+1), datedColourPair c G i j v

theorem datedColourSum_zero {H : Hilbert} (c : Constants) (G : Fin 2 → Spectrum H)
    (v : H.E) : datedColourSum c G 0 v = v := by
  simp [datedColourSum, datedColourPair, datedColourTerm_zero]

theorem datedColourSum_one {H : Hilbert} (c : Constants) (G : Fin 2 → Spectrum H)
    (v : H.E) :
    datedColourSum c G 1 v = v + (-Complex.I / (c.hbar : ℂ)) •
      (datedColourApply (G 0) v + datedColourApply (G 1) v) := by
  simp [datedColourSum, datedColourPair, Finset.sum_range_succ, datedColourTerm_zero,
    datedColourTerm_one, smul_add]
  abel

end QG.Scalar.Scattering
