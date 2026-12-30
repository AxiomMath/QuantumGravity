import QG.Scalar.Measurements.Area.Synthesis.SlotJetBounds

/-! The lengths of the Gaussian coefficient lists are polynomial in the
finite centre dimension and the number of available pairs. -/

noncomputable section

namespace QG.Scalar.Measurements.Area.Synthesis.SlotJetData

theorem linearLabel_card (ι : Type) [Fintype ι] (k n : ℕ) :
    let d := Fintype.card ι
    Fintype.card (LinearLabel ι k n) =
      2*d + d^2 + 3*k*n + k*n*d + 2*(k*n)^2 + 4*k + 2 := by
  dsimp
  rw [← Fintype.card_congr (proxy_equiv% (LinearLabel ι k n))]
  simp only [Fintype.card_sum, Fintype.card_sigma, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin, Fintype.card_bool, Nat.cast_id]
  ring

theorem wickLabel_card (ι : Type) [Fintype ι] (k n : ℕ) :
    Fintype.card (WickLabel ι k n) = Fintype.card ι + k*n := by
  rw [← Fintype.card_congr (proxy_equiv% (WickLabel ι k n))]
  simp only [Fintype.card_sum, Fintype.card_sigma, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
  rfl

end QG.Scalar.Measurements.Area.Synthesis.SlotJetData
