import QG.Scalar.Integration.Propagation.RegisteredQuietTail

/-! The norm tail at the fitted Newton energy cutoff. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false

/-- An order-320 graph of size at most `L^(1/4)` controls the tail above the
fitted cutoff. The complementary projection transfers the estimate to a nearby vector. -/
theorem newton_colour_fitted_tail {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {p L A : ℝ} (hp : 320 ≤ p) (hL : 1 ≤ L) (hA : A ≤ L^(1/4 : ℝ))
    {v : H.E} (hv : E.graphBound p v A) (u : H.E) :
    let P := E.P (Iic (L^(1/256 : ℝ)))
    ‖u - P u‖ ≤ ‖u - v‖ + L⁻¹ := by
  intro P
  let t := L^(1/256 : ℝ)
  have hLPos := zero_lt_one.trans_le hL
  have ht : 0 < t := Real.rpow_pos_of_pos hLPos _
  have hlo : MeasurableSet (Iic t) := measurableSet_Iic
  have hhi : MeasurableSet (Ioi t) := measurableSet_Ioi
  let ev := (fromSpectral E).toEvents
  have hInd : ind (Iic t) + ind (Ioi t) = (1 : ℝ → ℂ) := by
    rw [← compl_Iic]
    exact (Iic t).indicator_self_add_compl _
  have hDiff (w : H.E) : w - P w = E.P (Ioi t) w := by
    have hSum := graphAdd (indBB hlo).1 (indBB hhi).1
      (graphBounded E (indBB hlo) w) (graphBounded E (indBB hhi) w)
    rw [hInd, boundedInd E hlo, boundedInd E hhi] at hSum
    exact sub_eq_iff_eq_add.mpr ((graphUnique (graphOne E w) hSum).trans (add_comm _ _))
  have hNested : E.P (Ioi t) v = E.P (Ioi t) (E.P (Ici t) v) := by
    have h := E.inter (Ioi t) (Ici t) hhi measurableSet_Ici
    rw [inter_eq_left.mpr Ioi_subset_Ici_self] at h
    exact DFunLike.congr_fun h v
  obtain ⟨w, hw, hwNorm⟩ := hv
  obtain ⟨z, hz, hzNorm⟩ := powerMono hE hp hw
  have hz' : Graph (E.power ((320 : ℕ) : ℝ)) v z := by
    simpa only [Nat.cast_ofNat] using hz
  have hTail : ‖E.P (Ioi t) v‖ ≤ L⁻¹ := calc
    _ ≤ ‖E.P (Ici t) v‖ := by rw [hNested]; exact ev.contract hhi _
    _ ≤ (t^320)⁻¹ * ‖z‖ := QG.Scalar.Integration.RegisteredQuiet.ordinary_tail E (m := 320) ht hz'
    _ ≤ (t^320)⁻¹ * L^(1/4 : ℝ) :=
      mul_le_mul_of_nonneg_left (hzNorm.trans (hwNorm.trans hA)) (by positivity)
    _ = L⁻¹ := by
      dsimp only [t]
      rw [← Real.rpow_mul_natCast hLPos.le, ← Real.rpow_neg hLPos.le, ← Real.rpow_add hLPos,
        show -((1/256 : ℝ) * ((320 : ℕ) : ℝ)) + 1/4 = -1 by norm_num, Real.rpow_neg_one]
  calc
    ‖u - P u‖ = ‖E.P (Ioi t) (u - v) + E.P (Ioi t) v‖ := by
      rw [hDiff u, map_sub, sub_add_cancel]
    _ ≤ ‖E.P (Ioi t) (u - v)‖ + ‖E.P (Ioi t) v‖ := norm_add_le _ _
    _ ≤ ‖u - v‖ + L⁻¹ := add_le_add (ev.contract hhi _) hTail

end QG.Scalar.Laboratory
