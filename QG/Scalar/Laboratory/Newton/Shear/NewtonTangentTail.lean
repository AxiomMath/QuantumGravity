import QG.Scalar.Integration.Propagation.RegisteredQuietTail
import QG.Spectral.Core

/-! The free upper cutoff preserves the power graph and controls its discarded norm. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Recognition QG.Spectral Set

set_option autoImplicit false

/-- An order-16 graph of size at most L pays an inverse-linear norm tail
above the cutoff L to the one-eighth power. -/
theorem newton_tangent_tail {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {p L A : ℝ} (hp : 16 ≤ p) (hL : 0 < L) (hA : A ≤ L)
    {v : H.E} (hv : E.graphBound p v A) :
    let P := E.P (Iic (L^(1/8:ℝ)))
    P (P v) = P v ∧ E.graphBound p (P v) A ∧ ‖v - P v‖ ≤ L⁻¹ := by
  let t := L^(1/8:ℝ)
  let P := E.P (Iic t)
  change P (P v) = P v ∧ E.graphBound p (P v) A ∧ ‖v - P v‖ ≤ L⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos hL _
  have hlo : MeasurableSet (Iic t) := measurableSet_Iic
  have hhi : MeasurableSet (Ioi t) := measurableSet_Ioi
  let ev := (fromSpectral E).toEvents
  obtain ⟨w, hw, hwNorm⟩ := hv
  refine ⟨?_, ⟨P w, projectionGraph hlo (powerMeas p) hw, (ev.contract hlo w).trans hwNorm⟩, ?_⟩
  · have h := E.inter (Iic t) (Iic t) hlo hlo
    rw [inter_self] at h
    exact (DFunLike.congr_fun h v).symm
  obtain ⟨z, hz, hzNorm⟩ := powerMono hE hp hw
  have hz' : Graph (E.power ((16 : ℕ) : ℝ)) v z := by
    simpa only [Nat.cast_ofNat] using hz
  have hTail := QG.Scalar.Integration.RegisteredQuiet.ordinary_tail E (m := 16) ht hz'
  have hDiff : v - P v = E.P (Ioi t) v := by
    have hInd : ind (Iic t) + ind (Ioi t) = (1 : ℝ → ℂ) := by
      funext e
      by_cases he : e ≤ t
      · simp [ind, he, not_lt_of_ge he]
      · simp [ind, he, lt_of_not_ge he]
    have hSum := graphAdd (indBB hlo).1 (indBB hhi).1
      (graphBounded E (indBB hlo) v) (graphBounded E (indBB hhi) v)
    rw [hInd, boundedInd E hlo, boundedInd E hhi] at hSum
    exact sub_eq_iff_eq_add.mpr ((graphUnique (graphOne E v) hSum).trans (add_comm _ _))
  have hNested : E.P (Ioi t) v = E.P (Ioi t) (E.P (Ici t) v) := by
    have h := E.inter (Ioi t) (Ici t) hhi measurableSet_Ici
    rw [inter_eq_left.mpr Ioi_subset_Ici_self] at h
    exact DFunLike.congr_fun h v
  have htPow : t^16 = L^2 := by
    unfold t
    rw [← Real.rpow_mul_natCast hL.le, show (1/8 : ℝ) * ((16 : ℕ) : ℝ) = 2 by norm_num,
      Real.rpow_two]
  calc
    ‖v - P v‖ = ‖E.P (Ioi t) (E.P (Ici t) v)‖ := by rw [hDiff, hNested]
    _ ≤ ‖E.P (Ici t) v‖ := ev.contract hhi _
    _ ≤ (t^16)⁻¹ * ‖z‖ := hTail
    _ ≤ (t^16)⁻¹ * L :=
      mul_le_mul_of_nonneg_left (hzNorm.trans (hwNorm.trans hA)) (by positivity)
    _ = L⁻¹ := by rw [htPow]; field_simp [hL.ne']

end QG.Scalar.Laboratory
