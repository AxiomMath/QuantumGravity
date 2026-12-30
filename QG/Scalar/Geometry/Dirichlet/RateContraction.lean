import QG.Scalar.Geometry.Dirichlet.FlatRate
import QG.Scalar.Geometry.MassVariation.RateExpansionFirst
import QG.Scalar.Geometry.Dirichlet.PerturbContinuity

/-! Gradient-coordinate contraction and a uniform determinant margin. -/

noncomputable section
open Filter Matrix
open scoped Topology BoundedContinuousFunction
namespace QG.Scalar.Geometry
open QG.ScalarModel

set_option synthInstance.maxSize 2048

private theorem zeroRates_entry (i : RateIndex) : zeroRates.entry i = 0 := by
  rcases i with ⟨k, i, j⟩ | ⟨i, j⟩ | ⟨⟩ | i | i | ⟨i, j⟩ <;> rfl

private theorem ratesOfJet_entry_zero (i : RateIndex) : (ratesOfJet 0).entry i = 0 := by
  rcases i with ⟨k, i, j⟩ | ⟨i, j⟩ | ⟨⟩ | i | i | ⟨i, j⟩ <;>
    simp [DensityRates.entry, ratesOfJet]

private theorem ratesOfJet_entry_affine (a b : AuxiliaryJetSpace) (t : ℝ) (i : RateIndex) :
    (ratesOfJet (a + t • b)).entry i = (ratesOfJet a).entry i + t * (ratesOfJet b).entry i := by
  have h := congrArg (fun D => DensityRates.entry D i) (ratesOfJet_shiftBy (D := zeroRates) a b 1 t)
  simpa only [one_smul, DensityRates.entry_shiftBy, zeroRates_entry, zero_add, one_mul] using h

private def jetRateEntry (i : RateIndex) : AuxiliaryJetSpace →ₗ[ℝ] ℝ where
  toFun b := (ratesOfJet b).entry i
  map_add' a b := by simpa only [one_smul, one_mul] using ratesOfJet_entry_affine a b 1 i
  map_smul' t b := by simpa only [zero_add, ratesOfJet_entry_zero, RingHom.id_apply, smul_eq_mul]
    using ratesOfJet_entry_affine 0 b t i

private theorem ratesOfJet_entry_value (l : AuxiliarySlot) (i : RateIndex) :
    (ratesOfJet (unitJet (.inl l))).entry i = 0 := by
  rcases i with ⟨k, i, j⟩ | ⟨i, j⟩ | ⟨⟩ | i | i | ⟨i, j⟩ <;>
    simp [DensityRates.entry, ratesOfJet, unitJet]

private theorem jetRateEntry_expand (b : AuxiliaryJetSpace) (i : RateIndex) :
    (ratesOfJet b).entry i = ∑ l : AuxiliarySlot × Axis, b (.inr l) * rateGradientEntry l i := by
  have hb : b = ∑ l, b l • unitJet l := pi_single_expand b
  let F := jetRateEntry i
  calc
    (ratesOfJet b).entry i = F (∑ l, b l • unitJet l) := congrArg F hb
    _ = ∑ l, b l * F (unitJet l) := by simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by
      rw [Fintype.sum_sum_type]
      change (∑ l : AuxiliarySlot, b (.inl l) * (ratesOfJet (unitJet (.inl l))).entry i) +
        (∑ l : AuxiliarySlot × Axis, b (.inr l) * rateGradientEntry l i) = _
      simp only [ratesOfJet_entry_value, mul_zero, Finset.sum_const_zero, zero_add]

/-- The flat pairing uses only the gradient coordinates of the auxiliary jet. -/
theorem flatRateForm_expand (c : Constants) (D : DensityRates) (b : AuxiliaryJetSpace) :
    flatRateForm c D (ratesOfJet b) = ∑ l : AuxiliarySlot × Axis, ∑ i, ∑ j,
      rateEntry c flatValues i j * (rateGradientEntry l i * D.entry j +
        D.entry i * rateGradientEntry l j) * b (.inr l) := by
  have hswap (F : (AuxiliarySlot × Axis) → RateIndex → RateIndex → ℝ) :
      (∑ l, ∑ i, ∑ j, F l i j) = ∑ i, ∑ j, ∑ l, F l i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  unfold flatRateForm
  rw [densityRatePair_expand c flatValues D (ratesOfJet b),
    densityRatePair_expand c flatValues (ratesOfJet b) D]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [jetRateEntry_expand b i, jetRateEntry_expand b j]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

namespace Dirichlet
open QG.Geometry

/-- A single radius in the strong input norm keeps every spatial metric
determinant positive, including for arbitrary completed phase inputs. -/
theorem fieldValues_det_pos_small (c : Constants) :
    ∃ r > (0 : ℝ), ∀ p : FieldInput, ‖p‖ < r → ∀ x, 0 < (fieldValues c p x).metric.det := by
  let I : Axis → Axis → ℝ := fun i j => kr i j
  let d (A : Axis → Axis → ℝ) := (DensityValues.ofCoords (A, 0, 0)).metric.det
  have hI : (DensityValues.ofCoords (I, 0, 0)).metric = (1 : Mat3) := by
    ext i j
    simp [DensityValues.ofCoords, I, Matrix.one_apply, kr]
  have hd : Continuous d :=
    valueCoord_det_continuous.comp (continuous_id.prodMk continuous_const)
  have hdI : 0 < d I := by simp [d, hI]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const hd).mem_nhds hdI)
  let Q := scalarDerivativeBCF [] (by simp)
  let B (i j : Axis) := Q ∘L metricInput c i j
  let M := ∑ i : Axis, ∑ j : Axis, ‖B i j‖
  let C := 1 + M
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg (B i j)
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one hM
  refine ⟨δ / C, div_pos hδ hC, fun p hp x => ?_⟩
  have hb : C * ‖p‖ < δ := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hp
  have hentry (i j : Axis) : ‖scalarValue x (metricInput c i j p)‖ ≤ C * ‖p‖ := by
    have hnorm : ‖B i j‖ ≤ M :=
      (Finset.single_le_sum (fun j _ => norm_nonneg (B i j)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg (B i j))
          (Finset.mem_univ i))
    exact ((B i j p).norm_coe_le_norm x).trans
      ((B i j).le_of_opNorm_le (hnorm.trans (le_add_of_nonneg_left zero_le_one)) p)
  let A : Axis → Axis → ℝ := fun i j => (fieldValues c p x).metric i j
  have he : A - I =
      fun i j => scalarValue x (metricInput c i j p) := by
    funext i j
    change kr i j + scalarValue x (metricInput c i j p) - kr i j = _
    ring
  have hn : ‖A - I‖ ≤ C * ‖p‖ := by
    rw [he]
    have h₀ : 0 ≤ C * ‖p‖ := mul_nonneg hC.le (norm_nonneg _)
    exact (pi_norm_le_iff_of_nonneg h₀).mpr fun i => (pi_norm_le_iff_of_nonneg h₀).mpr (hentry i)
  have hm : A ∈ Metric.ball I δ := Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hn.trans_lt hb)
  exact hball hm

end Dirichlet
end QG.Scalar.Geometry
