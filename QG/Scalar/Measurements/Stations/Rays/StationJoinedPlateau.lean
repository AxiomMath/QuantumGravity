import QG.Scalar.Measurements.Stations.Rays.StationCutConstantRim
import QG.Scalar.Measurements.Stations.Rays.StationCutProduct
import QG.Scalar.Measurements.Stations.Rays.StationCutCollar

/-! Smooth cut pairs that agree on their rim plateaux are dense in the joined cut space. -/

noncomputable section

open Set QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def StationJoinedPlateau {b : ℝ} {hb : 0 < b} {a : Bool}
    {S : Finset ModeIndex} {P : Finset StationPolarIndex}
    (z : StationCutJoined hb a S P) : Prop :=
  ∀ i, StationCutPlateau b (order a (stationCutIndex i)) (z.val.1.val i) ∧
    StationCutPlateau 1 (order false (stationCutIndex i)) (z.val.2.val i)

private theorem stationCutInsidePlateau {b : ℝ} (hb : 0 < b) (a : Bool)
    {S : Finset ModeIndex} {P : Finset StationPolarIndex}
    (X : StationCutInside hb a S P) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : StationCutInside hb a S P,
      (∀ i, stationCutRim b (Y.val i) = stationCutRim b (X.val i) ∧
        StationCutPlateau b (order a (stationCutIndex i)) (Y.val i)) ∧ dist X Y < ε := by
  classical
  let N : ℝ := Fintype.card (StationCutSlot S P)
  let δ := ε / (N + 1)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hN₁ : 0 < N + 1 := add_pos_of_nonneg_of_pos hN zero_lt_one
  have hδ : 0 < δ := div_pos hε hN₁
  have hδε : (N + 1) * δ = ε := mul_div_cancel₀ ε hN₁.ne'
  have hδle : δ ≤ ε :=
    (div_le_iff₀ hN₁).2 (le_mul_of_one_le_right hε.le (by linarith))
  have hMem := (stationCutProduct_mem hb a X.val).1 X.property
  choose y hy hRim hPlateau hNear using
    fun i => stationCutPlateau_dense hb (order a (stationCutIndex i)) (hMem i) hδ
  let V : StationCutList b S P := WithLp.toLp 2 y
  let Y : StationCutInside hb a S P := ⟨V, (stationCutProduct_mem hb a V).2 hy⟩
  refine ⟨Y, fun i => ⟨hRim i, hPlateau i⟩, ?_⟩
  change dist X.val V < ε
  apply (sq_lt_sq₀ dist_nonneg hε.le).mp
  calc
    dist X.val V ^ 2 = ∑ i, dist (X.val i) (V i) ^ 2 := PiLp.dist_sq_eq_of_L2 _ _
    _ ≤ ∑ _ : StationCutSlot S P, δ ^ 2 :=
      Finset.sum_le_sum fun i _ => (sq_le_sq₀ dist_nonneg hδ.le).2 (hNear i).le
    _ = N * δ ^ 2 := by simp only [N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ < (N + 1) * δ ^ 2 :=
      mul_lt_mul_of_pos_right (lt_add_of_pos_right N zero_lt_one) (pow_pos hδ 2)
    _ = ε * δ := by rw [pow_two, ← mul_assoc, hδε]
    _ ≤ ε ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hδle hε.le

theorem stationJoinedPlateau_dense {b : ℝ} (hb : 0 < b) (a : Bool)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex) :
    Dense {z : StationCutJoined hb a S P | StationJoinedPlateau z} := by
  intro z
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨Y, hY, hNearY⟩ := stationCutInsidePlateau hb a z.val.1 hε
  obtain ⟨Z, hZ, hNearZ⟩ := stationCutInsidePlateau zero_lt_one false z.val.2 hε
  have hMatch := (stationCutCollar_mem hb a z.val).1 z.property
  have hJoined : (Y, Z) ∈ stationCutCollar hb a S P :=
    (stationCutCollar_mem hb a (Y, Z)).2 fun i =>
      (hY i).1.trans ((hMatch i).trans (hZ i).1.symm)
  let w : StationCutJoined hb a S P := ⟨(Y, Z), hJoined⟩
  have hw : StationJoinedPlateau w := fun i => ⟨(hY i).2, (hZ i).2⟩
  refine ⟨w, hw, ?_⟩
  change dist z.val (Y, Z) < ε
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨hNearY, hNearZ⟩

end QG.Scalar.Measurements.Stations
