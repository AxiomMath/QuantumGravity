import QG.Scalar.Measurements.Stations.Recovery.StationRetained
import QG.Scalar.Measurements.Stations.Writing.StationEquipmentLabs

/-! Compress a lifted laboratory observable to a unit stock column. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records InnerProductSpace
open private station_split_left_mul from QG.Scalar.Measurements.Stations.Recovery.StationCheckedProduct
open private stationEquipmentLab_commute from QG.Scalar.Measurements.Stations.Writing.StationEquipmentLabs

set_option autoImplicit false

variable {H K L I Y : Hilbert}

/-- A fresh-stock pull is the compression of the whole laboratory operator
to the stock column. The spectator on the outer split is arbitrary. -/
theorem stationTerminalStock_sandwich (S : Split H K L) (J : Split L I Y)
    (ρ : State K) (Φ : Pull H L) (hΦ : Fresh S ρ Φ)
    (z : K.E) (hz : ‖z‖ = 1) (hρ : ∀ B, ρ.read B = ev z B) (A : Op L) :
    let Q := J.left.pull (S.right.pull (outer z z))
    Q * J.left.pull A * Q = J.left.pull (S.left.pull (Φ A)) * Q := by
  dsimp only
  simp_rw [← station_split_left_mul]
  congr 1
  rw [stationFresh_stock_pull S ρ Φ hΦ z hz hρ, right_outer]
  ext v
  simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
  change (pairWith S z) ((pairWith S z).adjoint
      (A (S.pair ((pairWith S z).adjoint v) z))) =
    S.left.pull (isometry (stationStockInsert S z hz) A)
      (S.pair ((pairWith S z).adjoint v) z)
  rw [S.first]
  rfl

/-- Matrix entries between occupied stock columns are computed by the
original fresh pull. -/
theorem stationTerminalStock_entry (S : Split H K L) (J : Split L I Y)
    (ρ : State K) (Φ : Pull H L) (hΦ : Fresh S ρ Φ)
    (z : K.E) (hz : ‖z‖ = 1) (hρ : ∀ B, ρ.read B = ev z B)
    (A : Op L) (v w : Y.E)
    (hv : J.left.pull (S.right.pull (outer z z)) v = v)
    (hw : J.left.pull (S.right.pull (outer z z)) w = w) :
    ⟪v, J.left.pull A w⟫_ℂ = ⟪v, J.left.pull (S.left.pull (Φ A)) w⟫_ℂ := by
  let Q := J.left.pull (S.right.pull (outer z z))
  have hQ : Q.adjoint = Q := by
    simp only [Q, ← pullAdjoint, outer, adjoint_rankOne]
  calc
    _ = ⟪v, (Q * J.left.pull A * Q) w⟫_ℂ := by
      rw [mul_apply_eq_comp, hw, mul_apply_eq_comp,
        ← hQ, ContinuousLinearMap.adjoint_inner_right, hv]
    _ = _ := by
      rw [stationTerminalStock_sandwich S J ρ Φ hΦ z hz hρ,
        mul_apply_eq_comp, hw]

/-- A lifted laboratory operator commutes with any operator commuting with
both of the laboratory's factors. -/
theorem stationTerminalLab_commute (o : H.E) (ho : ‖o‖ = 1)
    (S : Split H K L) (J : Split L I Y)
    (A : Op L) (C : Op Y)
    (hField : ∀ B, Commute C (J.left.pull (S.left.pull B)))
    (hEquip : ∀ B, Commute C (J.left.pull (S.right.pull B))) :
    Commute (J.left.pull A) C :=
  stationEquipmentLab_commute o ho S J A hField hEquip

/-- Kraus pullback on one side of a split computes the entry on the lifted
Kraus columns. -/
theorem stationTerminalLab_krausEntry (J : Split H K L)
    (A B : Op H) (v w : L.E) :
    ⟪v, J.left.pull (oneKraus A B) w⟫_ℂ =
      ⟪J.left.pull A v, J.left.pull B (J.left.pull A w)⟫_ℂ := by
  change ⟪v, J.left.pull (A.adjoint * (B * A)) w⟫_ℂ = _
  rw [station_split_left_mul, station_split_left_mul,
    pullAdjoint, mul_apply_eq_comp, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right]

theorem stationTerminalLab_rotationEntry (J : Split H K L)
    (U : Unitary H H) (B : Op H) (v w : L.E) :
    ⟪v, J.left.pull (pullOp U B) w⟫_ℂ =
      ⟪J.left.pull (unitaryOp U) v, J.left.pull B (J.left.pull (unitaryOp U) w)⟫_ℂ := by
  have hAdj : (unitaryOp U).adjoint = unitaryOp U.symm := U.adjoint_eq_symm
  have hPull : pullOp U B = oneKraus (unitaryOp U) B := by
    simp only [pullOp, ← hAdj, mul_assoc]
    rfl
  rw [hPull, stationTerminalLab_krausEntry]

end QG.Scalar.Measurements.Stations
