import QG.Scalar.Measurements.Stations.Ward.StationModePairs
import QG.Scalar.Measurements.Stations.Rays.StationCutOperations

/-! The finite direct sum of real scalar and polar cut coordinates. -/

noncomputable section

open QG.ScalarModel.Null
open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

abbrev StationCutSlot (S : Finset ModeIndex) (P : Finset StationPolarIndex) :=
  ↥S ⊕ (↥P × Fin 2)

abbrev StationCutList (b : ℝ) (S : Finset ModeIndex) (P : Finset StationPolarIndex) :=
  PiLp 2 (fun _ : StationCutSlot S P => StationCutMode b)

variable {b : ℝ} {S : Finset ModeIndex} {P : Finset StationPolarIndex}

def stationCutJoin (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (Y : ModeIndex → StationCutMode b) (Z : StationPolarIndex → Fin 2 → StationCutMode b) :
    StationCutList b S P :=
  WithLp.toLp 2 (Sum.elim (fun j => Y j.val) (fun q => Z q.1.val q.2))

def StationCutList.form (Y T : StationCutList b S P) : ℝ :=
  ∑ i : StationCutSlot S P, (Y i).form (T i)

theorem StationCutList.continuous_form (b : ℝ) (S : Finset ModeIndex) (P : Finset StationPolarIndex) :
    Continuous (fun z : StationCutList b S P × StationCutList b S P => z.1.form z.2) := by
  unfold StationCutList.form
  apply continuous_finsetSum
  intro i _
  have hY : Continuous (fun z : StationCutList b S P × StationCutList b S P => z.1 i) :=
    (PiLp.continuous_apply 2 (fun _ : StationCutSlot S P => StationCutMode b) i).comp continuous_fst
  have hT : Continuous (fun z : StationCutList b S P × StationCutList b S P => z.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : StationCutSlot S P => StationCutMode b) i).comp continuous_snd
  exact (StationCutMode.continuous_form b).comp (hY.prodMk hT)

theorem stationCutJoin_norm (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (Y : ModeIndex → StationCutMode b) (Z : StationPolarIndex → Fin 2 → StationCutMode b) :
    ‖stationCutJoin S P Y Z‖^2 = (∑ j ∈ S, ‖Y j‖^2) + ∑ m ∈ P, ∑ i, ‖Z m i‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [stationCutJoin, PiLp.toLp_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type]
  rw [Finset.sum_coe_sort S (fun j => ‖Y j‖^2),
    Finset.sum_coe_sort P (fun m => ∑ i, ‖Z m i‖^2)]

theorem stationCutJoin_form (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (Y : ModeIndex → StationCutMode b) (Z : StationPolarIndex → Fin 2 → StationCutMode b)
    (T : ModeIndex → StationCutMode b) (W : StationPolarIndex → Fin 2 → StationCutMode b) :
    (stationCutJoin S P Y Z).form (stationCutJoin S P T W) =
      (∑ j ∈ S, (Y j).form (T j)) + ∑ m ∈ P, ∑ i, (Z m i).form (W m i) := by
  simp only [StationCutList.form, stationCutJoin, PiLp.toLp_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
  rw [Finset.sum_coe_sort S (fun j => (Y j).form (T j)),
    Finset.sum_coe_sort P (fun m => ∑ i, (Z m i).form (W m i))]

theorem stationCutJoin_bound (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (Y : ModeIndex → StationCutMode b) (Z : StationPolarIndex → Fin 2 → StationCutMode b)
    (F : ModeIndex → ℝ) (G : StationPolarIndex → Fin 2 → ℝ)
    (hF : ∀ j ∈ S, F j ≤ ‖Y j‖^2 ∧ ‖Y j‖^2 ≤ 5 * F j)
    (hG : ∀ m ∈ P, ∀ i, G m i ≤ ‖Z m i‖^2 ∧ ‖Z m i‖^2 ≤ 5 * G m i) :
    let E := (∑ j ∈ S, F j) + ∑ m ∈ P, ∑ i, G m i
    E ≤ ‖stationCutJoin S P Y Z‖^2 ∧ ‖stationCutJoin S P Y Z‖^2 ≤ 5 * E := by
  dsimp only
  rw [stationCutJoin_norm]
  constructor
  · exact add_le_add (Finset.sum_le_sum fun j hj => (hF j hj).1)
      (Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun i _ => (hG m hm i).1)
  · simp only [mul_add, Finset.mul_sum]
    exact add_le_add (Finset.sum_le_sum fun j hj => (hF j hj).2)
      (Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun i _ => (hG m hm i).2)

end QG.Scalar.Measurements.Stations
