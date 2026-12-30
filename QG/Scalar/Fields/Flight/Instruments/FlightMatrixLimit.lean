import QG.Scalar.Fields.Flight.Instruments.FlightMoveMatrix

/-! Reached columns for bounded local matrices on moving frames. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition Witness Boson
open Canonical.StationFlags QG.Scalar.Measurements.Stations
open Scattering (tendsto_apply_of_uniform_bound)
open private stationPull_apply from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {Y : Hilbert}

private theorem flight_comm_norm (U : Unitary Y Y) (A : Op Y) (v : Y.E) :
    ‖U (A v) - A (U v)‖ = ‖pullOp U A v - A v‖ := by
  rw [← U.norm_map (pullOp U A v - A v),map_sub,stationPull_apply,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]

/-- On the ordinary reached vector and its image it suffices to know
norm convergence. Only the axes need to be tested physically. -/
theorem flight_matrix_limit {c : Constants} {x : Realized c}
    {K : Hilbert} (J : Split x.H K Y) {ι : Type} [Fintype ι]
    (f : AxisIndex ι → Amp) (g : ℕ → AxisIndex ι → Amp)
    (hf : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    (hg : ∀ n, Shift (fun i => g n (i,false)) (fun i => g n (i,true)))
    (hd : ∀ j, Tendsto (fun n => normAmp (g n j - f j)) atTop (𝓝 0))
    (U : ℕ → Unitary Y Y)
    (he : ∀ n X, Commute (unitaryOp (U n)) (J.right.pull X))
    (hw : ∀ j (t : ℝ) v,
      let W := fun n => J.left.pull (unitaryOp (x.F.D (t • g n j)))
      Tendsto (fun n => ‖pullOp (U n) (W n) v - W n v‖) atTop (𝓝 0))
    {A : ℕ → Op Y} (ha : ∀ n, StationMatrixOn J (g n) (A n))
    {B : ℝ} (hb : ∀ n, ‖A n‖ ≤ B)
    {v : ℕ → Y.E} {u w : Y.E} (hv : Tendsto v atTop (𝓝 u))
    (hi : Tendsto (fun n => A n (v n)) atTop (𝓝 w)) :
    Tendsto (fun n => ‖pullOp (U n) (A n) (v n) - A n (v n)‖) atTop (𝓝 0) := by
  have hLines (j : AxisIndex ι) (t : ℝ) (a : Y.E) :
      let W := fun n => J.left.pull (unitaryOp (x.F.D (t • g n j)))
      Tendsto (fun n => U n (W n a) - W n (U n a)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr ((hw j t a).congr fun n =>
      (flight_comm_norm (U n) _ a).symm)
  obtain ⟨V,hV,hC,hClose⟩ := flight_move_matrix J f g hf hg hd
    (fun n => unitaryOp (U n)) (fun n => stationUnitaryNorm _) he hLines
  let D := fun n => unitaryOp (U n) - V n
  have hD (n : ℕ) : ‖D n‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (stationUnitaryNorm _) (hV n)).trans (by norm_num))
  have h₀ := tendsto_apply_of_uniform_bound hD hv (hClose u)
  have h₁ := tendsto_apply_of_uniform_bound hD hi (hClose w)
  have h₂ := tendsto_apply_of_uniform_bound hb h₀
    (show Tendsto (fun n => A n 0) atTop (𝓝 0) by simp)
  have h := h₁.sub h₂
  rw [sub_zero] at h
  refine (tendsto_zero_iff_norm_tendsto_zero.mp h).congr' ?_
  filter_upwards [hC] with n hn
  rw [← flight_comm_norm]
  have heq : V n (A n (v n)) = A n (V n (v n)) := DFunLike.congr_fun (hn _ (ha n)).eq (v n)
  change ‖U n (A n (v n)) - V n (A n (v n)) - A n (U n (v n) - V n (v n))‖ = _
  rw [map_sub,heq]
  congr 1
  abel

end QG.Scalar.Fields
