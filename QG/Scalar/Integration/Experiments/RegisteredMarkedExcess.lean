import QG.Scalar.Integration.Experiments.RegisteredMarkedGrowth
import QG.Scalar.Integration.Propagation.RegisteredJointPowers

/-! The entire late word is the identity on excess count for the marked
installation. The head uses the active clock, the rows use the table
price and emission uses its independent opening price. -/

noncomputable section

open Set
namespace QG.Scalar.Integration.Marked.Opening

open ScalarModel ScalarModel.BH Witness Boson
open RegisteredEmission (PhysicalTuples AllDepths)

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N l : ℕ} {C₀ τ b K : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S N}
    {O : RegisteredReserveInputs (.marked T)} (L : Opening O) (H : L.Bounds)
    (P : PrincipalFactors c)

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

theorem count_budget (hb : 0 ≤ b)
    (hc : ∀ j v, (X).F.number.P (Iic (b * r j ^ l)) (O.Q j v) = O.Q j v)
    (tuples : PhysicalTuples X C₀ N L.generators.generators) (h : AllDepths C₀ K N) :
    FixesExcess (L.family H P) (max 5 l) := by
  obtain ⟨B₀, h6, hRow, he, hz⟩ := exists_excess_price C₀ O.band O.project hb hc
  have hm : 5 ≤ max 5 l := le_max_left _ _
  refine ⟨B₀, (by norm_num : (0 : ℝ) ≤ 6).trans h6, ?_⟩
  intro v hv
  have hQ := hz v hv
  obtain ⟨_, _, binding, occupied, emission, rotation⟩ := L.family_maps H P
  rw [binding, occupied, rotation, emission]
  exact ⟨hv.markedBinding T hm hRow h6,
    hv.reserveOccupied (QG.Scalar.Binding.OccupiedReserve.marked T) O.analyse O.budget O.heads O.actions O.covariance O.lateApart
      hm hRow h6 hQ,
    hv.clock h6 (L.clock P) hQ,
    hv.emission ((by decide : 4 ≤ 5).trans hm) h6 he L.generators tuples h⟩

end QG.Scalar.Integration.Marked.Opening
