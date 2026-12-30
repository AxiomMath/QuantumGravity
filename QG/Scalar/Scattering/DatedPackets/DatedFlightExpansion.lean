import QG.Scalar.Scattering.DatedPackets.DatedFlightOccupations
import QG.Scalar.Scattering.DatedPackets.DatedFlightCut
import QG.Scalar.Scattering.Clustering.FastConversionPhysical
import QG.Scalar.Scattering.Transport.FieldCutEnergy
import QG.Scalar.Scattering.Products.FieldGroupFlight

/-! Apply the ordered polynomial to the physical dated column. The
discarded energy tails and each rotation error retain unit price. -/

noncomputable section
open Finset Set

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical RadialDelay

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {M : Ends z}
    {n : ℕ} {j : Fin n → MarkKind}

set_option maxHeartbeats 800000 in
/-- The energy projection can be placed separately on each term before
rotation. Any finite approximation after rotation with the two indicated
supports can be passed through the same lower flight. -/
theorem DatedFlightColumns.expand (D : DatedFlightColumns z S T j)
    (hm : OrderedColumns S T M) (hF : x.F = S.fock c.hbar)
    {A : CollisionData} (R : RadialProduct.Data p A f) (ha : Assigned x f)
    (Z Q : Unitary x.H x.H) (hreg : f.regular = Z.trans Q) {E : ℝ} {N : ℕ}
    (hN : 2*n ≤ N) (hEdge : E < c.mass * R.M.B)
    (hfix : ∀ L ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
      ∀ v, boundedEnergy x E v → finiteCount x N v → L v = v)
    (t : ℝ) {u : Sector n} (hu : Ordered (cartesian c u))
    (b : ℕ → x.H.E) (hb : ∀ k ≤ n, boundedEnergy x E (b k) ∧ finiteCount x N (b k)) :
    let a := fun k => x.F.energy.P (Iic E) (D.C k t u)
    ‖datedEnergyColumn M (some j) t u - ∑ k ∈ range (n+1), datedLower R.low t (b k)‖ ≤
      ∑ k ∈ range (n+1), (‖D.C k t u - a k‖ + ‖x.F.free (-t) (Z (a k)) - b k‖) := by
  intro a
  have hlow : (∑ k ∈ range (n+1), D.C k t u) ∈ orderedLow S N :=
    Submodule.sum_mem _ fun k hk =>
      orderedLow_mono S (by have := mem_range.mp hk; omega) (D.low hu t k)
  have hsum : (∑ k ∈ range (n+1), a k) =
      x.F.energy.P (Iic E) (∑ k ∈ range (n+1), D.C k t u) := (map_sum _ _ _).symm
  have hcount : finiteCount x N (∑ k ∈ range (n+1), a k) := by
    rw [hsum]
    exact finiteCount_energyCut ((field_count_iff S hF).mp hlow) measurableSet_Iic
  have henergy : boundedEnergy x E (∑ k ∈ range (n+1), a k) := by
    rw [hsum, boundedEnergy, ← mul_apply_eq_comp,
      ← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, Set.inter_self]
  have hbE : boundedEnergy x E (∑ k ∈ range (n+1), b k) := by
    rw [boundedEnergy, map_sum]
    exact sum_congr rfl fun k hk => (hb k (Nat.le_of_lt_succ (mem_range.mp hk))).1
  have hbN : finiteCount x N (∑ k ∈ range (n+1), b k) := by
    rw [finiteCount, map_sum]
    exact sum_congr rfl fun k hk => (hb k (Nat.le_of_lt_succ (mem_range.mp hk))).2
  rw [← map_sum, sum_add_distrib]
  refine (datedFlight_cut M R ha Z Q hreg hEdge hfix j t u _ _ henergy hcount hbE hbN).trans ?_
  rw [D.sum_eq hm t hu, map_sum, map_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  exact add_le_add (norm_sum_le _ _) (norm_sum_le _ _)

end QG.Scalar.Scattering
