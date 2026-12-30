import QG.Scalar.Scattering.DatedPackets.DatedFlightCost
import QG.Scalar.Scattering.DatedPackets.DatedFlightSupport
import QG.Scalar.Scattering.DatedPackets.DatedColourTerm

/-! Joint low energy and norm estimates on the exact marked polynomial. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {A : Shear c}
    {n : ℕ} {j : Fin n → MarkKind}

open Finset

/-- The same threshold and price suffice for the whole polynomial.
In particular each energy clip in the first replacement is now exact. -/
theorem DatedFlightColumns.bounds (D : DatedFlightColumns z S T j)
    (hT : OrderedVertex S A T) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ i ≤ n, ∀ t u, Ordered (cartesian c u) →
      (∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ b, ‖q b‖ ≤ 1/L) →
        DatedDegree S n i (D.C i t u) ∧
        boundedEnergy x (c.hbar * L ^ (-1+ε)) (D.C i t u) ∧
        ‖D.C i t u‖ ≤ (L ^ (-1+ε))^i * (K * normSector (cartesian c u)) := by
  choose K hK hcost using fun i => D.cost hT B hF i hε
  let J := range (n+1)
  refine ⟨∑ i ∈ J, K i,sum_nonneg (fun i _ => hK i),?_⟩
  filter_upwards [D.support hT hF (half_pos hε),
    (eventually_all_finset J).mpr (fun i _ => hcost i),
    (tendsto_rpow_atTop (half_pos hε)).eventually_ge_atTop ((n : ℝ)+n),
    eventually_gt_atTop (0 : ℝ)] with L hs hc hR hL i hi t u hu hb
  have hi' : i ∈ J := mem_range.mpr (Nat.lt_succ_of_le hi)
  refine ⟨D.count hu t i,boundedEnergy_mono ?_ (hs i t u hu hb),(hc i hi' t u hu hb).trans ?_⟩
  · have hcap : ((n+i : ℕ) : ℝ) ≤ L ^ (ε/2) := by
      rw [Nat.cast_add]
      exact (add_le_add_right (Nat.cast_le.mpr hi) _).trans hR
    calc
      _ ≤ L ^ (ε/2) * (c.hbar * L ^ (-1+ε/2)) :=
        mul_le_mul_of_nonneg_right hcap (by positivity [c.quantum])
      _ = c.hbar * L ^ (-1+ε) := by
        rw [mul_left_comm, ← Real.rpow_add hL, show ε/2 + (-1+ε/2) = -1+ε by ring]
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (single_le_sum (f := K) (fun d _ => hK d) hi') (Real.sqrt_nonneg _)) (by positivity)

end QG.Scalar.Scattering
