import QG.Scalar.Laboratory.Communication.Probes.EntryPrice
import QG.Scalar.Laboratory.Communication.Controllers.TimePrice
import QG.Scalar.Laboratory.Communication.Controllers.SpatialCost
import QG.Scalar.Laboratory.Communication.Controllers.TensorCost

/-! The time pairs and the ordinary spatial pairs give the price of
the complete physical tensor, including every diagonal entry. -/

noncomputable section

open Filter MeasureTheory SchwartzMap
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Fields Canonical.AppliedStress

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {f : Factors x}
    (hf : Assigned x f) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b)
    (Y : fifth x → ℝ → Label → x.H.E) (V : Label → x.H.E)
    (T : ℝ → Label → Label → fifth x →ₗ[ℂ] x.H.E)
    (hVc : Continuous V)
    (hY : ∀ v s z, Graph (x.D.field z).operator (offset x s v.val) (Y v s z))
    (hV : ∀ z, Graph (x.D.field z).operator x.o (V z))
    (hTc : ∀ v, Continuous (fun p : ℝ × Label × Label => T p.1 p.2.1 p.2.2 v))
    (hPair : ∀ s z w (v u : fifth x), ⟪v.val, T s z w u⟫_ℂ = ⟪Y v s z, Y u s w⟫_ℂ)

include hf hx hY hV hPair

/-- Take the maximum of the two sets of prices before taking the trace.
The large-width price is independent of width, frame and centre. -/
theorem entryPrice_of_timePrice (R : Smoothing) (prices : TimePrice V T hVc hTc R) :
    EntryPrice V T hVc hTc id R := by
  obtain ⟨B,M,K,hB,hM,hK,ht⟩ := prices
  let D := max B |32 * labSplitOrdinaryJointPrice c R 1|
  let U := fun ρ => max (M ρ) |32 * labSplitOrdinaryJointPrice c R ρ|
  let W := fun ρ => max (K ρ) |labSplitOrdinaryEnergyPrice c R ρ|
  have hD : 0 ≤ D := hB.trans (le_max_left _ _)
  have hU (ρ : ℝ) (hρ : 0 < ρ) : 0 ≤ U ρ := (hM ρ hρ).trans (le_max_left _ _)
  have hW (ρ : ℝ) (hρ : 0 < ρ) : 0 ≤ W ρ := (hK ρ hρ).trans (le_max_left _ _)
  refine ⟨8 * D, fun ρ => 8 * U ρ, fun ρ => 8 * W ρ, mul_nonneg (by norm_num) hD,
    fun ρ hρ => mul_nonneg (by norm_num) (hU ρ hρ),
    fun ρ hρ => mul_nonneg (by norm_num) (hW ρ hρ), ?_⟩
  intro p r ij
  let A := fun n => labSplitPairCut V T hVc hTc R p.positive p.posDef n r
  have time (i : Index) : CutPrice (x := x) p.ρ D (U p.ρ) (W p.ρ) (fun n => A n 0 i) :=
    (ht p r i).increase hB (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
  have pair (i j : Index) : CutPrice (x := x) p.ρ D (U p.ρ) (W p.ρ) (fun n => A n i j) := by
    cases i using Fin.cases with
    | zero => exact time j
    | succ k =>
      cases j using Fin.cases with
      | zero =>
        have swap : (fun n => A n k.succ 0) = fun n => A n 0 k.succ :=
          funext fun n => pair_swap V T hVc hTc R p n r _ _
        rw [swap]
        exact time k.succ
      | succ l =>
        exact (spatial_cost hf a S b hx Y V T hVc hY hV hTc hPair R p r k l).increase
          (abs_nonneg _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
  simp only [id_eq, labSplitCut_eq_pairCut_tensor]
  exact tensor_cost hD (hU p.ρ p.positive) (hW p.ρ p.positive) A pair ij.1 ij.2

end QG.Scalar.Measurements.Laboratory
