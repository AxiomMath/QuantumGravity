import QG.Scalar.Laboratory.Communication.Probes.FlatPairs
import QG.Scalar.Laboratory.Communication.Probes.PriceSum
import QG.Scalar.Laboratory.Communication.Controllers.FramePrice
import QG.Scalar.Laboratory.Communication.Probes.ProfilePair

/-! The physical split estimates at all positive frames of a compared
history follow from four scalar pairs in the identity frame. -/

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
    (hd : Dense (fifth x : Set x.H.E))

/-- The four averaged time pairs in the flat frame, before the trace.
The common price B for large widths includes the logarithmic loss. -/
def FlatTimePrice (R : Smoothing) : Prop :=
  ∃ (B : ℝ) (M K : ℝ → ℝ), 0 ≤ B ∧ (∀ ρ, 0 < ρ → 0 ≤ M ρ) ∧
    (∀ ρ, 0 < ρ → 0 ≤ K ρ) ∧ ∀ (ρ : ℝ) (hρ : 0 < ρ) r j,
      CutPrice (x := x) ρ B (M ρ) (K ρ)
        (fun n => labSplitPairCut V T hVc hTc R hρ
          (Matrix.PosDef.one : (1 : Mat3).PosDef) n r 0 j)

include hf hx hY hV hPair hd

/-- Price every entry at the measured frame by the same four flat
rows and the ordinary spatial estimates at that frame. -/
theorem entryPrice_of_flat (R : Smoothing) (ht : FlatTimePrice V T hVc hTc R) :
    EntryPrice V T hVc hTc id R := by
  apply entryPrice_of_timePrice hf a S b hx Y V T hVc hY hV hTc hPair R
  obtain ⟨D,hD,coeff⟩ := flat_pairs V T hVc hTc
    (profile_pair_linear hf a S b hx Y V T hY hV hPair hd)
  obtain ⟨B,M,K,hB,hM,hK,htime⟩ := ht
  have hD₀ := zero_le_one.trans hD
  refine ⟨D*B, fun ρ => D*M ρ, fun ρ => D*K ρ, mul_nonneg hD₀ hB,
    fun ρ hρ => mul_nonneg hD₀ (hM ρ hρ), fun ρ hρ => mul_nonneg hD₀ (hK ρ hρ), ?_⟩
  intro p r j
  obtain ⟨a,ha,hcut⟩ := coeff p j
  rw [funext (hcut R r)]
  exact price_sum hB (hM p.ρ p.positive) (hK p.ρ p.positive) hD a ha
    (fun n => labSplitPairCut V T hVc hTc R p.positive
      (Matrix.PosDef.one : (1 : Mat3).PosDef) n r 0) (htime p.ρ p.positive r)

end QG.Scalar.Measurements.Laboratory
