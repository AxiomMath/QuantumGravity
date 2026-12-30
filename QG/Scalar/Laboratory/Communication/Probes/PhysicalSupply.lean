import QG.Scalar.Laboratory.Communication.Probes.EntryRates
import QG.Scalar.Laboratory.Communication.Probes.StripAssembly

/-! Construct all measured rows from the ordinary physical scalar
estimates. Choose the row, the price and the centre estimates before
the strip, the clock or either reached state. -/

noncomputable section

open Filter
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

include hf hx hY hV hPair hd

theorem splitSupply_of_entryPrice
    (prices : ∀ R, EntryPrice V T hVc hTc id R) (R : Smoothing) :
    ∃ B ≥ (0 : ℝ), SplitSupply x R B := by
  obtain ⟨B, M, K, row, hB, hM, hK, bounds, smooth, cost⟩ :=
    entry_rates hf a S b hx Y V T hVc hY hV hTc hPair hd id prices R
  refine ⟨B, hB, strip_assembly Y V T hVc hY hV hTc hPair R B M K hM hK
    (fun p r i j => row p r (i,j)) (fun p r i j => bounds p r (i,j))
    (fun p i j => smooth p (i,j)) ?_⟩
  intro m
  obtain ⟨A,hA,hm⟩ := cost m
  exact ⟨A,hA,fun p hp i j => hm p hp (i,j)⟩

end QG.Scalar.Measurements.Laboratory
