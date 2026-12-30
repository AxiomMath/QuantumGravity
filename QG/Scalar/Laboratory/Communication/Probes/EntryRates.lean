import QG.Scalar.Laboratory.Communication.Probes.EntryPrice
import QG.Scalar.Laboratory.Communication.Probes.ProfileCut
import QG.Scalar.Laboratory.Communication.Probes.CenterRates

/-! Every physical tensor entry with the ordinary cut estimates has
a linear limiting row with the full book of scaled centre derivatives. -/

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

include hf hx hY hV hPair hd

/-- All limits are on the common fifth graph. The price of each
derivative order is uniform over the frame margin, every width at
least two and every channel under consideration. -/
theorem entry_rates {ι : Type} (entry : ι → Index × Index)
    (prices : ∀ R, EntryPrice V T hVc hTc entry R) (R : Smoothing) :
    ∃ (B : ℝ) (M K : ℝ → ℝ)
      (row : SplitFrame → Space3 → ι → fifth x →ₗ[ℂ] x.H.E),
      0 ≤ B ∧ (∀ ρ, 0 < ρ → 0 ≤ M ρ) ∧ (∀ ρ, 0 < ρ → 0 ≤ K ρ) ∧
      (∀ (p : SplitFrame) r i v,
        let C := fun n =>
          labSplitCut V T hVc hTc R p.positive p.posDef n r (entry i).1 (entry i).2 v
        Tendsto C atTop (𝓝 (row p r i v)) ∧
        (∀ n, ‖C n‖ ≤ M p.ρ * weight x v) ∧
        (2 ≤ p.ρ → ‖row p r i v‖ ≤ B*p.ρ^(-3:ℤ)*(1+Real.log p.ρ)^B*weight x v) ∧
        ∀ y, Graph (x.F.energy.power 3) (x.J.symm v.val) y → ‖row p r i v‖ ≤ K p.ρ * ‖y‖) ∧
      (∀ (p : SplitFrame) i v, ContDiff ℝ ∞ (fun y => row p y i v) ∧ ∀ (m : ℕ) r,
        Tendsto (fun n => iteratedFDeriv ℝ m (fun y =>
          labSplitCut V T hVc hTc R p.positive p.posDef n y (entry i).1 (entry i).2 v) r)
          atTop (𝓝 (iteratedFDeriv ℝ m (fun y => row p y i v) r))) ∧
      ∀ m : ℕ, ∃ A > (0 : ℝ), ∀ p : SplitFrame, 2 ≤ p.ρ → ∀ i v r,
        p.ρ^m * ‖iteratedFDeriv ℝ m (fun y => row p y i v) r‖ ≤
          A*p.ρ^(-3:ℤ)*(1+Real.log p.ρ)^A*weight x v := by
  choose B M K hB hM hK hC using prices
  choose L hL using fun R p r i => (hC R p r i).linear
  let I := SplitFrame × ι × fifth x
  let F (P : Smoothing) (t : I) (n : ℕ) (r : Space3) :=
    labSplitCut V T hVc hTc P t.1.positive t.1.posDef n r
      (entry t.2.1).1 (entry t.2.1).2 t.2.2
  let G (P : Smoothing) (t : I) (r : Space3) := L P t.1 r t.2.1 t.2.2
  let w (t : I) := weight x t.2.2
  have hw (t : I) : 0 ≤ w t := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hF (P : Smoothing) (t : I) (n : ℕ) : ContDiff ℝ ∞ (F P t n) :=
    labSplitCut_smooth V T hVc hTc P t.1.positive t.1.posDef n
      (entry t.2.1).1 (entry t.2.1).2 t.2.2
  have hD (P : Smoothing) (e : Space3) :
      ∃ (d : Fin 8 → ℝ) (Q : Fin 8 → Smoothing),
        ∀ (t : I) (n : ℕ) r, (t.1.ρ + (n+1:ℝ)⁻¹) • fderiv ℝ (F P t n) r e =
          ∑ k, d k • F (Q k) t n r := by
    obtain ⟨d,Q,hdQ⟩ := profile_cut hf a S b hx Y V T hVc hY hV hTc hPair hd P e
    exact ⟨d,Q,fun t n r => hdQ t.1.positive t.1.posDef n r
      (entry t.2.1).1 (entry t.2.1).2 t.2.2⟩
  obtain ⟨smooth, price⟩ := center_rates F G (fun t => t.1.ρ) w (fun t => t.1.positive) hw hF
    (fun P t r => (hL P t.1 r t.2.1 t.2.2).1)
    (fun P t => ⟨M P t.1.ρ * w t, mul_nonneg (hM P _ t.1.positive) (hw t),
      fun n r => (hL P t.1 r t.2.1 t.2.2).2.1 n⟩)
    (fun P => ⟨B P,hB P,fun t ht r => (hL P t.1 r t.2.1 t.2.2).2.2.1 ht⟩) hD R
  refine ⟨B R,M R,K R,L R,hB R,hM R,hK R,hL R,fun p i v => smooth (p,i,v),?_⟩
  intro m
  obtain ⟨A,hA,h⟩ := price m
  exact ⟨A,hA,fun p hp i v => h (p,i,v) hp⟩

end QG.Scalar.Measurements.Laboratory
