import QG.Scalar.Fields.Flight.Time.FlightFrameTimeJetRate
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeAxis
import QG.Geometry.Constraints.Variations

/-! Assemble a spatial jet rate from the scalar and axis rates. -/

noncomputable section

namespace QG.Scalar.Fields

open Set ScalarModel QG.Geometry
open scoped ContDiff BigOperators

set_option autoImplicit false

variable {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {q : Ξ → E} {s : Ξ → ℝ} {T : ℝ} {j : ℕ}
  {z : E × ℝ → Space3} {φ : Ξ → ℝ → ℂ}

theorem FlightFrameTimeJetRate.of_axes (hq : ∀ x, q x ∈ K) (hT : 0 < T)
    (F G : Ξ → ℝ → Function3)
    (hF : ∀ x, ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (F x t) (z (q x,t)))
    (hG : ∀ x, ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (G x t) (z (q x,t)))
    (h : ∀ a : Option Axis, FlightFrameTimeRate K q s T j (fun x t =>
      φ x t * ((flightFrameTimeAxis a (F x t) (z (q x,t)) : ℂ) +
        Complex.I * (flightFrameTimeAxis a (G x t) (z (q x,t)) : ℂ)))) :
    FlightFrameTimeJetRate K q s T j z φ (fun x t r =>
      (F x t r : ℂ) + Complex.I * (G x t r : ℂ)) := by
  let Z (x : Ξ) (t : ℝ) (r : Space3) : ℂ :=
    (F x t r : ℂ) + Complex.I * (G x t r : ℂ)
  let L (x : Ξ) (t : ℝ) : Space3 →L[ℝ] ℂ :=
    let y := z (q x,t)
    Complex.ofRealCLM.comp (fderiv ℝ (F x t) y) +
      Complex.I • Complex.ofRealCLM.comp (fderiv ℝ (G x t) y)
  have hL (x : Ξ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasFDerivAt (Z x t) (L x t) (z (q x,t)) := by
    let y := z (q x,t)
    have hFr := Complex.ofRealCLM.hasFDerivAt.comp y (hF x t ht).hasFDerivAt
    have hGr := Complex.ofRealCLM.hasFDerivAt.comp y (hG x t ht).hasFDerivAt
    exact hFr.add (hGr.const_smul Complex.I)
  refine ⟨fun x t ht => (hL x t ht).differentiableAt, h none, ?_⟩
  intro a ha
  let term (i : Axis) (x : Ξ) (t : ℝ) :=
    ((a (q x,t)) i : ℂ) *
      (φ x t * ((flightFrameTimeAxis (some i) (F x t) (z (q x,t)) : ℂ) +
        Complex.I * (flightFrameTimeAxis (some i) (G x t) (z (q x,t)) : ℂ)))
  have hCoord (i : Axis) (p : E × ℝ) (hp : p ∈ K ×ˢ Icc 0 T) :
      ContDiffAt ℝ ∞ (fun p => ((a p) i : ℂ)) p :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)).contDiff.contDiffAt.comp p
      (ha p hp)
  have hTerm (i : Axis) : FlightFrameTimeRate K q s T j (term i) :=
    (h (some i)).mul hq (hCoord i)
  refine (FlightFrameTimeRate.sum Finset.univ term (fun i _ => hTerm i) hq hT).congr hT ?_
  intro x t ht
  have hAxis (i : Axis) :
      (flightFrameTimeAxis (some i) (F x t) (z (q x,t)) : ℂ) +
        Complex.I * (flightFrameTimeAxis (some i) (G x t) (z (q x,t)) : ℂ) =
        L x t (axis i) := rfl
  have hSplit : L x t (a (q x,t)) = ∑ i : Axis, ((a (q x,t)) i : ℂ) * L x t (axis i) := by
    conv_lhs => rw [← axis_sum (a (q x,t))]
    simp only [map_sum, map_smul, Complex.real_smul]
  change (∑ i : Axis, term i x t) = φ x t * fderiv ℝ (Z x t) (z (q x,t)) (a (q x,t))
  rw [(hL x t ht).fderiv, hSplit, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    dsimp only [term]
    rw [hAxis]
    ring

end QG.Scalar.Fields
