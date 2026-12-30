import QG.Scalar.Dynamics.Einstein.MarkedWords.AnnularOrder
import QG.Scalar.Fields.Probes.Moments.ResponseOperators
import QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

/-! The physical slope on the capped incident band at energy order one. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson
open private responseSlope_linear from QG.Scalar.Fields.Probes.Moments.ResponseOperators
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

set_option autoImplicit false

/-- The order-one slope estimate sums over the closed incident cap.
Each projected summand lies in the domain on which the actual slope
is additive. -/
theorem response_slope_annuli {c : Constants} {x : Realized c}
    (w : Field x) (s : TestsAtMarks) (D : x.H.E → x.H.E)
    {L C : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hD : SlopeAt w s L D)
    (h : ∀ R : ℝ, 1 ≤ R → R ≤ L^(9/10 : ℝ) → ∀ v : x.H.E,
      (∀ᵐ r ∂x.F.energy.law v, R ≤ 1+r ∧ r ≤ 2*R ∧ r ≤ L^(9/10 : ℝ)) →
      ‖D v‖ ≤ C * R * ‖v‖)
    {v z : x.H.E} (hv : ∀ᵐ r ∂x.F.energy.law v, r ≤ L^(9/10 : ℝ))
    (hz : Graph (x.F.energy.power 1) v z) :
    ‖D v‖ ≤ annularLoss (L^(9/10 : ℝ)) * C * ‖z‖ := by
  let E := x.F.energy
  let cap := L^(9/10 : ℝ)
  let domain := (E.power (23/15 : ℝ)).domain
  let P (u : x.H.E) (b : ℝ) : Prop := u ∈ domain ∧ ‖D u‖ ≤ b
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  have hcap : 1 ≤ cap := Real.one_le_rpow hL (by norm_num)
  have hMono (u : x.H.E) : Monotone (P u) :=
    fun _ _ hle hu => ⟨hu.1, hu.2.trans hle⟩
  have hAdd (u v : x.H.E) (b d : ℝ) (hu : P u b) (hv : P v d) :
      P (u + v) (b + d) := by
    refine ⟨domain.add_mem hu.1 hv.1, ?_⟩
    rw [(responseSlope_linear w s D hD).1 u v hu.1 hv.1]
    exact (norm_add_le _ _).trans (add_le_add hu.2 hv.2)
  have hBand (R : ℝ) (hR₀ : 1 ≤ R) (hR : R ≤ cap) (u : x.H.E)
      (hu : ∀ᵐ r ∂E.law u, r ∈ (Set.univ : Set ℝ) ∧ R ≤ 1+r ∧ r ≤ 2*R ∧ r ≤ cap) :
      P u (C * R^(1 : ℝ) * ‖u‖) := by
    have hCap := hu.mono fun _ hr => hr.2.2.2
    obtain ⟨y, hy, _⟩ := positivePower_of_upper_support E hE
      (by norm_num : (0 : ℝ) ≤ 23/15) (zero_le_one.trans hcap) hCap
    exact ⟨hy.choose, by simpa only [Real.rpow_one] using h R hR₀ hR u (hu.mono fun _ hr => hr.2)⟩
  exact (response_annular_order E hE zero_le_one hC hcap Set.univ P hMono hAdd hBand
    (hv.mono fun r hr => ⟨Set.mem_univ r, hr⟩) hz).2

end QG.Scalar.Fields
