import QG.Scalar.Fields.Newton.Cubic.NewtonOpeningSquare
import QG.Scalar.Fields.Probes.Moments.ResponseWeakPlacement

/-! The placement estimate at the actual Newton opening, in both orientations. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A fixed longitudinal square gap gives rapid placement control for both
orientations of the same unitary on compact families of actual openings. -/
theorem newtonOpening_compact_face {c : Constants} {x : Realized c}
    (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (D : Set Label) (hD : IsCompact D)
    (J : ℝ) (U : Unitary x.H x.H)
    (hFix : ∀ v, U ((responseSquareObservable.spectral S).P (Set.Iio ((J/2)/c.length^2)) v) =
      (responseSquareObservable.spectral S).P (Set.Iio ((J/2)/c.length^2)) v)
    (hGap : ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) z, z ∈ D →
      responseCoherentSquareCenter (responseLargeKickCenterLabel A hL (amplitude c.hbar z)) +
        (c.length^2)⁻¹ ≤ (J/2)/c.length^2) :
    ∀ p : ℕ, ∀ᶠ L : ℝ in atTop, ∀ z ∈ D, ∀ v y,
      Graph ((S.jointEnergy c.hbar 1).power (2*(p+1) : ℕ)) v y →
        let a := x.J.symm (w.W (L • dilate L (amplitude c.hbar z)) (x.J (S.scaling L v)))
        ‖U a - a‖ ≤ (L^p)⁻¹ * ‖y‖ ∧ ‖U.symm a - a‖ ≤ (L^p)⁻¹ * ‖y‖ := by
  intro p
  let η := (c.length^2)⁻¹
  have hℓ : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hη : 0 < η := inv_pos.mpr (pow_pos hℓ 2)
  let C := 2 * (η^(p+1))⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hAbsorb : ∀ᶠ L : ℝ in atTop, C ≤ L^(1/2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).eventually_ge_atTop _
  have hSquare := newtonOpening_compact_square_moment w A S B hx D hD (p+1)
    (1/2) (by norm_num)
  filter_upwards [hSquare, hGap, hAbsorb, eventually_gt_atTop (0 : ℝ)]
    with L hSquare hGap hAbsorb hL
  intro z hz v y hy a
  obtain ⟨d, hd, hdN⟩ := hSquare hL z hz v y hy
  obtain ⟨hU, hUinv⟩ := response_weak_placement_one_end S U hη (hGap hL z hz) hFix (p+1) hd
  have hBound : C * ‖d‖ ≤ (L^p)⁻¹ * ‖y‖ := by
    calc
      _ ≤ C * (L^(1/2-((p+1 : ℕ):ℝ)) * ‖y‖) := mul_le_mul_of_nonneg_left hdN hC
      _ ≤ L^(1/2 : ℝ) * (L^(1/2-((p+1 : ℕ):ℝ)) * ‖y‖) :=
        mul_le_mul_of_nonneg_right hAbsorb (by positivity)
      _ = (L^p)⁻¹ * ‖y‖ := by
        rw [← mul_assoc, ← Real.rpow_add hL, ← Real.rpow_natCast, ← Real.rpow_neg hL.le]
        congr 2
        push_cast
        ring
  exact ⟨hU.trans hBound, hUinv.trans hBound⟩

end QG.Scalar.Fields
