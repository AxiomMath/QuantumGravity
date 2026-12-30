import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.FlatMarkerExterior
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.FlatMarkerMarginal
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.FlatMarkerPosition
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalCopyTrueMarkerInterior

/-! One flat-centre marker family on the original registered mass scales. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Scalar.Laboratory
open scoped Classical ENNReal FourierTransform SchwartzMap

namespace QG.Scalar.Microscopic.FlatMarkerFamily

open PhysicalFillingGeometry (scale)
open PhysicalFourierRepresentative (radiusScale)
open PhysicalCopyTrueMarker (referenceScale referenceRadius referenceScale_eq nearestScale_bounds
  positionConstants positionRadiusScale dilation_bounds)
open FlatMarkerPhysical (coefficient exists_marker coefficient_support)
open FlatMarkerComoving (flatComoving)
open FlatMarkerExterior (flatComoving_ball_exterior_rapid)
open FlatMarkerPosition (interior_of_comoving_tail)
open private eventual_reference from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalCopyTrueMarkerInterior
open private common_displacement_small from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellInterior

/-- A single smooth marker per original scale works at every fixed
positive fraction of the mass and every graph order. Its radius and
momentum support use the original physical coordinates. -/
theorem exists_interior_family {c : Constants} (x : Realized c) {τ : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 8) :
    ∃ v : ℕ → x.H.E,
      (∀ᶠ m : ℝ in atTop, ∀ (q : ℕ) (hq : 0 < q),
        scale q = BodyPlacement.nearestScale m →
        ‖v q‖ = 1 ∧
        (x.F.wave 3 (v q) =ᵐ[volume] coefficient c hq τ) ∧
        (∀ n, 3 ≠ n → x.F.wave n (v q) =ᵐ[volume] 0) ∧
        ∀ C ≥ 1, ∀ k σ, coefficient c hq τ k σ ≠ 0 →
          σ = (fun _ => sc) ∧
          ‖c.length • ∑ i, k i‖ < C * (scale q)^(-1+τ:ℝ) ∧
          ∀ i, frequency c (k i) ∈ PhysicalFillingGeometry.markerWindow q) ∧
      ∀ β N : ℝ, 0 < β → 0 < N → ∀ l : ℕ, ∀ᶠ m : ℝ in atTop,
        ∀ (q : ℕ), 0 < q → scale q = BodyPlacement.nearestScale m →
        ∀ s : IdleLaw.Setting, threshold s ≤ m →
        BodyPlacement.InteriorGraph x (fun _ : Fin 1 => v q) (β*m)
          ((r s.1)^(1/4:ℝ)) (m^(-N)) l := by
  let P (q : ℕ) := referenceRadius q τ < (20 * (referenceScale q) ^ (3 / 4 : ℝ))⁻¹
  have hExist (q : ℕ) (hq : 0 < q) (hP : P q) :=
    exists_marker x hq (τ := τ) hP.le
  choose u hunit hwave hzero using hExist
  let v (q : ℕ) : x.H.E := if hq : 0 < q then if hP : P q then u q hq hP else 0 else 0
  have hv {q : ℕ} (hq : 0 < q) (hP : P q) : v q = u q hq hP := by
    simp only [v, dite_eq_left hq, dite_eq_left hP]
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [eventual_reference (oneDateMarkerRadius_strict_eventually hτ')]
      with m hM q hq hnear
    obtain ⟨_,_,hP⟩ := hM q hnear
    have hh : P q := hP
    rw [hv hq hh]
    exact ⟨hunit q hq hh, hwave q hq hh, (fun n hn => hzero q hq hh n hn.symm),
      fun C hC _ _ hne => coefficient_support c hq hτ' hC hP.le hne⟩
  · intro β N hβ hN l
    let d := β / (32 * Real.pi)
    have hd : 0 < d := by dsimp [d]; positivity
    obtain ⟨K, hK⟩ := exists_nat_ge (2*N+1)
    obtain ⟨C,hC,hTail⟩ := flatComoving_ball_exterior_rapid hτ hτ' hd K
    filter_upwards [eventual_reference hTail, common_displacement_small β hβ,
      nearestScale_bounds, eventually_ge_atTop (max 1 ((4:ℝ)^(2*l)*C))]
      with m hT hshift hnear hm q hq hs s hth
    obtain ⟨ha,hρ,hw,hTail⟩ := hT q hs
    have hm₁ : 1 ≤ m := (le_max_left _ _).trans hm
    have hm₀ : 0 < m := zero_lt_one.trans_le hm₁
    have hC₄ : (4:ℝ)^(2*l)*C ≤ m := (le_max_right _ _).trans hm
    have hAlo : m ≤ referenceScale q := by rw [referenceScale_eq, hs]; linarith [hnear.1]
    have hAhi : referenceScale q ≤ 32*m := by rw [referenceScale_eq, hs]; linarith [hnear.2]
    have hRad : d ≤ radiusScale (positionConstants c hq) * (β*m/2) := by
      rw [positionRadiusScale]
      have hA₀ : 0 < referenceScale q := zero_lt_one.trans_le ha
      have hLo : d ≤ 4 / (2 * Real.pi * (32 * m)) * (β*m/2) := by
        dsimp [d]
        field_simp [hm₀.ne', Real.pi_ne_zero]
        norm_num
      refine hLo.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      calc
        _ ≤ 4 / (2 * Real.pi * referenceScale q) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          gcongr
        _ ≤ _ := div_le_div_of_nonneg_right (dilation_bounds hq).1 (by positivity)
    have hpow : referenceScale q ^ (-(K:ℝ)) ≤ m ^ (-(2*N+1)) :=
      (Real.rpow_le_rpow_of_nonpos hm₀ hAlo (neg_nonpos.mpr (Nat.cast_nonneg K))).trans
        (Real.rpow_le_rpow_of_exponent_le hm₁ (by linarith))
    have hmass : (4:ℝ)^(2*l) *
        (∫ p in {p : OneDateMarkerCartesian | d ≤ ‖p‖},
          ‖(𝓕⁻ (flatComoving ha hρ hw)) p‖ ^ 2) ≤ (m ^ (-N)) ^ 2 := calc
      _ ≤ (4:ℝ)^(2*l) * (C * referenceScale q ^ (-(K:ℝ))) :=
        mul_le_mul_of_nonneg_left hTail (by positivity)
      _ = ((4:ℝ)^(2*l)*C) * referenceScale q ^ (-(K:ℝ)) := by ring
      _ ≤ m * m ^ (-(2*N+1)) := mul_le_mul hC₄ hpow (by positivity) hm₀.le
      _ = _ := by
        nth_rw 1 [← Real.rpow_one m]
        rw [← Real.rpow_add hm₀, ← Real.rpow_mul_natCast hm₀.le]
        congr 1
        push_cast
        ring
    let hh : P q := hw
    have hGraph := interior_of_comoving_tail x hq ha hρ hw (hwave q hq hh)
      (fun n hn => hzero q hq hh n hn.symm) (R := β*m/2) hRad hmass
    rw [show β*m/2 + β*m/2 = β*m by ring] at hGraph
    rw [hv hq hh]
    exact fun X hX => hGraph X (hX.trans (hshift s hth))

end QG.Scalar.Microscopic.FlatMarkerFamily
