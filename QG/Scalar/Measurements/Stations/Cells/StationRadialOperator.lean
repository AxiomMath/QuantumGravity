import QG.Scalar.Measurements.Stations.Cells.StationRadialInner

/-! The bounded characteristic operator and its future vanishing property. -/

noncomputable section

open MeasureTheory Set
open scoped BoundedContinuousFunction Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationRadialOperator {P : ℝ → ℝ} {R T L C : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hL : 0 < L) (hC : 0 ≤ C) (hP : Continuous P)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |P t| ≤ C) :
    ∃ A : ((ℝ × ℝ) →ᵇ ℝ) →L[ℝ] ((ℝ × ℝ) →ᵇ ℝ), ‖A‖ ≤ R*C/L ∧
      ∀ (f : (ℝ × ℝ) →ᵇ ℝ) (p : ℝ × ℝ), A f p = stationRadialIntegral P R T L f p := by
  let x (p : ℝ × ℝ) := stationRadialRadius R p.2
  let kernel (p : ℝ × ℝ) (θ y : ℝ) :=
    P (θ*y/(x p*(1-θ)+y)) * Real.exp (-L*(x p*θ+y))
  let site (p : ℝ × ℝ) (θ y : ℝ) := (p.1+(x p*θ+y),x p*(1-θ)+y)
  let inner (f : (ℝ × ℝ) →ᵇ ℝ) (p : ℝ × ℝ) (θ : ℝ) :=
    stationRadialInner P T L f p.1 (x p) θ
  have hx (p : ℝ × ℝ) : 0 ≤ x p := le_max_left _ _
  have hOuter (f : (ℝ × ℝ) →ᵇ ℝ) (p : ℝ × ℝ) :
      IntervalIntegrable (inner f p) volume 0 1 := by
    let q (a : ℝ) := ((p.1,x p),a)
    have hc : Continuous q := continuous_const.prodMk continuous_id
    have hMap : MapsTo q (Icc 0 1) ((univ ×ˢ Ici 0) ×ˢ Icc 0 1) :=
      fun _ ha => ⟨⟨mem_univ _,hx p⟩,ha⟩
    exact ((stationRadialInner_continuous hT hL.le hP f).1.comp
      hc.continuousOn hMap).intervalIntegrable_of_Icc zero_le_one
  have hAdd (f g : (ℝ × ℝ) →ᵇ ℝ) (p : ℝ × ℝ) :
      stationRadialIntegral P R T L (f+g : (ℝ × ℝ) →ᵇ ℝ) p =
        stationRadialIntegral P R T L f p + stationRadialIntegral P R T L g p := by
    change x p * (∫ θ in (0:ℝ)..1, inner (f+g) p θ) =
      x p * (∫ θ in (0:ℝ)..1, inner f p θ) + x p * (∫ θ in (0:ℝ)..1, inner g p θ)
    rw [← mul_add,← intervalIntegral.integral_add (hOuter f p) (hOuter g p)]
    congr 1
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le zero_le_one] at hθ
    have hf := (stationRadialInner_continuous hT hL.le hP f).2 p.1 (x p) θ (hx p) hθ
    have hg := (stationRadialInner_continuous hT hL.le hP g).2 p.1 (x p) θ (hx p) hθ
    change (∫ y in (0:ℝ)..T, kernel p θ y * (f (site p θ y) + g (site p θ y))) =
      (∫ y in (0:ℝ)..T, kernel p θ y * f (site p θ y)) +
        (∫ y in (0:ℝ)..T, kernel p θ y * g (site p θ y))
    simp only [mul_add]
    exact intervalIntegral.integral_add hf hg
  have hSmul (a : ℝ) (f : (ℝ × ℝ) →ᵇ ℝ) (p : ℝ × ℝ) :
      stationRadialIntegral P R T L (a • f : (ℝ × ℝ) →ᵇ ℝ) p =
        a * stationRadialIntegral P R T L f p := by
    change x p * (∫ θ in (0:ℝ)..1, inner (a • f) p θ) =
      a * (x p * ∫ θ in (0:ℝ)..1, inner f p θ)
    rw [mul_left_comm a (x p),← intervalIntegral.integral_const_mul a (inner f p)]
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    change (∫ y in (0:ℝ)..T, kernel p θ y * (a * f (site p θ y))) =
      a * ∫ y in (0:ℝ)..T, kernel p θ y * f (site p θ y)
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ => mul_left_comm (kernel p θ y) a _
  let M := R*C/L
  have hM : 0 ≤ M := div_nonneg (mul_nonneg hR.le hC) hL.le
  have hBound (f : (ℝ × ℝ) →ᵇ ℝ) (p : ℝ × ℝ) :
      ‖stationRadialIntegral P R T L f p‖ ≤ M * ‖f‖ := by
    rw [Real.norm_eq_abs]
    refine (stationRadialIntegral_bound hR hT hL hC (norm_nonneg f) hb
      (fun z => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm z) p).trans_eq ?_
    dsimp only [M]
    ring
  let A₀ : ((ℝ × ℝ) →ᵇ ℝ) →ₗ[ℝ] ((ℝ × ℝ) →ᵇ ℝ) :=
    { toFun := fun f => BoundedContinuousFunction.ofNormedAddCommGroup
        (stationRadialIntegral P R T L f) (stationRadialIntegral_continuous hT hL.le hP R f)
        (M * ‖f‖) (hBound f)
      map_add' := by
        intro f g
        ext p
        exact hAdd f g p
      map_smul' := by
        intro a f
        ext p
        exact hSmul a f p }
  have hA₀ (f : (ℝ × ℝ) →ᵇ ℝ) : ‖A₀ f‖ ≤ M * ‖f‖ :=
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
      (stationRadialIntegral_continuous hT hL.le hP R f)
      (mul_nonneg hM (norm_nonneg f)) (hBound f)
  exact ⟨A₀.mkContinuous M hA₀,LinearMap.mkContinuous_norm_le A₀ hM hA₀,fun _ _ => rfl⟩

theorem stationRadialIntegral_support {P : ℝ → ℝ} {R T L b : ℝ}
    (hR : 0 < R) (hT : 0 < T) (f : ℝ × ℝ → ℝ)
    (hf : ∀ p : ℝ × ℝ, b ≤ p.1 + stationRadialRadius R p.2 → f p = 0) :
    ∀ p : ℝ × ℝ, b ≤ p.1 + stationRadialRadius R p.2 → stationRadialIntegral P R T L f p = 0 := by
  intro p hp
  let x := stationRadialRadius R p.2
  have hx : 0 ≤ x := le_max_left _ _
  have hxR : x ≤ R := max_le hR.le (min_le_right _ _)
  change x * (∫ θ in (0:ℝ)..1, stationRadialInner P T L f p.1 x θ) = 0
  suffices hZero : (∫ θ in (0:ℝ)..1, stationRadialInner P T L f p.1 x θ) = 0 by
    rw [hZero,mul_zero]
  calc
    _ = ∫ _ in (0:ℝ)..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [uIcc_of_le zero_le_one] at hθ
      unfold stationRadialInner
      calc
        _ = ∫ _ in (0:ℝ)..T, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro y hy
          rw [uIcc_of_le hT.le] at hy
          have hr : x*(1-θ) ≤ x := mul_le_of_le_one_right hx (sub_le_self 1 hθ.1)
          have hCap : x*(1-θ) ≤ stationRadialRadius R (x*(1-θ)+y) :=
            (le_min (le_add_of_nonneg_right hy.1) (hr.trans hxR)).trans (le_max_right _ _)
          have hAdvance : x ≤ (x*θ+y) + stationRadialRadius R (x*(1-θ)+y) := by
            calc
              x = x*θ+x*(1-θ) := by ring
              _ ≤ _ := add_le_add (le_add_of_nonneg_right hy.1) hCap
          have hz : b ≤ (p.1+(x*θ+y)) + stationRadialRadius R (x*(1-θ)+y) :=
            hp.trans (by simpa only [add_assoc] using add_le_add le_rfl hAdvance)
          simp only [hf (p.1+(x*θ+y),x*(1-θ)+y) hz,mul_zero]
        _ = 0 := by simp
    _ = 0 := by simp

end QG.Scalar.Measurements.Stations
