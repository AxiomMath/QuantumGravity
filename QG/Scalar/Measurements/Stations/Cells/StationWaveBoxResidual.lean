import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageStep

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open ScalarModel.Null

open private stationWaveAverageRegular from QG.Scalar.Measurements.Stations.Waves.StationWaveAverageStep

/-- The time marginal and its radial residual are controlled by the absolute time integral. -/
theorem stationWaveBoxResidual {l A B : ℝ} (hl : 0 < l) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ∃ K ≥ (0:ℝ), ∀ {d : ℝ} {m : ModeIndex}, 1 ≤ angular m →
    ∀ {S : Set ℝ}, S ⊆ Ioo 0 l →
    ∀ {Y : ℝ × ℝ → ℂ} {u v : ℝ × ℝ → ℝ},
    StationWaveAverageSystem l d A B S 4 m Y u v →
    (∀ r ∈ Ioo (0:ℝ) d, ∀ t ∈ Icc (0:ℝ) l, |u (t,r)| ≤ B ∧ |v (t,r)| ≤ B) →
    ∀ {k : ℤ} {R : ℝ}, 1 ≤ R → |(k:ℝ)| ≤ R →
    ∀ {φ : ℝ → ℝ}, StationWaveTimeTest l S A 1 2 φ →
      let f := stationWaveAverage l k Y φ
      let g := fun r => ∫ t in (0:ℝ)..l, ‖Y (t,r)‖
      (∀ x ∈ Icc 0 d, ‖f x‖ ≤ g x) ∧
      ∀ x ∈ Ioo (0:ℝ) d, ‖x^2 • deriv (deriv f) x - angular m • f x‖ ≤
        x^2 * (K * angular m * R^2 * g x) := by
  let H := ‖(2 * Real.pi * Complex.I : ℂ) / l‖
  let C := A^2 + 2*H*A + H^2 + (B+1)
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hH : 0 ≤ H := norm_nonneg _
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨4*C+B, by positivity, ?_⟩
  intro d m hm S hS Y u v wave hcoeff k R hR hk φ hφ
  let G := stationWaveAverage l k Y
  let g (x : ℝ) := ∫ t in (0:ℝ)..l, ‖Y (t,x)‖
  change (∀ x ∈ Icc 0 d, ‖G φ x‖ ≤ g x) ∧
    ∀ x ∈ Ioo (0:ℝ) d, ‖x^2 • deriv (deriv (G φ)) x - angular m • G φ x‖ ≤
      x^2 * ((4*C+B) * angular m * R^2 * g x)
  have hgnonneg (x : ℝ) : 0 ≤ g x :=
    intervalIntegral.integral_nonneg hl.le (fun t _ => norm_nonneg (Y (t,x)))
  have hFourier : Continuous (fun t : ℝ => (fourier k (t : AddCircle l) : ℂ)) :=
    (map_continuous (fourier k)).comp (AddCircle.continuous_mk' l)
  have hAverage {x : ℝ} (hx : x ∈ Icc (0:ℝ) d) {ψ : ℝ → ℝ}
      (hψ : ContinuousOn ψ (Icc (0:ℝ) l)) {D : ℝ}
      (hbound : ∀ t ∈ Icc (0:ℝ) l, |ψ t| ≤ D) : ‖G ψ x‖ ≤ D * g x := by
    have hY : ContinuousOn (fun t => Y (t,x)) (Icc (0:ℝ) l) :=
      wave.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ ht => ⟨ht, hx⟩)
    let F (t : ℝ) := Y (t,x) * (ψ t : ℂ) * (fourier k (t : AddCircle l) : ℂ)
    have hF : ContinuousOn F (Icc (0:ℝ) l) :=
      (hY.mul (Complex.continuous_ofReal.comp_continuousOn hψ)).mul hFourier.continuousOn
    calc
      ‖G ψ x‖ ≤ ∫ t in (0:ℝ)..l, ‖F t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hl.le
      _ ≤ ∫ t in (0:ℝ)..l, D * ‖Y (t,x)‖ := by
        refine intervalIntegral.integral_mono_on hl.le (hF.norm.intervalIntegrable_of_Icc hl.le)
          ((continuousOn_const.mul hY.norm).intervalIntegrable_of_Icc hl.le) ?_
        intro t ht
        have hunit : ‖(fourier k (t : AddCircle l) : ℂ)‖ = 1 := Circle.norm_coe _
        dsimp only [F]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hunit, mul_one]
        exact (mul_le_mul_of_nonneg_left (hbound t ht) (norm_nonneg (Y (t,x)))).trans_eq
          (mul_comm _ _)
      _ = D * g x := intervalIntegral.integral_const_mul D _
  have hTest {x : ℝ} (hx : x ∈ Icc (0:ℝ) d) {ψ : ℝ → ℝ} {D : ℝ} {j : ℕ}
      (hψ : StationWaveTimeTest l S A D j ψ) : ‖G ψ x‖ ≤ D * g x :=
    hAverage hx hψ.smooth.continuous.continuousOn (fun t ht => by
      simpa only [iteratedDeriv_zero, pow_zero, mul_one] using hψ.bound t ht 0 (Nat.zero_le j))
  refine ⟨fun x hx => by simpa only [one_mul] using hTest hx hφ, ?_⟩
  intro x hx
  have hxClosed : x ∈ Icc (0:ℝ) d := Ioo_subset_Icc_self hx
  obtain ⟨hu, hv, _⟩ := wave.coefficients x hx
  have hφBound (t : ℝ) (ht : t ∈ Icc (0:ℝ) l) : |φ t| ≤ 1 := by
    simpa only [iteratedDeriv_zero, pow_zero, mul_one] using hφ.bound t ht 0 (by decide)
  let χ (t : ℝ) := (1 - (1 + x^2*u (t,x))) * φ t
  have hχCont : ContinuousOn χ (Icc (0:ℝ) l) :=
    (continuousOn_const.sub (continuousOn_const.add (continuousOn_const.mul hu))).mul
      hφ.smooth.continuous.continuousOn
  have hχBound : ‖G χ x‖ ≤ x^2 * B * g x := by
    refine hAverage hxClosed hχCont (fun t ht => ?_)
    have hRewrite : 1 - (1 + x^2 * u (t,x)) = -(x^2 * u (t,x)) := by ring
    dsimp only [χ]
    rw [hRewrite, abs_mul, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg x)]
    calc
      x^2 * |u (t,x)| * |φ t| ≤ x^2 * B * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hcoeff x hx t ht).1 (sq_nonneg x))
          (hφBound t ht) (abs_nonneg _) (mul_nonneg (sq_nonneg x) hB₀)
      _ = x^2 * B := mul_one _
  have hVBound : ‖G (fun t => v (t,x)*φ t) x‖ ≤ (B+1) * g x := by
    refine hAverage hxClosed (hv.mul hφ.smooth.continuous.continuousOn) (fun t ht => ?_)
    change |v (t,x) * φ t| ≤ B+1
    rw [abs_mul]
    calc
      |v (t,x)| * |φ t| ≤ B * 1 :=
        mul_le_mul (hcoeff x hx t ht).2 (hφBound t ht) (abs_nonneg _) hB₀
      _ ≤ B+1 := by linarith
  have hk' : ‖(2 * Real.pi * Complex.I * k / l : ℂ)‖ ≤ H * R := by
    rw [mul_div_right_comm, norm_mul, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hk hH
  have hxDouble : x ∈ Ioo (0:ℝ) (2*x) := ⟨hx.1, by linarith [hx.1]⟩
  have hRegular := stationWaveAverageRegular (hgnonneg x) hA hB hH hR hxDouble hk'
    (hTest hxClosed hφ.deriv.deriv) (hTest hxClosed hφ.deriv)
    (by simpa only [one_mul] using hTest hxClosed hφ) hVBound
  have hm₀ : 0 ≤ angular m := zero_le_one.trans hm
  have hCoupling : ‖angular m • G χ x‖ ≤ angular m * (x^2 * B * g x) := by
    rw [norm_smul, Real.norm_of_nonneg hm₀]
    exact mul_le_mul_of_nonneg_left hχBound hm₀
  have hEq := stationWaveAverageEquation hl k 1 wave.equation hφ.smooth (hφ.support.trans hS)
    hx hu hv
  dsimp only at hEq
  rw [mul_one] at hEq
  rw [hEq]
  have hScale : g x ≤ R^2 * g x := le_mul_of_one_le_left (hgnonneg x) (one_le_pow₀ hR)
  have hAngularScale : R^2 * g x ≤ angular m * (R^2 * g x) :=
    le_mul_of_one_le_left (mul_nonneg (sq_nonneg R) (hgnonneg x)) hm
  calc
    _ ≤ (2*x)^2 * C * (R^2 * g x) + angular m * (x^2 * B * g x) :=
      (norm_sub_le _ _).trans (add_le_add hRegular hCoupling)
    _ ≤ (2*x)^2 * C * (angular m * (R^2 * g x)) +
          angular m * (x^2 * B * (R^2 * g x)) :=
      add_le_add (mul_le_mul_of_nonneg_left hAngularScale (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hScale (by positivity)) hm₀)
    _ = x^2 * ((4*C+B) * angular m * R^2 * g x) := by ring

end QG.Scalar.Measurements.Stations
