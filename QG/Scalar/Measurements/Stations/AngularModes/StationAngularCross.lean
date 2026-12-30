import QG.Scalar.Measurements.Stations.AngularModes.StationAngularOscDecay
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthRate
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularWindow

/-! Uniform cross-band decay for the signed azimuthal carriers. -/

open MeasureTheory QG.ScalarModel QG.ScalarModel.Shares
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private stationBandCount_sq_le from QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthRate
open private solid_continuous_integrable from QG.Scalar.Measurements.Area.Focusing.AngularGreen

private theorem stationAngularOsc_mul (l u θ t v ψ : ℝ) (x : Space3) :
    stationAngularOsc l u θ x * stationAngularOsc t v ψ x =
      (1 / 2 : ℝ) * (stationAngularOsc (l - t) (u - v) (θ - ψ) x +
        stationAngularOsc (l + t) (u + v) (θ + ψ) x) := by
  let a := l * stationAngularCoord x 1 + u * stationAngularCoord x 2 + θ
  let b := t * stationAngularCoord x 1 + v * stationAngularCoord x 2 + ψ
  have hSub : (l - t) * stationAngularCoord x 1 + (u - v) * stationAngularCoord x 2 +
      (θ - ψ) = a - b := by dsimp only [a, b]; ring
  have hAdd : (l + t) * stationAngularCoord x 1 + (u + v) * stationAngularCoord x 2 +
      (θ + ψ) = a + b := by dsimp only [a, b]; ring
  unfold stationAngularOsc
  rw [hSub, hAdd]
  change Real.cos a * Real.cos b = (1 / 2 : ℝ) * (Real.cos (a - b) + Real.cos (a + b))
  linarith only [Real.two_mul_cos_mul_cos a b]

/-- The product integral of carriers in distinct bands decays to any order
in the scale, uniformly in the carrier frequencies and phases. -/
theorem stationAngularCross {A B : Function3} (hA : ContDiff ℝ ∞ A)
    (hs : ∀ x ∈ tsupport A, x 0 ≠ 0) (hB : ContDiff ℝ ∞ B)
    {D : ℝ} (hD : 0 < D) (r : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {N : ℕ}, 2 ≤ N → ∀ (k : Scale N) {i j : Fin k.s}, i ≠ j →
      ∀ (w l u θ t v ψ : ℝ), 0 ≤ u → 0 ≤ v →
      |u / N - stationBandCentre w D i| ≤ D / (4 * k.s) →
      |v / N - stationBandCentre w D j| ≤ D / (4 * k.s) →
      (N : ℝ) ^ r * |∫ n : Angle, (A n.val * stationAngularOsc l u θ n.val) *
        (B n.val * stationAngularOsc t v ψ n.val) ∂solid| ≤ C := by
  let amplitude : Function3 := fun x => A x * B x
  have hAmplitude : ContDiff ℝ ∞ amplitude := hA.mul hB
  have hSupport : ∀ x ∈ tsupport amplitude, x 0 ≠ 0 :=
    fun x hx => hs x (tsupport_mul_subset_left hx)
  obtain ⟨C, hC, hDecay⟩ := stationAngularOsc_decay hAmplitude hSupport (2 * r)
  let K : ℝ := (8 / D) ^ 2 * 8
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) (by norm_num)
  refine ⟨K ^ r * C, mul_nonneg (pow_nonneg hK r) hC, ?_⟩
  intro N hN k i j hij w l u θ t v ψ hu hv hU hV
  have hNPos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hSPos : (0 : ℝ) < k.s := Nat.cast_pos.mpr k.usable.1
  have hVWindow : v / (N : ℝ) ∈ stationBandWindow w D j := by
    change |(|v / (N : ℝ)|) - stationBandCentre w D j| ≤ 3 * D / (8 * k.s)
    rw [abs_of_nonneg (div_nonneg hv hNPos.le)]
    refine hV.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
    nlinarith only [mul_pos hD hSPos]
  have hOutside : v / (N : ℝ) ∉ stationBandWindow w D i :=
    fun hIn => Set.disjoint_left.mp (stationBandWindow_disjoint (u := w) hD hij) hIn hVWindow
  have hGaps := stationBandWindow_gap hD i (div_nonneg hu hNPos.le) hU hOutside
  have hSub : D / (8 * k.s) ≤ |u - v| / (N : ℝ) := by
    simpa only [← sub_div, abs_div, abs_of_pos hNPos, abs_sub_comm v u] using hGaps.1.le
  have hAdd : D / (8 * k.s) ≤ |u + v| / (N : ℝ) := by
    simpa only [← add_div, abs_div, abs_of_pos hNPos, add_comm v u] using hGaps.2.le
  have hPower (q : ℝ) (hq : D / (8 * k.s) ≤ |q| / (N : ℝ)) :
      (N : ℝ) ^ r ≤ K ^ r * |q| ^ (2 * r) := by
    have hScaled : (N : ℝ) ≤ (8 / D) * (k.s : ℝ) * |q| := calc
      _ ≤ (|q| * (8 * (k.s : ℝ))) / D := by
        apply (le_div_iff₀ hD).mpr
        simpa only [mul_comm (N : ℝ) D] using
          (div_le_div_iff₀ (show 0 < 8 * (k.s : ℝ) by positivity) hNPos).mp hq
      _ = _ := by ring
    have hSquare : (N : ℝ) ^ 2 ≤ (N : ℝ) * (K * |q| ^ 2) := calc
      _ ≤ ((8 / D) * (k.s : ℝ) * |q|) ^ 2 := pow_le_pow_left₀ hNPos.le hScaled 2
      _ = (8 / D) ^ 2 * |q| ^ 2 * (k.s : ℝ) ^ 2 := by ring
      _ ≤ (8 / D) ^ 2 * |q| ^ 2 * (8 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (stationBandCount_sq_le hN k) (by positivity)
      _ = _ := by dsimp only [K]; ring
    rw [pow_two (N : ℝ), mul_le_mul_iff_right₀ hNPos] at hSquare
    simpa only [mul_pow, ← pow_mul] using pow_le_pow_left₀ hNPos.le hSquare r
  let F (l u θ : ℝ) (n : Angle) := amplitude n.val * stationAngularOsc l u θ n.val
  let I (l u θ : ℝ) := ∫ n : Angle, F l u θ n ∂solid
  have hBound (l q θ : ℝ) (hq : D / (8 * k.s) ≤ |q| / (N : ℝ)) :
      (N : ℝ) ^ r * |I l q θ| ≤ K ^ r * C := calc
    _ ≤ (K ^ r * |q| ^ (2 * r)) * |I l q θ| :=
      mul_le_mul_of_nonneg_right (hPower q hq) (abs_nonneg _)
    _ = K ^ r * (|q| ^ (2 * r) * |I l q θ|) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hDecay l q θ) (pow_nonneg hK r)
  have hIntegrable (l u θ : ℝ) : Integrable (F l u θ) solid :=
    solid_continuous_integrable (stationAngularOsc_smooth hAmplitude hSupport l u θ).continuous
  have hSplit (n : Angle) : (A n.val * stationAngularOsc l u θ n.val) *
      (B n.val * stationAngularOsc t v ψ n.val) =
        (1 / 2 : ℝ) * (F (l - t) (u - v) (θ - ψ) n + F (l + t) (u + v) (θ + ψ) n) := calc
    _ = amplitude n.val * (stationAngularOsc l u θ n.val * stationAngularOsc t v ψ n.val) := by
      dsimp only [amplitude]
      ring
    _ = _ := by
      rw [stationAngularOsc_mul]
      dsimp only [F]
      ring
  have hIntegral :
      (∫ n : Angle, (A n.val * stationAngularOsc l u θ n.val) *
        (B n.val * stationAngularOsc t v ψ n.val) ∂solid) =
      (1 / 2 : ℝ) * (I (l - t) (u - v) (θ - ψ) + I (l + t) (u + v) (θ + ψ)) := by
    simp_rw [hSplit]
    rw [integral_const_mul, integral_add (hIntegrable _ _ _) (hIntegrable _ _ _)]
  rw [hIntegral, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hTriangle := mul_le_mul_of_nonneg_left
    (abs_add_le (I (l - t) (u - v) (θ - ψ)) (I (l + t) (u + v) (θ + ψ)))
    (pow_nonneg hNPos.le r)
  linarith only [hTriangle, hBound (l - t) (u - v) (θ - ψ) hSub,
    hBound (l + t) (u + v) (θ + ψ) hAdd]

end QG.Scalar.Measurements.Stations
