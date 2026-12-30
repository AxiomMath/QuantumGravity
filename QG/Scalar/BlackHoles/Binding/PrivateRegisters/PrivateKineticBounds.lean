import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingChart

/-! Uniform physical bounds for the localized kinetic shell on moving cells. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Laboratory
open scoped Classical Topology SchwartzMap

namespace QG.Scalar.Binding.PrivateKineticBounds

open QG.Canonical.MovingProduct (Cell)
open PressureFillingCalibratedRank (BoseKineticOutcome)
open PressureFillingLocalizedFamily (LocalizedKineticShell)
open PressureFillingOccupationLocalization (test)
open PressureFillingPhysicalBoseMenu (rounded_degree_le)
open PressureFillingPriceChart (priceChart priceChart_div_kappa price_kappa_pos)
open PrivateMovingChart (midpoint_div_scale_tendsto)
open private chart_pos from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalBoseMenu
open private scale_atTop target_ratio eventually_to_floor from QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingChart

local notation "largeCells" => Filter.comap Cell.scaleIndex atTop

/-- A single constant bounds the homogeneous degree and the rapid exterior norm
in actual cell units. The attained chart has radius between the lower fraction
of the rounded scale and the whole rounded scale. -/
theorem eventually_kinetic_bounds {c : Constants} (x : Realized c)
    {radius : Radius} (p : Body.Calibration radius)
    {b lower entropy ξ exteriorRadius : ℝ} {z g : ℝ → ℝ}
    (D : OneDateFillingBinDesign (b ^ 3 / Real.pi) z g lower 1 entropy)
    (bound : ℕ → ℝ) (hb : 0 < b) (hLower : 0 < lower) (hξ : ξ ≤ 1)
    (hz : ∀ i, 0 ≤ z (D.tag i)) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∃ first : ℕ, ∀ a : Cell, first ≤ a.scaleIndex →
      let A := priceChart p true a.mid
      let n : ℕ := 2 * ∑ i, oneDatePrefilterPopulation D ξ (oneDatePrefilterScale p A) i
      ∀ {time displacement mass : Fin D.size → ℝ} {tail : Fin D.size → ℕ → ℝ}
        {r : ℝ} {η : 𝓢(ℝ, ℂ)} {penalty q pull rate σ : ℝ}
        (O : BoseKineticOutcome x p D ξ time displacement mass tail A r η penalty q pull rate)
        (W : LocalizedKineticShell O (MovingFilling.target p a) σ a.scale exteriorRadius bound),
        (lower * a.scale ≤ A / W.attained.scale ∧ A / W.attained.scale ≤ a.scale) ∧
          (n : ℝ) ≤ C * a.scale ^ 2 ∧
          ∀ u : O.selection.range,
            ‖test x (div_pos (chart_pos c O.chart_pos) W.attained.scale_positive)
              exteriorRadius n (W.attained.install u)‖ ≤ C / a.scale ^ N * ‖u‖ := by
  let κ := Body.kappa p true
  let lo := 1 / (2 * κ)
  let hi := 2 / κ
  let Q := ∑ i, 2 * (oneDatePrefilterDensity D ξ i * z (D.tag i))
  let Cdegree := Q * hi ^ 2
  let Ctail := max 0 (bound (3*N)) / lo ^ (2*N)
  let C := max Cdegree Ctail
  have hκ : 0 < κ := price_kappa_pos p true
  have hlo : 0 < lo := one_div_pos.mpr (mul_pos two_pos hκ)
  have hDensity : 0 ≤ b ^ 3 / Real.pi := by positivity
  have hQ : 0 ≤ Q := by
    have h := rounded_degree_le D (K := 1) hξ hDensity zero_le_one hz
    exact (mul_nonneg two_pos.le (Nat.cast_nonneg _)).trans
      (by simpa only [Q, one_pow, mul_one] using h)
  have hCdegree : 0 ≤ Cdegree := mul_nonneg hQ (sq_nonneg hi)
  refine ⟨C, hCdegree.trans (le_max_left _ _), ?_⟩
  apply eventually_to_floor
  filter_upwards [scale_atTop.eventually_ge_atTop 1,
    midpoint_div_scale_tendsto.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1),
    midpoint_div_scale_tendsto.eventually_lt_const (by norm_num : (1 : ℝ) < 2)]
    with a hScale hMidLo hMidHi
  intro A n time displacement mass tail r η penalty q pull rate σ O W
  have ha : 0 < a.scale := zero_lt_one.trans_le hScale
  let K := oneDatePrefilterScale p A
  have hK : 0 < K := O.scale_pos
  have hMidLo' : a.scale / 2 ≤ a.mid := calc
    _ = (1 / 2 : ℝ) * a.scale := by ring
    _ ≤ _ := ((lt_div_iff₀ ha).mp hMidLo).le
  have hMidHi' : a.mid ≤ 2 * a.scale := ((div_lt_iff₀ ha).mp hMidHi).le
  have hChartLower : lo * a.scale ≤ A / p.κ := by
    rw [priceChart_div_kappa]
    calc
      _ = (a.scale / 2) / κ := by dsimp [lo]; ring
      _ ≤ _ := div_le_div_of_nonneg_right hMidLo' hκ.le
  have hChartUpper : A / p.κ ≤ hi * a.scale := by
    rw [priceChart_div_kappa]
    calc
      _ ≤ (2 * a.scale) / κ := div_le_div_of_nonneg_right hMidHi' hκ.le
      _ = _ := by dsimp [hi]; ring
  have hKcube : K ^ 3 = (A / p.κ) ^ 2 := (oneDate_prefilterScale_normalization p O.chart_pos).1
  have hRatio : MovingFilling.target p a / (K ^ 4 / A) = A / a.scale := target_ratio p a ha
  have hRatioLo : MovingFilling.target p a / (lower * K ^ 4 / A) = A / (lower * a.scale) := by
    rw [show lower * K ^ 4 / A = (K ^ 4 / A) * lower by ring, ← div_div, hRatio, div_div,
      mul_comm a.scale]
  have hScaleUpper : W.attained.scale ≤ A / (lower * a.scale) :=
    W.attained.scale_mem.2.trans_eq hRatioLo
  have hScaleLower : A / a.scale ≤ W.attained.scale := hRatio.symm.trans_le W.attained.scale_mem.1
  have hRadiusLower : lower * a.scale ≤ A / W.attained.scale :=
    (le_div_iff₀ W.attained.scale_positive).mpr (by
      rw [mul_comm]
      exact (le_div_iff₀ (mul_pos hLower ha)).mp hScaleUpper)
  have hRadiusUpper : A / W.attained.scale ≤ a.scale :=
    (div_le_iff₀ W.attained.scale_positive).mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ ha).mp hScaleLower)
  have hDegree : (n : ℝ) ≤ Cdegree * a.scale ^ 2 := by
    have h : (n : ℝ) ≤ Q * K ^ 3 := by
      simpa only [n, Q, Nat.cast_mul, Nat.cast_ofNat] using rounded_degree_le D hξ hDensity hK.le hz
    refine h.trans ?_
    change Q * K ^ 3 ≤ Q * hi ^ 2 * a.scale ^ 2
    rw [hKcube, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg O.chart_pos.le p.price.1.le) hChartUpper 2) hQ
  have hPow : a.scale ^ N ≤ a.scale ^ (2*N) := by
    rw [mul_comm (2 : ℕ), pow_mul, pow_two]
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (one_le_pow₀ hScale : 1 ≤ a.scale ^ N) (pow_nonneg ha.le N))
  have hDenominator : lo ^ (2*N) * a.scale ^ N ≤ K ^ (3*N) := by
    rw [pow_mul K 3 N, hKcube, ← pow_mul]
    calc
      _ ≤ lo ^ (2*N) * a.scale ^ (2*N) := mul_le_mul_of_nonneg_left hPow (pow_nonneg hlo.le _)
      _ = (lo * a.scale) ^ (2*N) := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hlo.le ha.le) hChartLower _
  have hTail : bound (3*N) / K ^ (3*N) ≤ C / a.scale ^ N := calc
    _ ≤ max 0 (bound (3*N)) / K ^ (3*N) :=
      div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hK.le _)
    _ ≤ max 0 (bound (3*N)) / (lo ^ (2*N) * a.scale ^ N) :=
      div_le_div_of_nonneg_left (le_max_left _ _) (mul_pos (pow_pos hlo _) (pow_pos ha _)) hDenominator
    _ = Ctail / a.scale ^ N := by dsimp only [Ctail]; rw [div_div]
    _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg ha.le _)
  exact ⟨⟨hRadiusLower, hRadiusUpper⟩,
    hDegree.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg a.scale)),
    fun u => (W.exterior (3*N) u).trans (mul_le_mul_of_nonneg_right hTail (norm_nonneg u))⟩


end QG.Scalar.Binding.PrivateKineticBounds
