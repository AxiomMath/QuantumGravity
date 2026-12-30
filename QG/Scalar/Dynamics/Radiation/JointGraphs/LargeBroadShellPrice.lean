import QG.Scalar.Fields.Newton.Profiles.NewtonColourWindows
import QG.Scalar.Integration.Operations.DyadicClockMesh

/-! An operator norm bound for the dated shells in the finite middle prefix. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering Canonical.RadialDelay QG.Spectral
open private radialDyad_pos radialDyad_one_le radialDyad_tendsto
  from QG.Scalar.Integration.Operations.DyadicClockMesh
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- For sufficiently late stages and dyads, every dated shell in the first
`21 * j` indices has the same polynomial operator norm bound on the full carrier. -/
theorem broad_shell_operator_price {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {w : SplittingWindows N c},
      QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w → 25 ≤ w.d →
      ∀ {U}, NewtonColourWindows C R ρ w U →
        ∀ᶠ j : ℕ in atTop, ∀ i < 21 * j,
          ‖w.datedShell completedSectors (U (c.mass * (16 * r j))) i‖ ≤ (r j)^24 := by
  obtain ⟨K, hK, hForm⟩ := wickVertexDyadic_projectedWindow_annularBound C c R hρ hρ₀ hρ₁
  obtain ⟨jmin, _, hStage⟩ := wickVertexDyadic_graphStage_uniform 121 (zero_lt_one : 0 < (1 : ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop jmin] with j₀ hj₀
  intro W w hW hd U hU
  filter_upwards [radialDyad_tendsto.eventually_ge_atTop
    (K * (c.mass * 16) * 24 * (2 : ℝ)^w.d / c.hbar)] with j hj
  intro i hi
  let s := r (w.d + i)
  let ℓ := wickVertexDyadicStageLength (w.J i)
  let D := c.mass * (16 * r j)
  let e := c.hbar / (24 * s * ℓ)
  let B := wickVertexDyadic_clippedCountWeight completedSectors c.hbar s ℓ D
  let T := w.datedShell completedSectors (U D) i
  have hs : 0 < s := radialDyad_pos (w.d + i)
  have hℓ : 1 ≤ ℓ :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage i).1 (w.stage i).2).1
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hD : 0 ≤ D := mul_nonneg (mass_pos c).le (by positivity [radialDyad_pos j])
  have hħ := c.quantum
  have he : 0 < e := by dsimp only [e]; positivity
  have hCap : (w.cap i : ℝ) ≤ 2 * s^2 * (w.J i)^(-1/8 : ℝ) := by
    rw [hW.cap i, QG.Scalar.Integration.RegisteredSplitting.occupation, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    have hJ : 0 ≤ w.J i := (by norm_num : (0 : ℝ) ≤ 3).trans (w.stage i).1
    exact mul_le_mul_of_nonneg_left
      (Nat.floor_le (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hJ _))) (by norm_num)
  have hPrice : ℓ^121 * Real.sqrt ((w.cap i : ℝ) + 1) / s ≤ 1 := by
    have hJ : jmin ≤ w.J i := by
      rw [hW.index]
      exact hj₀.trans (Nat.cast_le.mpr (((hW.start _).mp (Nat.le_add_right _ _)).2))
    have hRadius : 2 ≤ s := by
      simpa only [s, r, pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (show 1 ≤ w.d + i by omega)
    exact hStage hRadius hJ (w.stage i).2 hCap
  have hClip (u : completedHilbert.E) : ‖B u‖ ≤ Real.sqrt (D/e) * ‖u‖ := by
    let G := (relativeEntry_countBandNumber (wickVertexDyadic_annulus s ℓ)
      (wickVertexDyadic_annulus_measurable s ℓ)).spectral completedSectors
    let E := (completedSectors.fock c.hbar).energy
    let f := wickVertexDyadic_annularWeightSymbol (D/e)
    have hSymbol (a : ℝ) : ‖f a‖ ≤ Real.sqrt (D/e) := by
      dsimp only [f, wickVertexDyadic_annularWeightSymbol]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (min_le_left _ _)
    have hBound := boundedNorm G (wickVertexDyadic_annularWeightSymbol_borel (D/e))
      (Real.sqrt_nonneg _) hSymbol
    change ‖G.bounded f (E.P (Iic D) u)‖ ≤ _
    exact ((G.bounded f).le_of_opNorm_le hBound _).trans
      (mul_le_mul_of_nonneg_left ((fromSpectral E).contract measurableSet_Iic u)
        (Real.sqrt_nonneg _))
  let δ := K * ℓ^120 * s⁻¹ * Real.sqrt ((w.cap i : ℝ) + 1)
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hCoeff : δ * (D/e) ≤ K * D * 24 * s / c.hbar := calc
    _ = (K * (ℓ^121 * Real.sqrt ((w.cap i : ℝ) + 1) / s)) *
        (D * 24 * s / c.hbar) := by
      dsimp only [δ, e]
      field_simp
    _ ≤ (K * 1) * (D * 24 * s / c.hbar) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPrice hK) (by positivity)
    _ = _ := by ring
  have hsBound : s ≤ (2 : ℝ)^w.d * (r j)^21 := by
    dsimp only [s, r]
    rw [pow_add, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hGrowth : K * D * 24 * s / c.hbar ≤ (r j)^24 := calc
    _ ≤ K * D * 24 * ((2 : ℝ)^w.d * (r j)^21) / c.hbar :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsBound (by positivity)) hħ.le
    _ = (K * (c.mass * 16) * 24 * (2 : ℝ)^w.d / c.hbar) * (r j)^22 := by
      dsimp only [D]
      ring
    _ ≤ r j * (r j)^22 := mul_le_mul_of_nonneg_right hj (by positivity [radialDyad_pos j])
    _ = (r j)^23 := by ring
    _ ≤ _ := pow_le_pow_right₀ (radialDyad_one_le j) (by norm_num)
  change ‖T‖ ≤ _
  refine T.opNorm_le_bound (by positivity [radialDyad_pos j]) fun v => ?_
  by_cases hv : T v = 0
  · rw [hv, norm_zero]
    positivity [radialDyad_pos j]
  have hEntry : ‖⟪T v, T v⟫_ℂ‖ ≤ δ * (‖B (T v)‖ * ‖B v‖) := by
    dsimp only [B, δ]
    rw [wickVertexDyadic_clippedCountWeight_norm completedSectors hħ hs hℓ₀,
      wickVertexDyadic_clippedCountWeight_norm completedSectors hħ hs hℓ₀]
    exact hForm hs hℓ (w.I i) (w.meets i) completedSectors hD
      (w.cap i) (w.F i) (w.bounded i) (U D i) (hU D hD i)
      (w.C₁ / s) (w.C₂ / s^2) (T v) v
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp
  calc
    ‖T v‖ * ‖T v‖ = ‖⟪T v, T v⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two]
    _ ≤ δ * (‖B (T v)‖ * ‖B v‖) := hEntry
    _ ≤ δ * ((Real.sqrt (D/e) * ‖T v‖) * (Real.sqrt (D/e) * ‖v‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (hClip (T v)) (hClip v) (norm_nonneg _) (by positivity)) hδ
    _ = (δ * (D/e)) * (‖T v‖ * ‖v‖) := by
      rw [show (Real.sqrt (D/e) * ‖T v‖) * (Real.sqrt (D/e) * ‖v‖) =
        (Real.sqrt (D/e))^2 * (‖T v‖ * ‖v‖) by ring, Real.sq_sqrt (div_nonneg hD he.le)]
      ring
    _ ≤ (r j)^24 * (‖T v‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_right (hCoeff.trans hGrowth) (by positivity)
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
