import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSymbol
import QG.Canonical.PilotSettings

/-! The literal launch at the center of the selected angular disk. -/

noncomputable section
open WithLp Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel
open QG.Canonical

set_option autoImplicit false

private theorem exists_unit_tangent {n : Space3} (hn : ‖n‖ = 1) :
    ∃ u : Space3, ‖u‖ = 1 ∧ ⟪n, u⟫_ℝ = 0 := by
  have hx : ∃ i : Axis, grazingCross n (axis i) ≠ 0 := by
    by_contra! hz
    have h₀ := congrArg (fun x : Space3 => x 2) (hz 0)
    have h₁ := congrArg (fun x : Space3 => x 1) (hz 0)
    have h₂ := congrArg (fun x : Space3 => x 2) (hz 1)
    have hn₁ : n 1 = 0 := by
      simpa [grazingCross_apply, axis, Null.crossMatrix, Fin.sum_univ_three] using h₀
    have hn₂ : n 2 = 0 := by
      simpa [grazingCross_apply, axis, Null.crossMatrix, Fin.sum_univ_three] using h₁
    have hn₀ : n 0 = 0 := by
      simpa [grazingCross_apply, axis, Null.crossMatrix, Fin.sum_univ_three] using h₂
    have he : n = 0 := by
      ext i
      fin_cases i <;> assumption
    simp [he] at hn
  obtain ⟨i, hi⟩ := hx
  refine ⟨grazingUnitRadius (grazingCross n (axis i)), grazingUnitRadius_norm hi, ?_⟩
  rw [grazingUnitRadius, real_inner_smul_right, grazingCross_left, mul_zero]

private def pilotGrazingPair (D : PilotSettings.Design) (O : Null.Disk)
    (b K : ℝ) (u : Space3) (w : ℝ) : Space3 × Space3 :=
  let s := D.grazingSine ^ 2 * w
  ((b - D.depth * w) • O.center,
    K • ((-Real.sqrt (1 - s)) • O.center + Real.sqrt s • u))

private theorem pilotGrazingPair_spec (D : PilotSettings.Design) (O : Null.Disk)
    {b K : ℝ} {N : ℕ} (hr : 0 < b - D.depth / N) (hK : 0 < K)
    (hs : D.grazingSine ^ 2 / N < 1) {u : Space3} (hu : ‖u‖ = 1)
    (hnu : ⟪O.center, u⟫_ℝ = 0) :
    let a := pilotGrazingPair D O b K u (N : ℝ)⁻¹
    a.1 = (b - D.depth / N) • O.center ∧
      0 < ‖a.1‖ ∧ b - ‖a.1‖ = D.depth / N ∧ ‖a.2‖ = K ∧ ⟪a.1, a.2⟫_ℝ < 0 ∧
      1 - (⟪a.1, a.2⟫_ℝ / (‖a.1‖ * K)) ^ 2 = D.grazingSine ^ 2 / N ∧
      StationPlacement.direction a.1 = O.center := by
  let r := b - D.depth / N
  let s := D.grazingSine ^ 2 / N
  let a := Real.sqrt (1 - s)
  let q := Real.sqrt s
  let y : Space3 := r • O.center
  let v : Space3 := (-a) • O.center + q • u
  let p : Space3 := K • v
  have hsa : 0 ≤ s := by dsimp [s]; positivity
  have ha : 0 < a := Real.sqrt_pos.2 (sub_pos.2 hs)
  have haq : a ^ 2 + q ^ 2 = 1 := by
    dsimp [a,q]
    rw [Real.sq_sqrt (sub_nonneg.2 hs.le), Real.sq_sqrt hsa]
    ring
  have hyv : ‖y‖ = r := by dsimp only [y]; rw [norm_smul, Real.norm_of_nonneg hr.le, O.unit, mul_one]
  have hnv : ⟪O.center, v⟫_ℝ = -a := by
    dsimp only [v]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hnu, mul_zero, add_zero, real_inner_self_eq_norm_sq, O.unit, one_pow, mul_one]
  have hvSq : ‖v‖ ^ 2 = 1 := by
    dsimp only [v]
    rw [norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, O.unit, hu, mul_one, abs_neg, sq_abs,
      real_inner_smul_left, real_inner_smul_right, hnu, mul_zero, add_zero]
    linarith
  have hv : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
  have hp : ‖p‖ = K := by dsimp only [p]; rw [norm_smul, Real.norm_of_nonneg hK.le, hv, mul_one]
  have hyp : ⟪y,p⟫_ℝ = r * K * (-a) := by
    dsimp only [y, p]
    rw [real_inner_smul_left, real_inner_smul_right, hnv]; ring
  change y = _ ∧ 0 < ‖y‖ ∧ b - ‖y‖ = _ ∧ ‖p‖ = _ ∧ ⟪y,p⟫_ℝ < 0 ∧
    (1 - (⟪y,p⟫_ℝ / (‖y‖ * K)) ^ 2 = D.grazingSine ^ 2 / N) ∧
    StationPlacement.direction y = O.center
  refine ⟨rfl, by rwa [hyv], ?_, hp, ?_, ?_, ?_⟩
  · rw [hyv]; dsimp [r]; ring
  · rw [hyp]; exact mul_neg_of_pos_of_neg (mul_pos hr hK) (neg_neg_of_pos ha)
  · rw [hyp, hyv, mul_div_cancel_left₀ _ (mul_pos hr hK).ne', neg_sq]
    dsimp [a]
    rw [Real.sq_sqrt (sub_nonneg.2 hs.le), sub_sub_cancel]
  · rw [StationPlacement.direction, hyv]
    dsimp only [y]
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- Exact initial data, including the tangent construction at the selected disk center. -/
theorem exists_pilotGrazingLaunch (D : PilotSettings.Design) (O : Null.Disk)
    {b K : ℝ} {N : ℕ} (hr : 0 < b - D.depth / N) (hK : 0 < K)
    (hs : D.grazingSine ^ 2 / N < 1) :
    ∃ y p : Space3,
      y = (b - D.depth / N) • O.center ∧
      0 < ‖y‖ ∧ b - ‖y‖ = D.depth / N ∧ ‖p‖ = K ∧ ⟪y, p⟫_ℝ < 0 ∧
      1 - (⟪y, p⟫_ℝ / (‖y‖ * K)) ^ 2 = D.grazingSine ^ 2 / N ∧
      StationPlacement.direction y = O.center := by
  obtain ⟨u,hu,hnu⟩ := exists_unit_tangent O.unit
  exact ⟨_,_,pilotGrazingPair_spec D O hr hK hs hu hnu⟩

/-- A single family of exact unit-carrier launches approaches the inward rim germ. -/
theorem eventually_pilotGrazingLaunch_near (D : PilotSettings.Design) (O : Null.Disk)
    {b ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ) :
    ∀ᶠ N : ℕ in atTop, ∃ y p : Space3,
      ((0 : ℝ),y,p) ∈ Metric.ball (0,b • O.center,-O.center) ρ ∧
      y = (b - D.depth / N) • O.center ∧
      0 < ‖y‖ ∧ b - ‖y‖ = D.depth / N ∧ ‖p‖ = 1 ∧ ⟪y,p⟫_ℝ < 0 ∧
      1 - (⟪y,p⟫_ℝ / ‖y‖) ^ 2 = D.grazingSine ^ 2 / N ∧
      StationPlacement.direction y = O.center := by
  obtain ⟨u,hu,hnu⟩ := exists_unit_tangent O.unit
  let A (w : ℝ) : ℝ × Space3 × Space3 := (0,pilotGrazingPair D O b 1 u w)
  have hCont : Continuous A := by unfold A pilotGrazingPair; fun_prop
  have hInv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hA : A 0 = (0,b • O.center,-O.center) := by simp [A,pilotGrazingPair]
  have hNear : ∀ᶠ N : ℕ in atTop, A (N : ℝ)⁻¹ ∈ Metric.ball (A 0) ρ :=
    (hCont.continuousAt.tendsto.comp hInv).eventually (Metric.ball_mem_nhds _ hρ)
  have hDepth : Tendsto (fun N : ℕ => b - D.depth / N) atTop (𝓝 b) := by
    simpa only [div_eq_mul_inv, mul_zero, sub_zero] using
      tendsto_const_nhds.sub (hInv.const_mul D.depth)
  have hSine : Tendsto (fun N : ℕ => D.grazingSine ^ 2 / N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul (D.grazingSine ^ 2)
  filter_upwards [hNear, hDepth.eventually (Ioi_mem_nhds hb),
    hSine.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with N hN hd hs
  rw [hA] at hN
  let a := pilotGrazingPair D O b 1 u (N : ℝ)⁻¹
  refine ⟨a.1,a.2,hN,?_⟩
  have h := pilotGrazingPair_spec D O hd zero_lt_one hs hu hnu
  change a.1 = _ ∧ 0 < ‖a.1‖ ∧ _ at h
  simpa only [mul_one] using h

end QG.Scalar.Laboratory.NativePilotAdmission
