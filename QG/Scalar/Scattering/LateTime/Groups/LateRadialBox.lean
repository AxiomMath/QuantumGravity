import QG.Scalar.Scattering.LateTime.Waves.LateTrialJetPrice

/-! First radial jets with bounded spectator and active momenta and a prescribed mass floor. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

/-- A representative supported in the two momentum balls and the stated mass interval. -/
def LateRadialBox (ϑ : Cutoff) (m n : ℕ)
    (U : Spins (2+m) → RadialProductL2 (activeSpectatorRestMeasure m n)) (μ D : ℝ) : Prop :=
  ∀ i, ∀ᵐ z ∂activeSpectatorRestMeasure m n, ∃ f : ℝ → ℂ,
    ContDiff ℝ 1 f ∧ ⇑(radialSection (U i) z) =ᵐ[volume] f ∧
    ∀ y, (f y ≠ 0 → ‖z.1‖ ≤ 1 ∧ ‖z.2.1‖ ≤ 1 ∧ massAt ϑ y ∈ Icc μ 1) ∧
      ‖f y‖ ≤ D ∧ ‖deriv f y‖ ≤ D

private theorem lateRadialBox_length {μ : ℝ} (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    2 - Real.log μ ≤ 3 / μ^2 := by
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hμ.1)
  rw [Real.log_inv] at hlog
  have hs : μ^2 ≤ μ := by rw [pow_two]; exact mul_le_of_le_one_left hμ.1.le hμ.2
  have h₀ : 1 ≤ 1 / μ^2 := (le_div_iff₀ (pow_pos hμ.1 _)).mpr (by simpa using hs.trans hμ.2)
  have h₁ : μ⁻¹ ≤ 1 / μ^2 := by
    rw [← one_div μ]
    exact one_div_le_one_div_of_le (pow_pos hμ.1 _) hs
  rw [show 3 / μ^2 = 1 / μ^2 + 1 / μ^2 + 1 / μ^2 by ring]
  linarith

/-- The jet price is uniform in the band width and costs seven inverse powers of the mass floor. -/
theorem late_radial_box_price (ϑ : Cutoff) (m n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {μ D : ℝ}, μ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D →
      ∀ U, LateRadialBox ϑ m n U μ D → LateRadialJets ϑ m n U (C * D / μ^7) := by
  obtain ⟨K, hK, hcut⟩ := late_cutoff_price ϑ
  let ν := activeSpectatorRestMeasure m n
  let S : Set (ActiveSpectatorRestBase m n) :=
    Metric.closedBall (0 : Shell n) 1 ×ˢ (Metric.closedBall (0 : Space3) 1 ×ˢ univ)
  have hS : MeasurableSet S := measurableSet_closedBall.prod (measurableSet_closedBall.prod .univ)
  have hSfinite : ν S ≠ ∞ := by
    let : IsFiniteMeasure (occupationRestMeasure m) := finite_occupationRestMeasure m
    let : SFinite ((volume : Measure Space3).prod (occupationRestMeasure m)) := Measure.prod.instSFinite
    dsimp only [ν, S, activeSpectatorRestMeasure]
    rw [Measure.prod_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne
      (ENNReal.mul_ne_top measure_closedBall_lt_top.ne (measure_ne_top _ _))
  let E := Real.sqrt (1 + Real.exp (2 : ℝ)^2)
  let J := 1 + E/(Real.exp (-2 : ℝ))^2 + 2*E
  let P := 3 * (52*K*J^3)^2 * ((Fintype.card (Spins (2+m)) : ℝ) * ν.real S)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hE : 0 < E := by dsimp only [E]; positivity
  refine ⟨Real.sqrt P, Real.sqrt_nonneg _, ?_⟩
  intro μ D hμ hD U hU
  let a := Real.log μ - Real.log ϑ.massUnit
  let b := -Real.log ϑ.massUnit
  let massFloor := μ * Real.exp (-2 : ℝ)
  let M : ActiveSpectatorRestBase m n → ℝ := S.indicator (fun _ => D)
  have hfloor : 0 < massFloor := mul_pos hμ.1 (Real.exp_pos _)
  have hmexp (y : ℝ) : massAt ϑ y = Real.exp (y + Real.log ϑ.massUnit) := by
    rw [massAt, Real.exp_add, Real.exp_log ϑ.massUnit_pos, mul_comm]
  have haMass : massAt ϑ a = μ := by
    rw [hmexp, show a + Real.log ϑ.massUnit = Real.log μ by dsimp only [a]; ring,
      Real.exp_log hμ.1]
  have hbMass : massAt ϑ b = 1 := by
    rw [hmexp, show b + Real.log ϑ.massUnit = 0 by dsimp only [b]; ring, Real.exp_zero]
  have hmasslow : massAt ϑ (a-2) = massFloor := by
    rw [massAt, sub_eq_add_neg, Real.exp_add, ← mul_assoc, ← massAt, haMass]
  have hmasshigh : massAt ϑ (b+2) = Real.exp 2 := by
    rw [massAt, Real.exp_add, ← mul_assoc, ← massAt, hbMass, one_mul]
  have hmono : StrictMono (massAt ϑ) := fun _ _ h =>
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h) ϑ.massUnit_pos
  have hMsq : (fun z => M z ^ 2) = S.indicator (fun _ => D^2) := by
    funext z
    by_cases hz : z ∈ S <;> simp [M, hz]
  have hMi : Integrable (fun z => M z ^ 2) ν := by
    rw [hMsq]
    exact (integrableOn_const hSfinite).integrable_indicator hS
  have hMint : (∫ z, M z ^ 2 ∂activeSpectatorRestMeasure m n) = ν.real S * D^2 := by
    change (∫ z, M z ^ 2 ∂ν) = _
    rw [hMsq, integral_indicator hS, setIntegral_const, smul_eq_mul]
  have hzS (z : ActiveSpectatorRestBase m n) : z ∈ S ↔ ‖z.1‖ ≤ 1 ∧ ‖z.2.1‖ ≤ 1 := by
    simp [S, Metric.mem_closedBall]
  have hband (i : Spins (2+m)) : LateRadialBand ϑ (fun z => z.2.1) a b massFloor E M (U i) := by
    refine ⟨hMi, ?_⟩
    filter_upwards [hU i] with z hz
    obtain ⟨f, hf, hrep, hbox⟩ := hz
    refine ⟨indicator_nonneg (fun _ _ => hD) _, f, hf, hrep, ?_, ?_⟩
    · intro y hy
      by_contra hne
      have hm := ((hbox y).1 hne).2.2
      apply hy
      constructor
      · exact hmono.le_iff_le.mp (haMass.symm ▸ hm.1)
      · exact hmono.le_iff_le.mp (hbMass.symm ▸ hm.2)
    · by_cases hzin : z ∈ S
      · have hp := ((hzS z).mp hzin).2
        right
        intro y hy
        have hlo : massFloor ≤ massAt ϑ y := hmasslow ▸ hmono.monotone hy.1
        have hhi : massAt ϑ y ≤ Real.exp 2 := hmasshigh ▸ hmono.monotone hy.2
        refine ⟨hlo, Real.sqrt_le_sqrt (add_le_add
          (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hp 2)
          (pow_le_pow_left₀ (massAt_pos ϑ _).le hhi 2)), ?_, ?_⟩
        · simpa only [M, indicator_of_mem hzin] using (hbox y).2.1
        · simpa only [M, indicator_of_mem hzin] using (hbox y).2.2
      · left
        funext y
        by_contra hy
        have h := (hbox y).1 hy
        exact hzin ((hzS z).mpr ⟨h.1, h.2.1⟩)
  refine ⟨by positivity [hμ.1], a, b, massFloor, E, K, fun _ => M, hfloor, hE, hK, hcut, hband, ?_⟩
  have hsq : μ^2 ≤ 1 := pow_le_one₀ hμ.1.le hμ.2
  have hJ : 1 + E/massFloor^2 + 2*E ≤ J/μ^2 := by
    dsimp only [massFloor, J]
    rw [mul_pow, mul_comm (μ^2), ← div_div, add_div, add_div]
    exact add_le_add (add_le_add (le_div_self zero_le_one (pow_pos hμ.1 2) hsq) le_rfl)
      (le_div_self (by positivity) (pow_pos hμ.1 2) hsq)
  have hlog := Real.log_nonpos hμ.1.le hμ.2
  have hvol : volume.real (Icc (a-1) (b+1)) = 2 - Real.log μ := by
    rw [Real.volume_real_Icc_of_le (by dsimp only [a, b]; linarith)]
    dsimp only [a, b]
    ring
  have hnonneg : 0 ≤ 2 - Real.log μ := by linarith
  have hν : 0 ≤ ν.real S := measureReal_nonneg
  simp only [hvol, hMint, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    _ ≤ (3/μ^2) * (52*K*(J/μ^2)^3)^2 *
        ((Fintype.card (Spins (2+m)) : ℝ) * (ν.real S * D^2)) := by
      gcongr
      exact lateRadialBox_length hμ
    _ = _ := by
      rw [div_pow (Real.sqrt P * D), mul_pow (Real.sqrt P) D, Real.sq_sqrt hP]
      dsimp only [P]
      ring

end QG.Scalar.Scattering
