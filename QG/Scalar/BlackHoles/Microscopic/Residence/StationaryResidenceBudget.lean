import QG.Scalar.BlackHoles.Microscopic.Residence.HaarBasisResidence
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryDimensionBudget

/-! The original level dimension pays the simultaneous Haar test at the
squared half-budget used for stationary upper residence. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped ENNReal ComplexOrder

namespace QG.Scalar.Microscopic

/-- The squared norm allowance for the surviving upper column at cutoff. -/
def stationaryResidenceThreshold (R : ℝ) : ℝ :=
  (R ^ (-Real.log (Real.log R)) / 2) ^ 2

private theorem stationaryResidenceThreshold_mem {R : ℝ} (hR : 1 ≤ R)
    (hlog : 1 ≤ Real.log R) : stationaryResidenceThreshold R ∈ Ioc 0 1 := by
  have h₀ : 0 < R := zero_lt_one.trans_le hR
  have hpow : R ^ (-Real.log (Real.log R)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hR (neg_nonpos.mpr (Real.log_nonneg hlog))
  constructor
  · exact pow_pos (div_pos (Real.rpow_pos_of_pos h₀ _) (by norm_num)) _
  · exact (pow_le_pow_left₀ (by positivity) (show R ^ (-Real.log (Real.log R)) / 2 ≤
        (1 : ℝ) by linarith) 2).trans (by norm_num)

private theorem stationaryResidenceThreshold_pow_four {R : ℝ} (hR : 0 < R) :
    stationaryResidenceThreshold R ^ 4 =
      Real.exp (-(8 * (Real.log (Real.log R) * Real.log R))) / 256 := by
  calc
    _ = (R ^ (-Real.log (Real.log R))) ^ (8 : ℕ) / 256 := by
      unfold stationaryResidenceThreshold
      ring
    _ = _ := by
      rw [← Real.rpow_mul_natCast hR.le, Real.rpow_def_of_pos hR]
      norm_num
      ring

private theorem stationaryResidence_exp_budget {D R t q : ℝ} (hD : 0 ≤ D) (hR : 0 < R)
    (ht : 0 ≤ t) (hbudget : 128 * R ^ q ≤ D * t ^ 2) :
    D * Real.exp (-D * t / 8) ≤ R ^ (-q) := by
  let x := D * t / 8
  have hx : 0 ≤ x := by positivity
  have hquad : x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.quadratic_le_exp_of_nonneg hx
    linarith only [h, hx]
  have hscaled : (D * Real.exp (-x)) * (D * t ^ 2) ≤ 128 := by
    calc
      _ = 128 * ((x ^ 2 / 2) * Real.exp (-x)) := by dsimp only [x]; ring
      _ ≤ 128 * (Real.exp x * Real.exp (-x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hquad (Real.exp_pos _).le) (by norm_num)
      _ = 128 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have h := (mul_le_mul_of_nonneg_left hbudget
    (mul_nonneg hD (Real.exp_pos (-x)).le)).trans hscaled
  have h' : (D * Real.exp (-x)) * R ^ q ≤ 1 := by nlinarith only [h]
  have hpos := Real.rpow_pos_of_pos hR q
  rw [show -D * t / 8 = -x by dsimp only [x]; ring]
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]
  simpa only [mul_comm (R ^ q)] using h'

/-- The same floored level dimension used for the original mixer pays the
squared rapid tolerance times a fixed positive fraction and any fixed
inverse power of the scale, uniformly above the stipulated mass floor. -/
theorem eventually_stationaryResidence_dimension_budget_power {ρ a α : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) (hα : 0 < α)
    {fraction : ℝ} (hfraction : 0 < fraction) (hfraction₁ : fraction ≤ 1)
    {p : ℝ} (hp₀ : 0 ≤ p) (q : ℝ) :
    ∀ᶠ j in atTop, ∀ s : IdleLaw.Setting, s.1 = j → ∀ (d : Mesh s) (m : ℕ),
      ρ ≤ d.rate → a * r j ^ α ≤ mass s m →
      0 < dimension d m ∧ r s.1 ^ (-p) * (fraction * stationaryResidenceThreshold (r s.1)) ∈ Ioc 0 1 ∧
        (dimension d m : ℝ) *
          Real.exp (-(dimension d m : ℝ) * (r s.1 ^ (-p) * (fraction * stationaryResidenceThreshold (r s.1))) / 8) ≤
          r s.1 ^ (-q) := by
  let c := ρ * a ^ 2
  let b := max (q + 2 * p) 0
  let K := 128 / fraction ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlog := (Real.tendsto_log_atTop.comp hR).eventually_ge_atTop 1
  have hsmall := hR.eventually ((isLittleO_log_rpow_rpow_atTop 2 hα).bound
    (show 0 < c / 16 by positivity))
  have hlarge := ((tendsto_rpow_atTop hα).comp hR).eventually_ge_atTop
    (2 * Real.log 512 / c)
  have hdim := eventually_stationaryDimension_polynomial (K := K ^ 2)
    (p := 2 * b) hρ ha hα (sq_nonneg K) (by positivity)
  filter_upwards [hlog, hsmall, hlarge, hdim] with j hlog hsmall hlarge hdim s hs d m hrate hmass
  rw [hs]
  let R := r j
  let t := stationaryResidenceThreshold R
  let D : ℝ := dimension d m
  let Y := R ^ α
  have hR₁ : 1 ≤ R := by unfold R r; exact one_le_pow₀ (by norm_num)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  have ht := stationaryResidenceThreshold_mem hR₁ hlog
  have hY : 1 ≤ Y := Real.one_le_rpow hR₁ hα.le
  have hY₀ : 0 ≤ Y := zero_le_one.trans hY
  have hlog₀ : 0 < Real.log R := zero_lt_one.trans_le hlog
  obtain ⟨hD, hpoly⟩ := hdim s hs d m hrate hmass
  have hD₀ : 0 ≤ D := Nat.cast_nonneg _
  have hn : 0 < dimension d m := Nat.cast_pos.mp (by linarith only [hD] : (0 : ℝ) < dimension d m)
  have hfractiont : fraction * t ∈ Ioc 0 1 :=
    ⟨mul_pos hfraction ht.1, (mul_le_of_le_one_left ht.1.le hfraction₁).trans ht.2⟩
  have hpow : R ^ (-p) * (fraction * t) ∈ Ioc 0 1 :=
    ⟨mul_pos (Real.rpow_pos_of_pos hR₀ _) hfractiont.1,
      (mul_le_of_le_one_left hfractiont.1.le
        (Real.rpow_le_one_of_one_le_of_nonpos hR₁ (neg_nonpos.mpr hp₀))).trans hfractiont.2⟩
  refine ⟨hn, hpow, ?_⟩
  have hfloor := Nat.lt_floor_add_one (Real.exp (d.rate * mass s m ^ 2))
  change Real.exp (d.rate * mass s m ^ 2) < D + 1 at hfloor
  have hsize : Real.exp (d.rate * mass s m ^ 2) / 2 ≤ D := by linarith only [hfloor, hD]
  have hexp : c * Y ≤ d.rate * mass s m ^ 2 := calc
    _ ≤ c * Y ^ 2 := mul_le_mul_of_nonneg_left
      (by nlinarith only [mul_nonneg hY₀ (sub_nonneg.mpr hY)]) hc.le
    _ = ρ * (a * Y) ^ 2 := by dsimp [c]; ring
    _ ≤ ρ * mass s m ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ha.le hY₀) hmass 2) hρ.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hrate (sq_nonneg _)
  have hlogSq : Real.log R ^ 2 ≤ (c / 16) * Y := by
    change ‖Real.log R ^ (2 : ℝ)‖ ≤ c / 16 * ‖Y‖ at hsmall
    rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hY₀] at hsmall
    exact hsmall
  have hlogProd : Real.log (Real.log R) * Real.log R ≤ Real.log R ^ 2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos hlog₀]) hlog₀.le
  have hconst : Real.log 512 ≤ c * Y / 2 := by
    change 2 * Real.log 512 / c ≤ Y at hlarge
    have := (div_le_iff₀ hc).mp hlarge
    linarith only [this]
  let z := 8 * (Real.log (Real.log R) * Real.log R)
  have hl : Real.log 512 + z ≤ c * Y := by
    dsimp [z]
    linarith only [hlogProd, hlogSq, hconst]
  have hd' : 256 * Real.exp z ≤ D := calc
    _ = Real.exp (Real.log 512 + z) / 2 := by rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
    _ ≤ Real.exp (d.rate * mass s m ^ 2) / 2 :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (hl.trans hexp)) (by norm_num)
    _ ≤ _ := hsize
  have ht' : 1 ≤ D * t ^ 4 := calc
    _ = (256 * Real.exp z) * t ^ 4 := by
      rw [show t ^ 4 = Real.exp (-z) / 256 from stationaryResidenceThreshold_pow_four hR₀]
      symm
      calc
        _ = Real.exp (z + -z) := by rw [Real.exp_add]; ring
        _ = _ := by rw [add_neg_cancel, Real.exp_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_right hd' (by positivity)
  have hpoly' : (K * R ^ b) ^ 2 ≤ D := by
    have he : (K * R ^ b) ^ 2 = K ^ 2 * R ^ (2 * b) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hR₀.le]
      norm_num [mul_comm b 2]
    rwa [he]
  have hsq : (K * R ^ b) ^ 2 ≤ (D * t ^ 2) ^ 2 := calc
    _ ≤ D := hpoly'
    _ ≤ D * (D * t ^ 4) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht' hD₀
    _ = _ := by ring
  have hbudgetP := (sq_le_sq₀ (by positivity : 0 ≤ K * R ^ b)
    (show 0 ≤ D * t ^ 2 by positivity)).mp hsq
  have hb : K * R ^ (q + 2 * p) ≤ D * t ^ 2 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR₁ (le_max_left (q + 2 * p) 0))
      hK.le).trans hbudgetP
  have hbase : 128 * R ^ (q + 2 * p) ≤ D * (fraction * t) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hb (sq_nonneg fraction)
    have hK' : fraction ^ 2 * K = 128 := by
      dsimp [K]
      field_simp
    calc
      _ = (fraction ^ 2 * K) * R ^ (q + 2 * p) := by rw [hK']
      _ ≤ fraction ^ 2 * (D * t ^ 2) := by rwa [← mul_assoc] at h
      _ = _ := by ring
  have hbudget : 128 * R ^ q ≤ D * (R ^ (-p) * (fraction * t)) ^ 2 := calc
    _ = (R ^ (-p)) ^ 2 * (128 * R ^ (q + 2 * p)) := by
      rw [← Real.rpow_mul_natCast hR₀.le]
      push_cast
      rw [mul_left_comm, ← Real.rpow_add hR₀, show -p * 2 + (q + 2 * p) = q by ring]
    _ ≤ (R ^ (-p)) ^ 2 * (D * (fraction * t) ^ 2) :=
      mul_le_mul_of_nonneg_left hbase (sq_nonneg _)
    _ = _ := by ring
  exact stationaryResidence_exp_budget hD₀ hR₀ hpow.1.le hbudget

/-- The physical tolerance at any fixed positive fraction. -/
theorem eventually_stationaryResidence_dimension_budget_scaled {ρ a α : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) (hα : 0 < α)
    {fraction : ℝ} (hfraction : 0 < fraction) (hfraction₁ : fraction ≤ 1) (q : ℝ) :
    ∀ᶠ j in atTop, ∀ s : IdleLaw.Setting, s.1 = j → ∀ (d : Mesh s) (m : ℕ),
      ρ ≤ d.rate → a * r j ^ α ≤ mass s m →
      0 < dimension d m ∧ fraction * stationaryResidenceThreshold (r s.1) ∈ Ioc 0 1 ∧
        (dimension d m : ℝ) *
          Real.exp (-(dimension d m : ℝ) * (fraction * stationaryResidenceThreshold (r s.1)) / 8) ≤
          r s.1 ^ (-q) := by
  simpa only [neg_zero, Real.rpow_zero, one_mul] using
    eventually_stationaryResidence_dimension_budget_power hρ ha hα hfraction hfraction₁
      (p := 0) le_rfl q

/-- The physical squared residence allowance, at its full value. -/
theorem eventually_stationaryResidence_dimension_budget {ρ a α : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) (hα : 0 < α) (q : ℝ) :
    ∀ᶠ j in atTop, ∀ s : IdleLaw.Setting, s.1 = j → ∀ (d : Mesh s) (m : ℕ),
      ρ ≤ d.rate → a * r j ^ α ≤ mass s m →
      0 < dimension d m ∧ stationaryResidenceThreshold (r s.1) ∈ Ioc 0 1 ∧
        (dimension d m : ℝ) *
          Real.exp (-(dimension d m : ℝ) * stationaryResidenceThreshold (r s.1) / 8) ≤
          r s.1 ^ (-q) := by
  simpa only [one_mul] using eventually_stationaryResidence_dimension_budget_scaled hρ ha hα
    (fraction := 1) (by norm_num) le_rfl q

/-- The simultaneous bad event at cutoff under the original Haar mixer.
The effect and normalized trace are inputs after fixing the other mixers. -/
theorem eventually_stationaryResidence_haar_budget {ρ a α : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) (hα : 0 < α) (q : ℝ) :
    ∀ᶠ j in atTop, ∀ s : IdleLaw.Setting, s.1 = j → ∀ (d : Mesh s) (m : ℕ),
    ρ ≤ d.rate → a * r j ^ α ≤ mass s m →
    ∀ (A : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ),
    A.PosSemidef → (1 - A).PosSemidef →
    A.trace.re / (dimension d m : ℝ) ≤ stationaryResidenceThreshold (r s.1) / 8 →
    (levelMixerHaar (dimension d m))
        {u | ∃ i, stationaryResidenceThreshold (r s.1) < haarBasisDiagonal A u i} ≤
      ENNReal.ofReal (r s.1 ^ (-q)) := by
  filter_upwards [eventually_stationaryResidence_dimension_budget hρ ha hα q] with
    j hj s hs d m hrate hmass A hA hI htrace
  obtain ⟨hn, ht, hd⟩ := hj s hs d m hrate hmass
  refine (haarBasisDiagonal_all_tail_of_normalizedTrace hn A hA hI ⟨ht.1.le, ht.2⟩ htrace).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hd

/-- The bound applies to the physical upper-column norms once their squares
are bounded by the corresponding diagonals of the first-zero effect. -/
theorem eventually_stationaryResidence_norm_budget {ρ a α : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) (hα : 0 < α) (q : ℝ) :
    ∀ᶠ j in atTop, ∀ s : IdleLaw.Setting, s.1 = j → ∀ (d : Mesh s) (m : ℕ),
    ρ ≤ d.rate → a * r j ^ α ≤ mass s m →
    ∀ (A : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ),
    A.PosSemidef → (1 - A).PosSemidef →
    A.trace.re / (dimension d m : ℝ) ≤ stationaryResidenceThreshold (r s.1) / 8 →
    ∀ upperNorm : LevelMixer (dimension d m) → Fin (dimension d m) → ℝ,
    (∀ u i, upperNorm u i ^ 2 ≤ haarBasisDiagonal A u i) →
    (levelMixerHaar (dimension d m))
        {u | ∃ i, r s.1 ^ (-Real.log (Real.log (r s.1))) / 2 < upperNorm u i} ≤
      ENNReal.ofReal (r s.1 ^ (-q)) := by
  filter_upwards [eventually_stationaryResidence_haar_budget hρ ha hα q] with
    j hj s hs d m hrate hmass A hA hI htrace upperNorm hupper
  apply (measure_mono ?_).trans (hj s hs d m hrate hmass A hA hI htrace)
  intro u hu
  obtain ⟨i, hi⟩ := hu
  refine ⟨i, ?_⟩
  have hR : 0 ≤ r s.1 := by unfold r; positivity
  have hbase : 0 ≤ r s.1 ^ (-Real.log (Real.log (r s.1))) / 2 :=
    div_nonneg (Real.rpow_nonneg hR _) (by norm_num)
  exact (pow_lt_pow_left₀ hi hbase (by norm_num : (2 : ℕ) ≠ 0)).trans_le (hupper u i)

end QG.Scalar.Microscopic
