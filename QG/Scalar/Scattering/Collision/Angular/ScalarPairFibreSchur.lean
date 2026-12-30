import QG.Scalar.Scattering.Collision.Angular.ScalarPairEdgeSchur

/-! The two-sided Schur estimate for the all-scalar entry of the actual pair kernel. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

local instance scalarPairFibreFiniteMeasure : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem scalarPair_rest_angle {P : Four} (hP : P ∈ futureCone)
    (a b : Angle) (i j : Spins 2) (hi : allScalar i) (hj : allScalar j) :
    pairCos (boostedRestPair P a) (boostedRestPair P b) i j = ⟪a.val, b.val⟫_ℝ := by
  have hi₀ : lead i = 0 := by simp [lead, hi 0]
  have hj₀ : lead j = 0 := by simp [lead, hj 0]
  rw [pairCos_boostedRestPair P hP, hi₀, hj₀]
  simp only [ite_true]

private theorem scalarChargePairEntry_eq_zero_of_small_scale (A : CollisionData) (c : Constants)
    {P : Four} (hP : P ∈ futureCone) (a b : Angle) (i j : Spins 2)
    (hi : allScalar i) (hj : allScalar j)
    (hsmall : c.G * invariantMass P ^ 2 / c.hbar ≤ A.edge / 2) :
    scalarChargePairEntry A c (boostedRestPair P a) (boostedRestPair P b) i j = 0 := by
  let t := c.G * invariantMass P ^ 2 / c.hbar
  let r := (1 - ⟪a.val, b.val⟫_ℝ) / 2
  have ht : 0 < t := div_pos (mul_pos c.gravity (pow_pos (invariantMass_pos_of_future P hP) 2))
    c.quantum
  have hd : 0 ≤ r * (1 - r) := (angle_fraction a b).2.1
  have hw : t * Real.sqrt (1 - r * (1 - r)) ≤ A.edge / 2 :=
    (mul_le_of_le_one_right ht.le (Real.sqrt_le_one.mpr (by linarith))).trans hsmall
  have hz : 2 * (t * Real.sqrt (1 - r * (1 - r)) / A.edge) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ A.small.2.1, one_mul]
    linarith
  unfold scalarChargePairEntry scalarPairArgs
  rw [ite_eq_left (show allScalar i ∧ allScalar j from ⟨hi, hj⟩)]
  dsimp only
  rw [total_boostedRestPair P hP a, scalarPair_rest_angle hP a b i j hi hj]
  rw [CollisionData.zeta, A.step.2.1 _ hz, sub_zero, sub_self, zero_mul, zero_mul,
    Complex.ofReal_zero]

/-- At small invariant scale both scalar Schur integrals share the edge-term
bound for every scalar entry and both collision prescriptions. -/
theorem scalar_pairKernel_fibre_rows_small (A : CollisionData) (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ futureCone,
      let t := c.G * invariantMass P ^ 2 / c.hbar
      t ∈ Ioc (0 : ℝ) (min 1 (A.edge / 2)) →
      ∀ (full : Bool) (i j : Spins 2), allScalar i → allScalar j → ∀ a : Angle,
        (∫⁻ b, ‖pairKernel A c full (boostedRestPair P a) (boostedRestPair P b) i j‖ₑ
          ∂phaseTwo) ≤ ENNReal.ofReal (C * t * (1 + Real.log (2 / t)) ^ 6) ∧
        (∫⁻ b, ‖pairKernel A c full (boostedRestPair P b) (boostedRestPair P a) i j‖ₑ
          ∂phaseTwo) ≤ ENNReal.ofReal (C * t * (1 + Real.log (2 / t)) ^ 6) := by
  obtain ⟨C, hC, hedge⟩ := scalarEdgePairValue_angular_integral_small A
  refine ⟨C, hC, ?_⟩
  intro P hP t ht full i j hi hj a
  have hnorm (v w : Angle) :
      ‖pairKernel A c full (boostedRestPair P v) (boostedRestPair P w) i j‖ₑ =
        ENNReal.ofReal |scalarEdgePairValue A t ((1 - ⟪v.val, w.val⟫_ℝ) / 2)| := by
    rw [← ofReal_norm, pairKernel_split_scalarCharge A c full _ _ i j hi hj,
      total_boostedRestPair P hP v, scalarPair_rest_angle hP v w i j hi hj,
      scalarChargePairEntry_eq_zero_of_small_scale A c hP v w i j hi hj
        (ht.2.trans (min_le_right _ _)), add_zero, Complex.norm_real, Real.norm_eq_abs]
    rfl
  have hb := hedge t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ a
  constructor
  · simpa only [hnorm] using hb
  · simpa only [hnorm, real_inner_comm _ a.val] using hb

/-- Both absolute scalar rest-fibre integrals satisfy a bound proportional to
the invariant mass at zero and uniform at large mass. -/
theorem scalar_pairKernel_fibre_rows_scale (A : CollisionData) (c : Constants) (full : Bool)
    (i j : Spins 2) (hi : allScalar i) (hj : allScalar j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ futureCone, ∀ a : Angle,
      let l := min 1 (Real.sqrt (c.G * invariantMass P ^ 2 / c.hbar))
      (∫⁻ b, ‖pairKernel A c full (boostedRestPair P a) (boostedRestPair P b) i j‖ₑ
        ∂phaseTwo) ≤ ENNReal.ofReal (C * l) ∧
      (∫⁻ b, ‖pairKernel A c full (boostedRestPair P b) (boostedRestPair P a) i j‖ₑ
        ∂phaseTwo) ≤ ENNReal.ofReal (C * l) := by
  obtain ⟨B, hB, hcharge⟩ := norm_scalarChargePairEntry_le A c
  obtain ⟨E, hE, hedge⟩ := scalarEdgePairValue_angular_integral_scale A
  let e := A.edge / 2
  let η := min 1 (Real.sqrt e)
  have he := half_pos A.small.2.1
  have hη : 0 < η := lt_min one_pos (Real.sqrt_pos.mpr he)
  let H := B / η
  have hH : 0 ≤ H := div_nonneg hB hη.le
  let C := H * phaseTwo.real univ + E
  have hHmass : 0 ≤ H * phaseTwo.real univ := by positivity
  refine ⟨C, add_nonneg hHmass hE, fun P hP a => ?_⟩
  let t := c.G * invariantMass P ^ 2 / c.hbar
  have ht : 0 < t := div_pos (mul_pos c.gravity (pow_pos (invariantMass_pos_of_future P hP) 2)) c.quantum
  let l := min 1 (Real.sqrt t)
  have hl : 0 ≤ l := le_min zero_le_one (Real.sqrt_nonneg _)
  have hangle (a b : Angle) :
      pairCos (boostedRestPair P a) (boostedRestPair P b) i j = ⟪a.val, b.val⟫_ℝ :=
    scalarPair_rest_angle hP a b i j hi hj
  have hchargeScale (a b : Angle) :
      ‖scalarChargePairEntry A c (boostedRestPair P a) (boostedRestPair P b) i j‖ ≤ H * l := by
    by_cases ha : t ≤ e
    · rw [scalarChargePairEntry_eq_zero_of_small_scale A c hP a b i j hi hj ha, norm_zero]
      exact mul_nonneg hH hl
    · have hle : η ≤ l := min_le_min_left _ (Real.sqrt_le_sqrt (le_of_not_ge ha))
      exact (hcharge _ _ _ _).trans (by
        calc
          B = H * η := (div_mul_cancel₀ _ hη.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hle hH)
  have hpoint (a b : Angle) :
      ‖pairKernel A c full (boostedRestPair P a) (boostedRestPair P b) i j‖ₑ ≤
        ENNReal.ofReal (H * l) + ENNReal.ofReal |scalarEdgePairValue A t ((1 - ⟪a.val, b.val⟫_ℝ) / 2)| := by
    rw [← ofReal_norm, ← ENNReal.ofReal_add (mul_nonneg hH hl) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [pairKernel_split_scalarCharge A c full _ _ i j hi hj, total_boostedRestPair P hP a,
      hangle]
    change ‖(scalarEdgePairValue A t ((1 - ⟪a.val, b.val⟫_ℝ) / 2) : ℂ) +
      scalarChargePairEntry A c (boostedRestPair P a) (boostedRestPair P b) i j‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, add_comm]
    exact add_le_add (hchargeScale a b) le_rfl
  have hmass : ENNReal.ofReal (H * l) * phaseTwo univ = ENNReal.ofReal ((H * l) * phaseTwo.real univ) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hH hl), Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hdom :
      (∫⁻ b : Angle, ENNReal.ofReal (H * l) +
        ENNReal.ofReal |scalarEdgePairValue A t ((1 - ⟪a.val, b.val⟫_ℝ) / 2)| ∂phaseTwo) ≤
        ENNReal.ofReal (C * l) := by
    rw [lintegral_add_left measurable_const, lintegral_const, hmass,
      show C * l = (H * l) * phaseTwo.real univ + E * l by dsimp [C]; ring,
      ENNReal.ofReal_add (by positivity : 0 ≤ (H * l) * phaseTwo.real univ) (mul_nonneg hE hl)]
    exact add_le_add le_rfl (hedge t ht a)
  constructor
  · exact (lintegral_mono (hpoint a)).trans hdom
  · refine (lintegral_mono fun b => ?_).trans hdom
    simpa only [real_inner_comm b.val a.val] using hpoint b a


theorem scalar_pairKernel_fibre_rows (A : CollisionData) (c : Constants) (full : Bool)
    (i j : Spins 2) (hi : allScalar i) (hj : allScalar j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ futureCone, ∀ a : Angle,
      (∫⁻ b, ‖pairKernel A c full (boostedRestPair P a) (boostedRestPair P b) i j‖ₑ
        ∂phaseTwo) ≤ ENNReal.ofReal C ∧
      (∫⁻ b, ‖pairKernel A c full (boostedRestPair P b) (boostedRestPair P a) i j‖ₑ
        ∂phaseTwo) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, h⟩ := scalar_pairKernel_fibre_rows_scale A c full i j hi hj
  refine ⟨C, hC, fun P hP a => ?_⟩
  obtain ⟨hleft, hright⟩ := h P hP a
  have hle := ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_right hC (min_le_left 1 (Real.sqrt (c.G * invariantMass P ^ 2 / c.hbar))))
  exact ⟨hleft.trans hle, hright.trans hle⟩

end QG.Scalar.Scattering
