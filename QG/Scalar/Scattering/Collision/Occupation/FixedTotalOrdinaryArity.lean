import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOrdinaryRows
import QG.Scalar.Scattering.Collision.Generators.OrdinaryCoreIntegrability

/-! The exact Wick factor and ordinary degree reserve at one physical total. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

open private fixedTotal_balanced_entry from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOrdinaryRows
open private lift_prefactor_le from QG.Scalar.Scattering.Collision.Generators.OrdinaryLiftBound
open private card_embeddings from QG.Scalar.Scattering.Collision.Generators.OrdinaryWaveWeight

set_option maxHeartbeats 650000 in
private theorem fixedTotalLifted_le_of_balanced_pointwise (M : BlockLaw) (a b n : ℕ)
    (W : KernelRS (2+a) (2+b))
    (hW : ∀ i j, Measurable (fun z : Shell (2+a) × Shell (2+b) => W z.1 z.2 i j))
    (hm : ∀ i j, Measurable (fun z : Shell (2+a) × Shell (2+b) => M (2+a) (2+b) z.1 z.2 i j))
    (heq : ∀ p q i j, M (2+a) (2+b) p q i j =
      W p q i j * (Real.sqrt (activeEnergyProduct p) * Real.sqrt (activeEnergyProduct q) : ℝ))
    {D B : ℝ} (hB : 0 ≤ B)
    (hpoint : ∀ p q i j, total p = total q → (total p).1 ≤ D →
      ‖W p q i j‖ * invariantMass (total p)^(a+b) ≤ B)
    {P : Four} (hP : P ∈ futureCone) (hPD : P.1 ≤ D) (u v : FixedTotalOccupationSum P hP) :
    let U := fixedTotalOccupationSumWave u
    let V := fixedTotalOccupationSumWave v
    (∀ i j, Integrable (fixedTotalEntry M a b n U V i j) (fixedTotalSpectatorMeasure a b n P)) ∧
      ‖fixedTotalLifted M P a b n U V‖ ≤
        ((Fintype.card (Spins (2+a)) : ℝ) * Fintype.card (Spins (2+b))) *
        (Real.sqrt ((occupationRestMeasure a univ).toReal) *
          Real.sqrt ((occupationRestMeasure b univ).toReal) * B * Real.sqrt (D^(2+a+(2+b)))) *
        ‖u (a+n)‖ * ‖v (b+n)‖ := by
  intro U V
  let da := Fintype.card (Fin (2+a) ↪ Fin (2+(a+n)))
  let db := Fintype.card (Fin (2+b) ↪ Fin (2+(b+n)))
  let d := Real.sqrt ((2+(a+n)).factorial * (2+(b+n)).factorial : ℝ) /
    (n.factorial * Real.sqrt ((2+a).factorial * (2+b).factorial : ℝ))
  let f (i j) := fixedTotalEntry M a b n U V i j
  let μ := fixedTotalSpectatorMeasure a b n P
  let C := ENNReal.ofReal B * occupationRestMeasure b univ
  let E := ENNReal.ofReal B * occupationRestMeasure a univ
  let R := Real.sqrt (occupationRestMeasure a univ).toReal *
    Real.sqrt (occupationRestMeasure b univ).toReal * B * Real.sqrt (D^(2+a+(2+b))) *
    ‖u (a+n)‖ * ‖v (b+n)‖
  have hP₀ : 0 ≤ P.1 := (norm_nonneg _).trans hP.le
  have hd : 0 ≤ d := by unfold d; positivity
  have hdle : d ≤ Real.sqrt (da : ℝ) * Real.sqrt (db : ℝ) := by
    have ca : (da : ℝ) = ((2+(a+n)).factorial : ℝ) / n.factorial := by
      simpa only [Nat.add_assoc] using card_embeddings (2+a) n
    have cb : (db : ℝ) = ((2+(b+n)).factorial : ℝ) / n.factorial := by
      simpa only [Nat.add_assoc] using card_embeddings (2+b) n
    rw [ca, cb]
    simpa only [d, Nat.add_assoc] using lift_prefactor_le (2+a) (2+b) n
  have h (i j) := fixedTotal_balanced_entry M a b n W i j (hW i j) (hm i j)
    (fun p q => heq p q i j) hB (fun p q => hpoint p q i j) hP hPD u v
  refine ⟨fun i j => (h i j).1, ?_⟩
  have hcost (i j) : d * ‖∫ z, f i j z ∂μ‖ ≤ R := by
    have hI : (∫⁻ z, ‖f i j z‖ₑ ∂μ) ≠ ⊤ :=
      (hasFiniteIntegral_iff_enorm.mp (h i j).1.hasFiniteIntegral).ne
    have hboch : ‖∫ z, f i j z ∂μ‖ ≤ (∫⁻ z, ‖f i j z‖ₑ ∂μ).toReal := by
      have hh := ENNReal.toReal_mono hI (enorm_integral_le_lintegral_enorm (μ := μ) (f i j))
      rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hh
    have hfin (k : ℕ) : ENNReal.ofReal B * occupationRestMeasure k univ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have hT (G : ℝ≥0∞) (hG : G ≠ ⊤) (k : ℕ) (r : ℝ) :
        (G * ENNReal.ofReal (P.1^k) * ENNReal.ofReal (r^2))^(1/2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top hG ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
    have hz := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (hT C (hfin b) (2+a) ‖u (a+n)‖) (hT E (hfin a) (2+b) ‖v (b+n)‖)) (h i j).2
    simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow,
      ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_nonneg hP₀ _), ENNReal.toReal_ofReal (sq_nonneg _)] at hz
    refine (mul_le_mul hdle hboch (norm_nonneg _) (by positivity)).trans (hz.trans ?_)
    have hroot (k : ℕ) (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
        Real.sqrt (B * t * P.1^k * r^2) =
          Real.sqrt B * Real.sqrt t * Real.sqrt (P.1^k) * r := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr,
        Real.sqrt_mul (by positivity), Real.sqrt_mul hB]
    have hCe : C.toReal = B * (occupationRestMeasure b univ).toReal := by
      dsimp only [C]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB]
    have hEe : E.toReal = B * (occupationRestMeasure a univ).toReal := by
      dsimp only [E]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB]
    rw [hCe, hEe, hroot _ _ _ (norm_nonneg _) ENNReal.toReal_nonneg,
      hroot _ _ _ (norm_nonneg _) ENNReal.toReal_nonneg]
    calc
      _ = Real.sqrt (occupationRestMeasure a univ).toReal *
        Real.sqrt (occupationRestMeasure b univ).toReal * (Real.sqrt B)^2 *
        (Real.sqrt (P.1^(2+a)) * Real.sqrt (P.1^(2+b))) * ‖u (a+n)‖ * ‖v (b+n)‖ := by ring
      _ ≤ R := by
        rw [Real.sq_sqrt hB, ← Real.sqrt_mul (pow_nonneg hP₀ _), ← pow_add]
        unfold R
        gcongr
  change ‖(d : ℂ) * ∑ i, ∑ j, ∫ z, f i j z ∂μ‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
  calc
    _ ≤ d * ∑ i : Spins (2+a), ∑ j : Spins (2+b), ‖∫ z, f i j z ∂μ‖ := by
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hd
      exact Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ _ : Spins (2+a), ∑ _ : Spins (2+b), R := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcost i j
    _ = _ := by simp only [R, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- A single ceiling sequence controls physical ordinary entries at all
timelike totals on a fixed lab-energy band, with no spectator-count cost. -/
theorem exists_fixedTotalHigherOrdinary_arity_reserve (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → ∀ (c : Constants) (a b n : ℕ)
        {D : ℝ} (_hD : 0 ≤ D) {P : Four} (hP : P ∈ futureCone), P.1 ≤ D →
        ∀ (u v : FixedTotalOccupationSum P hP) (S : Set ℕ),
        let U := fixedTotalOccupationSumWave u
        let V := fixedTotalOccupationSumWave v
        let M := higherOrdinaryBlock A c S
        let d := 2+a+(2+b)
        (∀ i j, Integrable (fixedTotalEntry M a b n U V i j) (fixedTotalSpectatorMeasure a b n P)) ∧
          ‖fixedTotalLifted M P a b n U V‖ ≤
            (ordinaryDegreeBudget (c.vertex*D) 0 S d / ((d : ℕ)+1 : ℝ)) *
              ‖u (a+n)‖ * ‖v (b+n)‖ := by
  choose K hK hpw using fun a b : ℕ =>
    exists_norm_energyNormalizedOrdinary_bound (2+a) (2+b) (by omega) (by omega)
  obtain ⟨R, hAnti, hPos, hCap, hBudget⟩ := exists_ordinary_arity_mass_budget K hK cap hcap
  refine ⟨R, hAnti, hPos, hCap, ?_⟩
  intro A hA c a b n D hD P hP hPD u v S U V M d
  by_cases hd : 5 ≤ d ∧ d ∈ S
  · obtain ⟨B, hB, hmass, hnorm⟩ := hBudget a b hd.1 c D hD
    have hm : M (2+a) (2+b) = ordinaryBlock A c :=
      ite_eq_left hd
    have h := fixedTotalLifted_le_of_balanced_pointwise M a b n (energyNormalizedOrdinary A c)
      (measurable_energyNormalizedOrdinary A c) (by rw [hm]; exact measurable_ordinaryBlock A c)
      (by rw [hm]; exact ordinaryBlock_eq_energyNormalized_mul A c (by omega) (by omega)) hB
      (P := P) (D := D) (fun p q i j hpq hpD => ?_) hP hPD u v
    · refine ⟨h.1, h.2.trans ?_⟩
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      refine hnorm.trans_eq ?_
      simp only [ordinaryArityBudget, ordinaryDegreeBudget, ite_eq_left hd, zero_mul,
        Real.exp_zero, mul_one]
      ring
    by_cases hwin : ordinaryWindow A c p q = 0
    · simpa [energyNormalizedOrdinary, ordinaryBlock, hwin] using hB
    have hpos := ordinaryWindow_mass_pos A c (by omega) (by omega) p q hwin
    have hfuture := ordinary_total_future_of_mass_pos p hpos
    have hR := (ordinaryWindow_mass_scale_lt A c p q hwin).trans_le (hA d)
    exact (mul_le_mul_of_nonneg_right (hpw a b A c p q i j hpq) (pow_nonneg hpos.le _)).trans
      (hmass _ hpos ((mass_le_lab_energy _ hfuture).trans hpD) hR)
  · have hz : M (2+a) (2+b) = 0 := ite_eq_right hd
    have hf (i j) : fixedTotalEntry M a b n U V i j = 0 := by
      funext z
      simp [fixedTotalEntry, hz]
    refine ⟨fun i j => hf i j ▸ integrable_zero _ _ _, ?_⟩
    simp [fixedTotalLifted, hf, ordinaryDegreeBudget, hd]

end QG.Scalar.Scattering
