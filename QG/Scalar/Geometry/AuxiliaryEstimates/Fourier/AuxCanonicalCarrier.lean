import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualBudget
import QG.Canonical.PhaseTrace

/-! Free value and rate densities read directly from the canonical
carrier scores, with the exact Hamiltonian rescalings. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

private theorem one_le_modeBase (l : ℤ) (k : Space3) :
    1 ≤ Real.sqrt (1 + (l : ℝ)^2) * ScalarModel.bracket k := by
  have hs (a : ℝ) : 1 ≤ Real.sqrt (1 + a^2) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + a^2 by linarith [sq_nonneg a])
  exact one_le_mul_of_one_le_of_one_le (hs (l : ℝ)) (hs ‖k‖)

private theorem unweight_measurable {s : ℕ} {f : ModeDensity} {l : ℤ}
    (h : AEStronglyMeasurable (weightedMode s f l) volume) : AEStronglyMeasurable (f l) volume := by
  have he : f l = fun k => ((auxModeWeight s l k : ℂ)⁻¹) * weightedMode s f l k := by
    funext k
    have hw : 1 ≤ auxModeWeight s l k := one_le_pow₀ (one_le_modeBase l k)
    have hn : (auxModeWeight s l k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    rw [weightedMode, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  rw [he]
  exact ((Complex.continuous_ofReal.comp (continuous_auxModeWeight s l)).measurable.inv.aestronglyMeasurable).mul h

theorem modeSourceNorm_order_mono {s t : ℕ} (hst : s ≤ t) (p : ℝ≥0∞) (f : ModeDensity) :
    modeSourceNorm s p f ≤ modeSourceNorm t p f := by
  by_cases hf : modeSourceNorm t p f < ∞
  · apply ENNReal.tsum_le_tsum
    intro l
    have hl : eLpNorm (weightedMode t f l) p volume < ∞ := (ENNReal.le_tsum l).trans_lt hf
    have hm : AEStronglyMeasurable (weightedMode t f l) volume := by
      by_contra hh
      simp [eLpNorm, hh] at hl
    refine eLpNorm_mono (weightedMode_measurable (s := s) (unweight_measurable hm)) fun k => ?_
    rw [norm_weightedMode, norm_weightedMode]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_modeBase l k) hst) (norm_nonneg _)
  · rw [not_lt_top_iff.mp hf]
    exact le_top

theorem modeSourceNorm_harmonic_one (s : ℕ) (f : Periodic) :
    modeSourceNorm s 1 (harmonic f) = aNorm s f 0 false false true := by
  simp only [modeSourceNorm, aNorm, Bool.false_eq_true, false_and, ite_false, div_one, ite_true, add_zero]
  rfl

theorem modeSourceNorm_harmonic_le_aNorm (s : ℕ) {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) (f : Periodic) :
    modeSourceNorm s p (harmonic f) ≤ aNorm s f := by
  simp only [modeSourceNorm, aNorm, Bool.false_eq_true, false_and, ite_false, div_one]
  apply ENNReal.tsum_le_tsum
  intro l
  change eLpNorm (weightedMode s (harmonic f) l) p volume ≤
    eLpNorm (weightedMode s (harmonic f) l) 1 volume + eLpNorm (weightedMode s (harmonic f) l) 2 volume
  rcases hp with rfl | rfl
  · exact le_add_of_nonneg_right bot_le
  · exact le_add_of_nonneg_left bot_le

/-- Metric offset, lapse offset and shift of the flat free carrier.
The free carrier has no lapse or shift component. -/
def carrierFreeValues (c : Constants) (u : CarrierData) : ValueIndex → ModeDensity
  | .inl (i,j) => fun l k => (c.kappa : ℂ) * harmonic (u.q (tt i j)) l k
  | .inr _ => 0

/-- Exact free rates in the stationary weak density. The momentum slot
includes the canonical inverse metric coupling and the scalar slots do not. -/
def carrierFreeRates (c : Constants) (Q : ℝ) (u : CarrierData) : RateIndex → ModeDensity
  | .inl (k,i,j) => fun l x => (c.kappa : ℂ) * harmonic (modulationD Q (u.q (tt i j)) k) l x
  | .inr (.inl (i,j)) => fun l x => ((c.kappa⁻¹ : ℝ) : ℂ) * harmonic (u.p (tt i j)) l x
  | .inr (.inr (.inl _)) => harmonic (u.p sc)
  | .inr (.inr (.inr (.inl i))) => harmonic (modulationD Q (u.q sc) i)
  | .inr (.inr (.inr (.inr _))) => 0

def freeCarrierConstant (c : Constants) : ℝ≥0∞ :=
  max 1 (max ‖(c.kappa : ℂ)‖ₑ ‖((c.kappa⁻¹ : ℝ) : ℂ)‖ₑ)

theorem freeCarrierConstant_lt_top (c : Constants) : freeCarrierConstant c < ∞ := by
  unfold freeCarrierConstant
  simp only [max_lt_iff, ENNReal.one_lt_top, enorm_lt_top, and_self]

private theorem freeCarrierConst_one (c : Constants) : 1 ≤ freeCarrierConstant c := le_max_left _ _

private theorem freeCarrierConst_metric (c : Constants) : ‖(c.kappa : ℂ)‖ₑ ≤ freeCarrierConstant c :=
  (le_max_left _ _).trans (le_max_right _ _)

private theorem freeCarrierConst_momentum (c : Constants) : ‖((c.kappa⁻¹ : ℝ) : ℂ)‖ₑ ≤ freeCarrierConstant c :=
  (le_max_right _ _).trans (le_max_right _ _)

private theorem modeSourceNorm_zero' (s : ℕ) (p : ℝ≥0∞) : modeSourceNorm s p 0 = 0 := by
  have hz (l : ℤ) : weightedMode s 0 l = 0 := by funext k; simp [weightedMode]
  simp only [modeSourceNorm, hz, eLpNorm_zero, tsum_zero]

private theorem carrierFreeValues_bound {s t : ℕ} (hst : s ≤ t)
    (c : Constants) (u : CarrierData) {b : ℝ≥0∞} (h : ∀ i, aNorm t (u.q i) 0 false false true ≤ b) :
    ∀ j, modeSourceNorm s 1 (carrierFreeValues c u j) ≤ freeCarrierConstant c * b := by
  rintro (⟨i,j⟩ | j)
  · simp only [carrierFreeValues, modeSourceNorm_const_mul]
    exact mul_le_mul' (freeCarrierConst_metric c) ((modeSourceNorm_order_mono hst 1 _).trans
      ((modeSourceNorm_harmonic_one t _).le.trans (h (tt i j))))
  · simp only [carrierFreeValues, modeSourceNorm_zero', zero_le]

private theorem carrierFreeRates_bound {s t : ℕ} (hst : s ≤ t)
    (c : Constants) (Q : ℝ) (u : CarrierData) {b p : ℝ≥0∞} (hp : p = 1 ∨ p = 2)
    (hm : ∀ i, aNorm t (u.p i) ≤ b) (hq : ∀ i j, aNorm t (modulationD Q (u.q i) j) ≤ b) :
    ∀ j, modeSourceNorm s p (carrierFreeRates c Q u j) ≤ freeCarrierConstant c * b := by
  have hP (i) := (modeSourceNorm_order_mono hst p (harmonic (u.p i))).trans
    ((modeSourceNorm_harmonic_le_aNorm t hp (u.p i)).trans (hm i))
  have hD (i j) := (modeSourceNorm_order_mono hst p (harmonic (modulationD Q (u.q i) j))).trans
    ((modeSourceNorm_harmonic_le_aNorm t hp (modulationD Q (u.q i) j)).trans (hq i j))
  rintro (⟨k,i,j⟩ | ⟨i,j⟩ | _ | i | i | ⟨i,j⟩)
  · simp only [carrierFreeRates, modeSourceNorm_const_mul]
    exact mul_le_mul' (freeCarrierConst_metric c) (hD (tt i j) k)
  · simp only [carrierFreeRates, modeSourceNorm_const_mul]
    exact mul_le_mul' (freeCarrierConst_momentum c) (hP (tt i j))
  · exact (hP sc).trans (le_mul_of_one_le_left bot_le (freeCarrierConst_one c))
  · exact (hD sc i).trans (le_mul_of_one_le_left bot_le (freeCarrierConst_one c))
  · simp only [carrierFreeRates, modeSourceNorm_zero', zero_le]
  · simp only [carrierFreeRates, modeSourceNorm_zero', zero_le]

private theorem modeSourceNorm_harmonic_one_le (s : ℕ) (f : Periodic) :
    aNorm s f 0 false false true ≤ aNorm s f :=
  (modeSourceNorm_harmonic_one s f).symm.le.trans (modeSourceNorm_harmonic_le_aNorm s (Or.inl rfl) f)

/-- All actual initial free densities satisfy the required budgets at every
Fourier order at most 45. -/
theorem CarrierInput_freeBudgets {s : ℕ} (hs : s ≤ 45) (c : Constants)
    {S Q B : ℝ} {u : CarrierData} (hu : CarrierInput S Q B u) :
    let h₀ := freeCarrierConstant c * ENNReal.ofReal (B * weakScale S ^ 2)
    let w₀ := freeCarrierConstant c * ENNReal.ofReal (B * weakScale S)
    (∀ i, modeSourceNorm s 1 (carrierFreeValues c u i) ≤ h₀) ∧
    (∀ i, modeSourceNorm s 1 (carrierFreeRates c Q u i) ≤ w₀) ∧
    (∀ i, modeSourceNorm s 2 (carrierFreeRates c Q u i) ≤ w₀) := by
  have h := hu.1.2.2.2.2
  have hv (i) : aNorm 45 (u.q i) 0 false false true ≤ ENNReal.ofReal (B * weakScale S ^ 2) :=
    (modeSourceNorm_harmonic_one_le _ _).trans
      ((le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans (h i).1))
  have hm (i) : aNorm 45 (u.p i) ≤ ENNReal.ofReal (B * weakScale S) :=
    (le_add_of_nonneg_right bot_le).trans (h i).2
  have hd (i j) : aNorm 45 (modulationD Q (u.q i) j) ≤ ENNReal.ofReal (B * weakScale S) :=
    (Finset.single_le_sum (f := fun j => aNorm 45 (modulationD Q (u.q i) j))
      (fun _ _ => bot_le) (Finset.mem_univ j)).trans ((le_add_of_nonneg_left bot_le).trans (h i).2)
  exact ⟨carrierFreeValues_bound hs c u hv, carrierFreeRates_bound hs c Q u (Or.inl rfl) hm hd,
    carrierFreeRates_bound hs c Q u (Or.inr rfl) hm hd⟩

/-- The added, ab initio low carrier fields have the displayed quadratic
budgets at every Fourier order at most 25. The old developed slice is a
separate input to the reopened residual. -/
theorem RestartInput_freeBudgets {s : ℕ} (hs : s ≤ 25) (c : Constants)
    {S δ : ℝ} {v : CarrierData} (hv : RestartInput S δ v) :
    let b := freeCarrierConstant c * ENNReal.ofReal (weakScale S ^ 2 * S ^ δ)
    (∀ i, modeSourceNorm s 1 (carrierFreeValues c v i) ≤ b) ∧
    (∀ i, modeSourceNorm s 1 (carrierFreeRates c 0 v i) ≤ b) ∧
    (∀ i, modeSourceNorm s 2 (carrierFreeRates c 0 v i) ≤ b) := by
  have h := hv.1.2.2.2
  have hV (i) : aNorm 25 (v.q i) 0 false false true ≤ ENNReal.ofReal (weakScale S ^ 2 * S ^ δ) :=
    (modeSourceNorm_harmonic_one_le _ _).trans
      ((le_add_of_nonneg_left bot_le).trans ((le_add_of_nonneg_right bot_le).trans (h i)))
  have hm (i) : aNorm 25 (v.p i) ≤ ENNReal.ofReal (weakScale S ^ 2 * S ^ δ) :=
    (le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans (h i))
  have hd (i j) : aNorm 25 (modulationD 0 (v.q i) j) ≤ ENNReal.ofReal (weakScale S ^ 2 * S ^ δ) :=
    (Finset.single_le_sum (f := fun j => aNorm 25 (modulationD 0 (v.q i) j))
      (fun _ _ => bot_le) (Finset.mem_univ j)).trans ((le_add_of_nonneg_left bot_le).trans (h i))
  exact ⟨carrierFreeValues_bound hs c v hV, carrierFreeRates_bound hs c 0 v (Or.inl rfl) hm hd,
    carrierFreeRates_bound hs c 0 v (Or.inr rfl) hm hd⟩

end QG.Scalar.Geometry.AuxiliaryPrice
