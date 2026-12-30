import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyNormalization
import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The literal energy normalization and square cap of the calibrated shear. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

/-- The calibration weights in `sp:I:qu:cal-weights`, in unit momenta. -/
def responseCalibrationWidth (j : ℕ) : ℕ := ⌈128 * Real.logb 2 (j : ℝ)⌉₊

def responseCalibrationRetainedBand (j : ℕ) : Set Space3 :=
  {p | ‖p‖ ∈ Ico ((2 : ℝ) ^ responseCalibrationWidth j)⁻¹ (2 ^ responseCalibrationWidth j)}

private theorem responseCalibrationRetainedBand_measurable (j : ℕ) :
    MeasurableSet (responseCalibrationRetainedBand j) :=
  measurableSet_Ico.preimage measurable_norm

/-- The two occupation energies `Q₀,Q∞` and the quadratic cap `Σᵣ`
are measured on the original physical shell. Substitution `p = r k`
implements the conjugation by the physical dilation in `cal-unitary`. -/
def responseCalibrationReadings (c : Constants) (r : ℝ) (j : ℕ) :
    ShellObservable (ℝ × ℝ × ℝ) := by
  let B : Set Space3 := (fun k : Space3 => r • k) ⁻¹' responseCalibrationRetainedBand j
  have hB : MeasurableSet B := (responseCalibrationRetainedBand_measurable j).preimage
    (show Measurable (fun k : Space3 => r • k) by fun_prop)
  let U (k : Space3) := c.hbar * min 1 ‖r • k‖ / r^2
  have hU : Measurable U := by dsimp only [U]; fun_prop
  let W (k : Space3) := (c.hbar * ‖k‖)^2
  have hW : Measurable W := by dsimp only [W]; fun_prop
  let Qinf := sharpAdditiveObservable U hU
  let Q₀ := sharpAdditiveObservable (B.indicator U) (hU.indicator hB)
  let square := sharpAdditiveObservable (B.indicator W) (hW.indicator hB)
  exact {
    value := fun n k => (Q₀.value n k, Qinf.value n k, square.value n k)
    measurable := fun n => (Q₀.measurable n).prodMk ((Qinf.measurable n).prodMk (square.measurable n))
    perm := fun n τ k => by rw [Q₀.perm, Qinf.perm, square.perm] }

/-- The scalar normalization retains the two different `β` exponents. -/
def responseCalibrationNormalizer (μ : ℝ → ℝ) (j : ℕ) (q : ℝ × ℝ) : ℝ :=
  q.1⁻¹ * (μ ((j : ℝ)^128 * q.1) * μ ((j : ℝ)^128 / q.1)) *
    (μ ((j : ℝ)^32 * q.2) * μ ((j : ℝ)^32 / q.2))

private theorem responseCalibrationNormalizer_measurable {μ : ℝ → ℝ}
    (hμ : Measurable μ) (j : ℕ) : Measurable (responseCalibrationNormalizer μ j) := by
  unfold responseCalibrationNormalizer
  fun_prop

/-- In the active annular normalization, `Q₀` has a strictly positive
floor at a fixed stage. The normalizing multiplier costs at most `j^128`
across the whole original shell, independently of the spatial width. -/
theorem responseCalibrationNormalizer_bound {μ : ℝ → ℝ} (hμ₀ : ∀ x ≤ 1, μ x = 0)
    (hμ₁ : ∀ x, |μ x| ≤ 1) {j : ℕ} (hj : 0 < j) (q : ℝ × ℝ) :
    (responseCalibrationNormalizer μ j q ≠ 0 → ((j : ℝ)^128)⁻¹ < q.1) ∧
      |responseCalibrationNormalizer μ j q| ≤ (j : ℝ)^128 := by
  have hJ : 0 < (j : ℝ)^128 := pow_pos (by exact_mod_cast hj) _
  have hFloor (h : responseCalibrationNormalizer μ j q ≠ 0) : ((j : ℝ)^128)⁻¹ < q.1 := by
    by_contra! hf
    have hq := mul_le_mul_of_nonneg_left hf hJ.le
    rw [mul_inv_cancel₀ hJ.ne'] at hq
    exact h (by simp [responseCalibrationNormalizer, hμ₀ _ hq])
  refine ⟨hFloor, ?_⟩
  by_cases h : responseCalibrationNormalizer μ j q = 0
  · simp [h]
  have hq : 0 < q.1 := (inv_pos.mpr hJ).trans (hFloor h)
  have hInv : q.1⁻¹ ≤ (j : ℝ)^128 := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hJ) (hFloor h).le
  simp only [responseCalibrationNormalizer, abs_mul, abs_inv, abs_of_pos hq]
  calc
    _ ≤ q.1⁻¹ * (1 * 1) * (1 * 1) := by gcongr <;> apply hμ₁
    _ = q.1⁻¹ := by ring
    _ ≤ _ := hInv

/-- The real diagonal part of `Lᵣ`, with the literal square cap. The
installed complement of the protected projection acts to its left. -/
def responseCalibrationCappedSymbol (μ : ℝ → ℝ) (j : ℕ) (D : ℝ)
    (q : ℝ × ℝ × ℝ) : ℂ :=
  if q.2.2 ≤ D^2 then (responseCalibrationNormalizer μ j (q.1, q.2.1) : ℂ) else 0

private theorem responseCalibrationCappedSymbol_borel {μ : ℝ → ℝ} (hμ : Measurable μ)
    (hμ₀ : ∀ x ≤ 1, μ x = 0) (hμ₁ : ∀ x, |μ x| ≤ 1)
    {j : ℕ} (hj : 0 < j) (D : ℝ) : IsBoundedBorel (responseCalibrationCappedSymbol μ j D) := by
  refine ⟨?_, (j : ℝ)^128, fun q => ?_⟩
  · unfold responseCalibrationCappedSymbol
    exact Measurable.ite (measurableSet_Iic.preimage (measurable_snd.comp measurable_snd))
      (Complex.continuous_ofReal.measurable.comp ((responseCalibrationNormalizer_measurable hμ j).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))) measurable_const
  · by_cases hq : q.2.2 ≤ D^2
    · simpa only [responseCalibrationCappedSymbol, ite_eq_left hq, Complex.norm_real, Real.norm_eq_abs]
        using (responseCalibrationNormalizer_bound hμ₀ hμ₁ hj (q.1, q.2.1)).2
    · simp [responseCalibrationCappedSymbol, hq]

/-- The capped normalizer commutes with every bounded function of the
actual free energy on the same Fock carrier. -/
theorem responseCalibration_cappedNormalizer_energyCommute {H : Hilbert} (S : Sectors H)
    (c : Constants) (r D : ℝ) {μ : ℝ → ℝ} (hμ : Measurable μ)
    (hμ₀ : ∀ x ≤ 1, μ x = 0) (hμ₁ : ∀ x, |μ x| ≤ 1)
    {j : ℕ} (hj : 0 < j) {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    Commute (((responseCalibrationReadings c r j).spectral S).bounded (responseCalibrationCappedSymbol μ j D))
      ((S.fock c.hbar).energy.bounded f) := by
  ext u
  exact wickVertexDyadic_energyShell_commute S c.hbar _
    (responseCalibrationCappedSymbol_borel hμ hμ₀ hμ₁ hj D) hf u


/-- The lower edge of the half-open dyadic annulus containing a unit momentum. -/
def responseCalibrationDyadicRadius (p : Space3) : ℝ :=
  (2 : ℝ)^⌊Real.logb 2 ‖p‖⌋

theorem responseCalibration_dyadicRadius_bounds {p : Space3} (hp : 0 < ‖p‖) :
    responseCalibrationDyadicRadius p ≤ ‖p‖ ∧ ‖p‖ < 2 * responseCalibrationDyadicRadius p := by
  let m := ⌊Real.logb 2 ‖p‖⌋
  have hTwo : (1 : ℝ) < 2 := by norm_num
  change (2 : ℝ)^m ≤ ‖p‖ ∧ ‖p‖ < 2 * (2 : ℝ)^m
  constructor
  · rw [← Real.rpow_intCast]
    exact (Real.le_logb_iff_rpow_le hTwo hp).mp (Int.floor_le _)
  · rw [show 2 * (2 : ℝ)^m = (2 : ℝ)^(m+1) by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm], ← Real.rpow_intCast]
    exact (Real.logb_lt_iff_lt_rpow hTwo hp).mp (by
      simpa only [m, Int.cast_add, Int.cast_one] using Int.lt_floor_add_one (Real.logb 2 ‖p‖))

/-- The shellwise form of `a² = ∑ₛ wₛ s nₛ/r²` in the calibration bound.
Each particle enters its unique half-open dyadic annulus. -/
def responseCalibrationCountMass (r : ℝ) (j : ℕ) {n : ℕ} (k : Shell n) : ℝ :=
  ∑ i : Fin n, if r • k i ∈ responseCalibrationRetainedBand j then
    min 1 (responseCalibrationDyadicRadius (r • k i)) / r^2 else 0

/-- The capped normalizer's first energy has the original weighted-count
price on every occupation shell, including empty active bands. -/
theorem responseCalibration_Q₀_countMass_bounds (c : Constants) (r : ℝ) (j n : ℕ)
    (k : Shell n) :
    let q := ((responseCalibrationReadings c r j).value n k).1
    let a := responseCalibrationCountMass r j k
    c.hbar * a ≤ q ∧ q ≤ 2 * c.hbar * a := by
  intro q a
  let B := responseCalibrationRetainedBand j
  let u (i : Fin n) := min 1 (responseCalibrationDyadicRadius (r • k i)) / r^2
  let v (i : Fin n) := c.hbar * min 1 ‖r • k i‖ / r^2
  change c.hbar * (∑ i, if r • k i ∈ B then u i else 0) ≤
      (∑ i, if r • k i ∈ B then v i else 0) ∧
    (∑ i, if r • k i ∈ B then v i else 0) ≤
      2 * c.hbar * (∑ i, if r • k i ∈ B then u i else 0)
  simp only [Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro i _ <;> by_cases hi : r • k i ∈ B
  · simp only [ite_eq_left hi, u, v, ← mul_div_assoc]
    have hp := (inv_pos.mpr (by positivity : 0 < (2 : ℝ)^responseCalibrationWidth j)).trans_le hi.1
    have hl := (responseCalibration_dyadicRadius_bounds hp).1
    gcongr
    exact c.quantum.le
  · simp [hi]
  · simp only [ite_eq_left hi, u, v, ← mul_div_assoc]
    have hp := (inv_pos.mpr (by positivity : 0 < (2 : ℝ)^responseCalibrationWidth j)).trans_le hi.1
    have hh := (responseCalibration_dyadicRadius_bounds hp).2.le
    apply div_le_div_of_nonneg_right _ (sq_nonneg r)
    calc
      _ ≤ c.hbar * min 2 (2 * responseCalibrationDyadicRadius (r • k i)) :=
        mul_le_mul_of_nonneg_left (min_le_min (by norm_num) hh) c.quantum.le
      _ = _ := by
        have hmin (s : ℝ) : 2 * min 1 s = min 2 (2 * s) := by
          simpa only [mul_one] using mul_min_of_nonneg (1 : ℝ) s (by norm_num : (0 : ℝ) ≤ 2)
        rw [← hmin]
        ring
  · simp [hi]

/-- The active sides of the normalized shear use the actual retained-band
count and energy. The floor on `Q₀` gives both lower bounds, and the square
cap gives the upper count bound, independently of the spatial taper. -/
theorem responseCalibration_activeCount_bounds (c : Constants) {r : ℝ} (hr : 0 < r)
    {j : ℕ} (hj : 0 < j) {μ : ℝ → ℝ}
    (hμ₀ : ∀ x ≤ 1, μ x = 0) (hμ₁ : ∀ x, |μ x| ≤ 1)
    (D : ℝ) (n : ℕ) (k : Shell n) :
    let readings := (responseCalibrationReadings c r j).value n k
    let B := responseCalibrationRetainedBand j
    let N := ∑ i : Fin n, if r • k i ∈ B then (1 : ℝ) else 0
    let E := ∑ i : Fin n, if r • k i ∈ B then c.hbar * ‖k i‖ else 0
    let edge := c.hbar / (r * (2 : ℝ)^responseCalibrationWidth j)
    responseCalibrationCappedSymbol μ j D readings ≠ 0 →
      ((j : ℝ)^128)⁻¹ * r^2 / c.hbar < N ∧
        ((j : ℝ)^128)⁻¹ * r < E ∧ N ≤ D^2 / edge^2 := by
  classical
  intro readings B N E edge hAct
  have hCap : readings.2.2 ≤ D^2 := by
    by_contra! h
    exact hAct (ite_eq_right (not_le.mpr h))
  have hF : responseCalibrationNormalizer μ j (readings.1, readings.2.1) ≠ 0 := by
    intro h
    apply hAct
    simp only [responseCalibrationCappedSymbol, ite_eq_left hCap, h, Complex.ofReal_zero]
  have hFloor : ((j : ℝ)^128)⁻¹ < readings.1 :=
    (responseCalibrationNormalizer_bound hμ₀ hμ₁ hj _).1 hF
  have hQcount : readings.1 ≤ (c.hbar / r^2) * N := by
    change (∑ i : Fin n, B.indicator (fun p => c.hbar * min 1 ‖p‖ / r^2)
      (r • k i)) ≤ _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : r • k i ∈ B
    · simp only [Set.indicator_of_mem hi, ite_eq_left hi, mul_one]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) ‖r • k i‖) c.quantum.le).trans_eq
          (mul_one _)) (sq_nonneg r)
    · simp [hi]
  have hQE : r * readings.1 ≤ E := by
    change r * (∑ i : Fin n, B.indicator (fun p => c.hbar * min 1 ‖p‖ / r^2)
      (r • k i)) ≤ _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : r • k i ∈ B
    · simp only [Set.indicator_of_mem hi, ite_eq_left hi]
      calc
        _ ≤ r * (c.hbar * ‖r • k i‖ / r^2) := by
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) ‖r • k i‖) c.quantum.le)
            (sq_nonneg r)) hr.le
        _ = c.hbar * ‖k i‖ := by
          rw [norm_smul, Real.norm_of_nonneg hr.le]
          field_simp
    · simp [hi]
  have hEdge : 0 < edge := by dsimp [edge]; positivity [c.quantum]
  have hNcap : edge^2 * N ≤ readings.2.2 := by
    change _ ≤ ∑ i : Fin n, if r • k i ∈ B then (c.hbar * ‖k i‖)^2 else 0
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : r • k i ∈ B
    · simp only [ite_eq_left hi, mul_one]
      have hLower : ((2 : ℝ)^responseCalibrationWidth j)⁻¹ ≤ r * ‖k i‖ := by
        have := hi.1
        simpa only [norm_smul, Real.norm_of_nonneg hr.le] using this
      have hEdgeLower : edge ≤ c.hbar * ‖k i‖ := by
        dsimp [edge]
        rw [div_mul_eq_div_div, div_le_iff₀ (by positivity : 0 < (2 : ℝ)^responseCalibrationWidth j),
          div_le_iff₀ hr]
        have hs : (1 : ℝ) ≤ (r * ‖k i‖) * (2 : ℝ)^responseCalibrationWidth j :=
          (inv_le_iff_one_le_mul₀ (by positivity)).mp hLower
        nlinarith only [mul_le_mul_of_nonneg_left hs c.quantum.le]
      exact pow_le_pow_left₀ hEdge.le hEdgeLower 2
    · simp [hi]
  refine ⟨?_, ?_, (le_div_iff₀ (sq_pos_of_pos hEdge)).mpr ((mul_comm _ _).le.trans
    (hNcap.trans hCap))⟩
  · apply (div_lt_iff₀ c.quantum).mpr
    have h := mul_lt_mul_of_pos_right (hFloor.trans_le hQcount) (sq_pos_of_pos hr)
    have hCancel : c.hbar / r^2 * N * r^2 = N * c.hbar := by
      field_simp
    rwa [hCancel] at h
  · exact (mul_lt_mul_of_pos_right hFloor hr).trans_le ((mul_comm _ _).le.trans hQE)

end QG.Scalar.Fields
