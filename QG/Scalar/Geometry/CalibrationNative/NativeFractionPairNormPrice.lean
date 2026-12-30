import QG.Scalar.Geometry.CalibrationNative.NativeFractionPairOperator
import QG.Scalar.Geometry.CalibrationNative.NativeProbeUniformPrice

/-! The normalized sharp two-leg operator's norm in the original probe units. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace QG.Scalar.Geometry.NativeFractionPairOperator

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH.FractionSymbol
open QG.Scalar.Fields NativeCountPair NativeTranslatedPairFit
open private annular_scalar_bound from QG.Scalar.Geometry.CalibrationNative.NativeProbeFourthMoment
open private integral_norm_sq_eq_lpNorm from QG.Scalar.Geometry.CalibrationNative.NativeProbeUniformPrice

set_option maxHeartbeats 1500000

private theorem probe_scalar_sup {f : Amp} (hf : Annular f) (hs : scalar f = f) (k : Space3)
    (p : Component) : ‖f k p‖ ≤ lpNorm (fun a => f a sc) ⊤ volume := by
  have hCont := (hf.2.1 sc 0).continuous
  obtain ⟨B, _, hB⟩ := annular_scalar_bound hf
  have hTop : MemLp (fun a => f a sc) ⊤ volume :=
    memLp_top_of_bound hCont.aestronglyMeasurable B (Eventually.of_forall hB)
  let K := {k : Space3 | ‖f k sc‖ ≤ lpNorm (fun a => f a sc) ⊤ volume}
  have hK : IsClosed K := isClosed_le hCont.norm continuous_const
  have hKU : K = univ := hK.closure_eq ▸ (Measure.dense_of_ae (ae_le_lpNorm_exponent_top hTop)).closure_eq
  have hScalar : ‖f k sc‖ ≤ lpNorm (fun a => f a sc) ⊤ volume := by
    change k ∈ K
    rw [hKU]
    exact mem_univ _
  rcases p with ⟨p, q⟩ | ⟨⟩
  · have h0 : f k (.inl (p,q)) = 0 := by
      rw [← hs]
      rfl
    rw [h0, norm_zero]
    exact lpNorm_nonneg
  · exact hScalar

private theorem dilate_component_integral_sq {L : ℝ} (hL : 0 < L) (f : Amp) (p : Component) :
    (∫ k, ‖dilate L f k p‖ ^ 2) = ∫ k, ‖f k p‖ ^ 2 := by
  have hPow : (L ^ (3 / 2 : ℝ)) ^ 2 = L ^ 3 := by
    rw [pow_two, ← Real.rpow_add hL, show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num]
    exact Real.rpow_natCast L 3
  simp only [dilate, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
    mul_pow, hPow]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
    (fun k => ‖f k p‖ ^ 2) L (hR := hL.le), finrank_euclideanSpace_fin,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hL.ne'), one_mul]

private theorem scalar_spin_sum_sq {f : Amp} (hf : Amplitude f) (hs : scalar f = f)
    {L : ℝ} (hL : 0 < L) :
    (∑ p : Spins 2, ∫ k, ‖dilate L f k (p 1)‖ ^ 2) =
      (Fintype.card Component : ℝ) * (lpNorm (fun k => f k sc) 2 volume) ^ 2 := by
  simp only [dilate_component_integral_sq hL]
  calc
    _ = ∑ p : Component × Component, ∫ k, ‖f k p.2‖ ^ 2 := by
      apply Fintype.sum_equiv (finTwoArrowEquiv Component)
      intro p
      rfl
    _ = ∑ _ : Component, ∑ p : Component, ∫ k, ‖f k p‖ ^ 2 := Fintype.sum_prod_type _
    _ = _ := by
      have hSum : (∑ p : Component, ∫ k, ‖f k p‖ ^ 2) = ∫ k, ‖f k sc‖ ^ 2 := by
        rw [Finset.sum_eq_single sc]
        · intro p _ hp
          rcases p with ⟨i, j⟩ | ⟨⟩
          · have h0 (k : Space3) : f k (.inl (i,j)) = 0 := by rw [← hs]; rfl
            simp [h0]
          · exact (hp rfl).elim
        · simp
      simp only [hSum, integral_norm_sq_eq_lpNorm (hf.1 sc), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]

/-- The scale-independent probe factor in the normalized operator norm,
expressed using the undilated scalar probes' ordinary Lebesgue norms. -/
def native_pair_probe_norm_price {s : Schedule} {j : ℕ} (D : Stage s j) : ℝ :=
  (2 * Real.pi)^3 * (Fintype.card Component : ℝ) *
    (∑ i, (lpNorm (fun k => D.probe i k sc) ⊤ volume)^2) *
    (∑ i, (lpNorm (fun k => D.probe i k sc) 2 volume)^2)

private theorem native_pair_probe_norm_price_nonneg {s : Schedule} {j : ℕ} (D : Stage s j) :
    0 ≤ native_pair_probe_norm_price D := by
  unfold native_pair_probe_norm_price
  positivity

private theorem count_pair_realizes_unique {H : Hilbert} {ι : Type*} (S : Sectors H) (T : Op H)
    (r : ℝ) (probe : ι → Amp) {A B : RegularCutPairAnalysis H ι}
    (hA : CountPairRealizes S T r probe A) (hB : CountPairRealizes S T r probe B) : A = B := by
  funext i k
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [hA i k v, hB i k v] with y hyA hyB
  exact S.ext fun n => (hyA n).trans (hyB n).symm

/-- Every realization of the actual two-leg analysis with incoming cap
`r_j³` has the same operator norm price. The dilation powers cancel the
normalization of the physical translation volume. -/
theorem native_sharp_pair_operator_norm_price {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {s : Schedule} {j : ℕ} (D : Stage s j) {L : ℝ} (hL : 0 < L) (M : Op H)
    {A : RegularCutPairAnalysis H (Fin D.count)}
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors F) (F.number.P (Iic ((r j)^3))) (r j)
      (fun i => dilate L (D.probe i)) A) :
    let S := NativeAntiWickOperator.sectors F
    let U := spatialTranslation S hbar
    let Z := (L ^ 3)⁻¹ • fractionPairOperator M U (spatialTranslation_cont S hbar) A
    ‖Z‖ ≤ (L ^ 3)⁻¹ * (∑ i, ∑ k, ‖M‖ * ‖A i k‖ ^ 2) ∧
    (L ^ 3)⁻¹ * (∑ i, ∑ k, ‖M‖ * ‖A i k‖ ^ 2) ≤
      (r j)^2 * ‖M‖ * native_pair_probe_norm_price D := by
  let S := NativeAntiWickOperator.sectors F
  let probe := fun i => dilate L (D.probe i)
  let B (i : Fin D.count) := lpNorm (fun k => D.probe i k sc) ⊤ volume
  let C (i : Fin D.count) := lpNorm (fun k => D.probe i k sc) 2 volume
  let B' (i : Fin D.count) := L ^ (3 / 2 : ℝ) * B i
  have hr : 0 < r j := by unfold r; positivity
  have hLinv : 0 ≤ (L ^ 3)⁻¹ := by positivity
  have hBound (i : Fin D.count) (k : Space3) (p : Component) : ‖probe i k p‖ ≤ B' i := by
    simp only [probe, dilate, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _), B']
    exact mul_le_mul_of_nonneg_left (probe_scalar_sup (D.probes i).1 (D.probes i).2 (L • k) p)
      (Real.rpow_nonneg hL.le _)
  have hMeas (i : Fin D.count) (p : Component) : Measurable (fun k => probe i k p) :=
    (continuous_const.mul (((D.probes i).1.2.1 p 0).continuous.comp (continuous_const_smul L))).measurable
  have hProbe (i : Fin D.count) (p : Component) : MemLp (fun k => probe i k p) 2 volume :=
    (dilate_valid hL (D.probes i).1.1).1 p
  obtain ⟨A₀, hA₀, hBound₀⟩ := countPairAnalysis_exists S (countCap S hbar ((r j)^3)) ((r j)^3)
    (countCap_supp S hbar _) (by positivity) (r j) hr (countCap_norm S hbar _) probe B'
    (fun i => mul_nonneg (Real.rpow_nonneg hL.le _) lpNorm_nonneg) hBound hMeas hProbe
  rw [physical_countCap F] at hA₀
  have hEq := count_pair_realizes_unique S (F.number.P (Iic ((r j)^3))) (r j) probe hA₀ hA
  subst A₀
  have hPow : (L ^ (3 / 2 : ℝ)) ^ 2 = L ^ 3 := by
    rw [pow_two, ← Real.rpow_add hL, show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num]
    exact Real.rpow_natCast L 3
  have hCap : (r j)^3 / (r j)^2 = r j := by field_simp
  have hSquare (i k : Fin D.count) :
      ‖A i k‖ ^ 2 ≤ L^3 * ((2 * Real.pi)^3 * B i ^ 2 * ((Fintype.card Component : ℝ) * C k ^ 2) * (r j)^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg (A i k)) (hBound₀ i k) 2).trans_eq ?_
    have hSpin := scalar_spin_sum_sq (D.probes k).1.1 (D.probes k).2 hL
    rw [Real.sq_sqrt (by positivity), hCap]
    simp only [B', probe, mul_pow, hPow, hSpin]
    rw [Real.sq_sqrt (by positivity)]
    change (2 ^ 3 * Real.pi ^ 3) * (L ^ 3 * B i ^ 2 * ((Fintype.card Component : ℝ) * C k ^ 2)) *
      (r j)^2 = _
    ring
  constructor
  · rw [norm_smul, Real.norm_of_nonneg hLinv]
    exact mul_le_mul_of_nonneg_left (fractionPairOperator_norm_le M _ _ A) hLinv
  · rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i, ∑ k, (L ^ 3)⁻¹ * (‖M‖ * (L^3 * ((2 * Real.pi)^3 * B i ^ 2 *
          ((Fintype.card Component : ℝ) * C k ^ 2) * (r j)^2))) := by
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hSquare i k) (norm_nonneg _)) hLinv
      _ = ∑ i, ∑ k, (((2 * Real.pi)^3 * (Fintype.card Component : ℝ)) *
          ((r j)^2 * ‖M‖)) * (B i ^ 2 * C k ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        field_simp
      _ = _ := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        change _ = (r j)^2 * ‖M‖ * ((2 * Real.pi)^3 * (Fintype.card Component : ℝ) *
          (∑ i, B i ^ 2) * (∑ k, C k ^ 2))
        ring

/-- The same sharp two-leg price with the actual corrected middle's
order-zero and order-two compact symbol bounds displayed. -/
theorem native_sharp_corrected_pair_operator_norm_price {c : Constants} (x : Realized c)
    {s : Schedule} {j : ℕ} (D : Stage s j) (M : Op x.H) {M₀ M₂ : ℝ}
    (hM : ‖M‖ ≤ M₀ + (r j)⁻¹ ^ 2 * ((D.modes.d : ℝ) / 2 * M₂))
    {A : RegularCutPairAnalysis x.H (Fin D.count)}
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors x.F) (x.F.number.P (Iic ((r j)^3))) (r j)
      (fun i => dilate (length c (r j)) (D.probe i)) A) :
    let F := NativeAntiWickOperator.sectors x.F
    let U := spatialTranslation F c.hbar
    let L := length c (r j)
    let Z := (L ^ 3)⁻¹ • fractionPairOperator M U (spatialTranslation_cont F c.hbar) A
    let E := (r j)^2 * (M₀ + (r j)⁻¹ ^ 2 * ((D.modes.d : ℝ) / 2 * M₂)) * native_pair_probe_norm_price D
    ‖Z‖ ≤ E ∧ (L ^ 3)⁻¹ * (∑ i, ∑ k, ‖M‖ * ‖A i k‖ ^ 2) ≤ E := by
  have hr : 0 < r j := by unfold r; positivity
  have hL : 0 < length c (r j) := mul_pos hr (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))
  obtain ⟨hNorm, hSq⟩ := native_sharp_pair_operator_norm_price x.F D hL M hA
  have hCost := hSq.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hM (sq_nonneg (r j))) (native_pair_probe_norm_price_nonneg D))
  exact ⟨hNorm.trans hCost, hCost⟩

/-- A uniform polynomial bound for the product of the middle's corrected
symbol price and the two undilated probe prices yields the hypothesis on
the actual analysis maps in the smooth-window rapid comparison. -/
theorem native_sharp_pair_operator_norm_price_eventually {c : Constants} (x : Realized c)
    {s : Schedule} (D : ∀ j, Stage s j) (M : ℕ → Op x.H)
    (A : ∀ j, RegularCutPairAnalysis x.H (Fin (D j).count))
    (hA : ∀ᶠ R : ℝ in atTop, ∀ j, active R j →
      CountPairRealizes (NativeAntiWickOperator.sectors x.F) (x.F.number.P (Iic ((r j)^3))) (r j)
        (fun i => dilate (length c (r j)) ((D j).probe i)) (A j))
    (E : ℕ → ℝ) (hM : ∀ᶠ R : ℝ in atTop, ∀ j, active R j → ‖M j‖ ≤ E j)
    {C q : ℝ} (hPrice : ∀ᶠ R : ℝ in atTop, ∀ j, active R j →
      E j * native_pair_probe_norm_price (D j) ≤ C * R ^ q) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j →
      ((length c (r j))^3)⁻¹ * (∑ i, ∑ k, ‖M j‖ * ‖A j i k‖ ^ 2) ≤ (16 * C) * R ^ (q + 2) := by
  filter_upwards [hA, hM, hPrice, eventually_gt_atTop (0 : ℝ)] with R hReal hMiddle hBound hR j ha
  have hr : 0 < r j := by unfold r; positivity
  have hL : 0 < length c (r j) := mul_pos hr (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))
  have hProbe := native_pair_probe_norm_price_nonneg (D j)
  have hProduct : ‖M j‖ * native_pair_probe_norm_price (D j) ≤ C * R ^ q :=
    (mul_le_mul_of_nonneg_right (hMiddle j ha) hProbe).trans (hBound j ha)
  have hC : 0 ≤ C * R ^ q := (mul_nonneg (norm_nonneg _) hProbe).trans hProduct
  refine (native_sharp_pair_operator_norm_price x.F (D j) hL (M j) (hReal j ha)).2.trans ?_
  calc
    (r j)^2 * ‖M j‖ * native_pair_probe_norm_price (D j) ≤ (r j)^2 * (C * R ^ q) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hProduct (sq_nonneg _)
    _ ≤ (4 * R)^2 * (C * R ^ q) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le ha.2 2) hC
    _ = _ := by
      rw [Real.rpow_add hR, Real.rpow_ofNat]
      ring

end QG.Scalar.Geometry.NativeFractionPairOperator
