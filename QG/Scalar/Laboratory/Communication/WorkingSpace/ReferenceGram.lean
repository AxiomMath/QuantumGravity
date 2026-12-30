import QG.Scalar.Laboratory.Communication.WorkingSpace.ReferenceWeight

/-! The reference mixed Gram and its literal inverse approach the identity
entry by entry at every inverse power of the dilation. -/

noncomputable section
open Filter
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Boson QG.Scalar.Laboratory
open private referenceCut from QG.Scalar.Laboratory.Controls.LowGram

variable {c : Constants} (x : Realized c) {ι : Type} [Fintype ι]

abbrev referenceGram (q p : ι → Amp) (L : ℝ) : Matrix ι ι ℝ :=
  workingGram (referenceCut x L ∘ q) (referenceCut x L ∘ p)

private theorem reference_pair_difference {q₀ p₀ q₁ p₁ : Amp}
    (hq₀ : Amplitude q₀) (hp₀ : Amplitude p₀)
    (hq₁ : Amplitude q₁) (hp₁ : Amplitude p₁) :
    pairAmp q₁ p₁ - pairAmp q₀ p₀ =
      pairAmp (q₁ - q₀) p₁ + pairAmp q₀ (p₁ - p₀) := by
  rw [← ampLp_inner hq₁ hp₁, ← ampLp_inner hq₀ hp₀,
    ← ampLp_inner (amplitude_sub hq₁ hq₀) hp₁, ← ampLp_inner hq₀ (amplitude_sub hp₁ hp₀),
    ampLp_sub hq₁ hq₀, ampLp_sub hp₁ hp₀, inner_sub_left, inner_sub_right]
  abel

private theorem reference_norm_add_error {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) :
    normAmp a ≤ normAmp b + normAmp (a - b) := by
  rw [← ampLp_norm ha, ← ampLp_norm hb, ← ampLp_norm (amplitude_sub ha hb), ampLp_sub ha hb]
  calc
    _ = ‖ampLp b + (ampLp a - ampLp b)‖ := congrArg norm (by abel)
    _ ≤ _ := norm_add_le _ _

theorem referenceGram_eventually {q p : ι → Amp} (h : Shift q p)
    (hq : ∀ i, WeightedLabel (q i)) (hp : ∀ i, WeightedLabel (p i)) (N : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ i j, |referenceGram x q p L i j - (1 : Matrix ι ι ℝ) i j| ≤
      (L ^ N)⁻¹ := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  let C := 2 * ((normAmp (p j) + 1) + normAmp (q i))
  have hqA := (h.1 i).1
  have hpA := (h.1 j).2
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop C,
    referenceCut_eventually x hqA (hq i) (N+1),
    referenceCut_eventually x hpA (hp j) (N+1),
    referenceCut_eventually x hpA (hp j) 0] with L hL hC hqe hpe hp₀
  let qL := referenceCut x L (q i)
  let pL := referenceCut x L (p j)
  have hqL : Amplitude qL := referenceCut_amplitude x hqA L
  have hpL : Amplitude pL := referenceCut_amplitude x hpA L
  have hpB : normAmp pL ≤ normAmp (p j) + 1 :=
    (reference_norm_add_error hpL hpA).trans (add_le_add le_rfl (by simpa using hp₀))
  have hOne : (1 : Matrix ι ι ℝ) i j = 2 * (pairAmp (q i) (p j)).im := by
    rw [Matrix.one_apply, (h.2 i j).2.2]
  let z := pairAmp (qL - q i) pL + pairAmp (q i) (pL - p j)
  have hEntry : referenceGram x q p L i j - (1 : Matrix ι ι ℝ) i j = 2 * z.im := by
    rw [hOne]
    change 2 * (pairAmp qL pL).im - 2 * (pairAmp (q i) (p j)).im = _
    rw [← mul_sub, ← Complex.sub_im, reference_pair_difference hqA hpA hqL hpL]
  calc
    _ = 2 * |z.im| := by rw [hEntry, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    _ ≤ 2 * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num)
    _ ≤ 2 * (normAmp (qL - q i) * normAmp pL + normAmp (q i) * normAmp (pL - p j)) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans <|
        add_le_add (pair_bound (amplitude_sub hqL hqA) hpL)
          (pair_bound hqA (amplitude_sub hpL hpA))) (by norm_num)
    _ ≤ 2 * ((L ^ (N+1))⁻¹ * (normAmp (p j) + 1) + normAmp (q i) * (L ^ (N+1))⁻¹) := by
      gcongr <;> exact Real.sqrt_nonneg _
    _ = C * (L ^ (N+1))⁻¹ := by dsimp only [C]; ring
    _ ≤ _ := reference_absorb_decay hL hC N

theorem referenceGram_tendsto {q p : ι → Amp} (h : Shift q p)
    (hq : ∀ i, WeightedLabel (q i)) (hp : ∀ i, WeightedLabel (p i)) :
    Tendsto (referenceGram x q p) atTop (𝓝 1) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  filter_upwards [referenceGram_eventually x h hq hp 1] with L hL
  simpa only [Real.dist_eq, pow_one] using hL i j

/-- The determinant and a common finite-entry bound for the inverse are
available on one tail. -/
theorem referenceGram_inv_eventually_bounded {q p : ι → Amp} (h : Shift q p)
    (hq : ∀ i, WeightedLabel (q i)) (hp : ∀ i, WeightedLabel (p i)) :
    ∀ᶠ L : ℝ in atTop, IsUnit (referenceGram x q p L).det ∧
      ∀ i j, |(referenceGram x q p L)⁻¹ i j| ≤ 2 := by
  let G := referenceGram x q p
  have hg : Tendsto G atTop (𝓝 1) := referenceGram_tendsto x h hq hp
  have hd : Tendsto (fun L => (G L).det) atTop (𝓝 1) := by
    simpa only [Function.comp_def, id_eq, Matrix.det_one] using
      (continuous_id.matrix_det.continuousAt (x := (1 : Matrix ι ι ℝ))).tendsto.comp hg
  have hUnit : ∀ᶠ L : ℝ in atTop, IsUnit (G L).det :=
    (hd.eventually_ne one_ne_zero).mono fun _ hs => isUnit_iff_ne_zero.mpr hs
  have hinv : ContinuousAt (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) 1 := by
    apply continuousAt_matrix_inv
    simp only [Matrix.det_one, Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have hT : Tendsto (fun L => (G L)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def, inv_one] using hinv.tendsto.comp hg
  refine hUnit.and (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)
  have hEntry := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hT i) j
  have hAbs : |(1 : Matrix ι ι ℝ) i j| < 2 := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  exact (hEntry.abs.eventually_lt_const hAbs).mono fun _ hh => hh.le

/-- The literal nonsingular inverse retains every inverse-power estimate. -/
theorem referenceGram_inv_eventually {q p : ι → Amp} (h : Shift q p)
    (hq : ∀ i, WeightedLabel (q i)) (hp : ∀ i, WeightedLabel (p i)) (N : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ i j, |(referenceGram x q p L)⁻¹ i j - (1 : Matrix ι ι ℝ) i j| ≤
      (L ^ N)⁻¹ := by
  let C : ℝ := Fintype.card ι * 2
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop C,
    referenceGram_eventually x h hq hp (N+1),
    referenceGram_inv_eventually_bounded x h hq hp] with L hL hC hG hInv
  let G := referenceGram x q p L
  have he : G⁻¹ - 1 = G⁻¹ * (1 - G) := by
    rw [mul_sub, mul_one, Matrix.nonsing_inv_mul _ hInv.1]
  intro i j
  change |(G⁻¹ - 1) i j| ≤ _
  rw [he, Matrix.mul_apply]
  calc
    _ ≤ ∑ k, |G⁻¹ i k * (1 - G) k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : ι, 2 * (L ^ (N+1))⁻¹ := Finset.sum_le_sum fun k _ => by
      rw [abs_mul, Matrix.sub_apply, abs_sub_comm]
      exact mul_le_mul (hInv.2 i k) (hG k j) (abs_nonneg _) (by norm_num)
    _ = C * (L ^ (N+1))⁻¹ := by simp [C, mul_assoc]
    _ ≤ (L ^ N)⁻¹ := reference_absorb_decay hL hC N

end QG.Scalar.Measurements.Laboratory
