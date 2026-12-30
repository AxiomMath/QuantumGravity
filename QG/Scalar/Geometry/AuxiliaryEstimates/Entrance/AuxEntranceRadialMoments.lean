import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxEntranceGraphMoments

/-! Radial shifted frequency moments from the three coordinate moments. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem norm_pow_le_axis_powers (v : Space3) (n : ℕ) :
    ‖v‖^n ≤ (3 : ℝ)^n * ∑ i : Axis, |v i|^n := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i : Axis => |v i|)
    Finset.univ_nonempty
  have hSq : ‖v‖^2 ≤ (3 * |v i|)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ j : Axis, |v i|^2 := Finset.sum_le_sum fun j hj => by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hi j hj) _
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Axis, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        nlinarith [sq_nonneg |v i|]
  have hv : ‖v‖ ≤ 3 * |v i| := by
    by_contra! h
    exact (not_lt_of_ge hSq) (pow_lt_pow_left₀ h (by positivity) (by decide))
  calc
    _ ≤ (3 * |v i|)^n := pow_le_pow_left₀ (norm_nonneg _) hv _
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (fun (j : Axis) _ => pow_nonneg (abs_nonneg (v j)) n) (Finset.mem_univ i)) (by positivity)

private theorem shiftedNormMoment_lt_top {p : ℝ≥0∞} (hp : 1 ≤ p) {Q : ℝ} {n : ℕ}
    {f : ModeDensity} (hf : ∀ l, AEStronglyMeasurable (f l) volume)
    (hi : ∀ i : Axis,
      (∑' l : ℤ, eLpNorm (fun k => (shiftedFrequency Q l k i : ℂ)^n * f l k) p volume) < ⊤) :
    (∑' l : ℤ, eLpNorm (fun k => (‖shiftedFrequency Q l k‖ : ℂ)^n * f l k) p volume) < ⊤ := by
  let C : ℝ := 3^n
  let g (l : ℤ) (i : Axis) (k : Space3) := (shiftedFrequency Q l k i : ℂ)^n * f l k
  have hg (l : ℤ) (i : Axis) : AEStronglyMeasurable (g l i) volume := by
    refine (Continuous.aestronglyMeasurable ?_).mul (hf l)
    unfold shiftedFrequency
    fun_prop
  have hBound (l : ℤ) :
      eLpNorm (fun k => (‖shiftedFrequency Q l k‖ : ℂ)^n * f l k) p volume ≤
        ‖C‖ₑ * ∑ i : Axis, eLpNorm (g l i) p volume := by
    calc
      _ ≤ eLpNorm (C • (∑ i : Axis, fun k => ‖g l i k‖)) p volume := by
        have hc : Continuous (fun k => (‖shiftedFrequency Q l k‖ : ℂ)^n) := by
          unfold shiftedFrequency
          fun_prop
        apply eLpNorm_mono_real (hc.aestronglyMeasurable.mul (hf l))
        intro k
        change ‖(‖shiftedFrequency Q l k‖ : ℂ)^n * f l k‖ ≤
          C * (∑ i : Axis, fun x => ‖g l i x‖) k
        rw [Finset.sum_apply]
        unfold g
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm]
        rw [← Finset.sum_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (norm_pow_le_axis_powers _ n) (norm_nonneg (f l k))
      _ ≤ _ := by
        rw [eLpNorm_const_smul]
        apply mul_le_mul' le_rfl
        refine (eLpNorm_sum_le hp).trans ?_
        apply Finset.sum_le_sum
        intro i _
        exact (eLpNorm_norm _ (hg l i)).le
  refine (ENNReal.tsum_le_tsum hBound).trans_lt ?_
  simp only [ENNReal.tsum_mul_left, Axis, Fin.sum_univ_three, ENNReal.tsum_add]
  exact ENNReal.mul_lt_top enorm_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hi 0,hi 1⟩,hi 2⟩)

/-- All shifted radial moments retain the original envelope weight and
all three weighted first-derivative prices of the Newton graph. -/
theorem auxModeCost_shiftedNormMoment_of_axisMoments {Q : ℝ} {s n : ℕ}
    (z : ModeGraph Q)
    (h : ∀ i : Axis,
      auxModeCost s Q (fun l k => (shiftedFrequency Q l k i : ℂ)^n * graphDensity s z l k) < ⊤) :
    auxModeCost s Q (fun l k => (‖shiftedFrequency Q l k‖ : ℂ)^n * graphDensity s z l k) < ⊤ := by
  let b (i : Axis) (l : ℤ) (k : Space3) :=
    (shiftedFrequency Q l k i : ℂ)^n * graphDensity s z l k
  let g (l : ℤ) (k : Space3) := (‖shiftedFrequency Q l k‖ : ℂ)^n * graphDensity s z l k
  have hsplit (f : ModeDensity) : auxModeCost s Q f =
      (∑' l, eLpNorm (weightedMode s f l) 1 volume) + ∑ j : Axis,
        ((∑' l, eLpNorm (graphDerivative Q s f j l) 1 volume) +
          ∑' l, eLpNorm (graphDerivative Q s f j l) 2 volume) := by
    unfold auxModeCost graphDerivative weightedMode
    simp only [Axis, Fin.sum_univ_three, ENNReal.tsum_add]
  have hv (w : ℤ → Space3 → ℝ) (l : ℤ) :
      weightedMode s (fun l k => (w l k : ℂ)^n * graphDensity s z l k) l =
        fun k => (w l k : ℂ)^n * weightedMode s (graphDensity s z) l k := by
    funext k
    unfold weightedMode
    ring
  have hd (w : ℤ → Space3 → ℝ) (j : Axis) (l : ℤ) :
      graphDerivative Q s (fun l k => (w l k : ℂ)^n * graphDensity s z l k) j l =
        fun k => (w l k : ℂ)^n * graphDerivative Q s (graphDensity s z) j l k := by
    funext k
    unfold graphDerivative
    rw [hv]
    ring
  change auxModeCost s Q g < ⊤
  rw [hsplit]
  refine ENNReal.add_lt_top.mpr ⟨?_, ENNReal.sum_lt_top.mpr fun j hj => ?_⟩
  · simp only [g,hv]
    apply shiftedNormMoment_lt_top le_rfl (fun l => weightedMode_measurable (graphDensity_aestronglyMeasurable s z l))
    intro i
    have hBound := (ENNReal.add_lt_top.mp ((hsplit (b i)) ▸ h i)).1
    simpa only [b,hv] using hBound
  · refine ENNReal.add_lt_top.mpr ⟨?_,?_⟩
    all_goals
      simp only [g,hd]
      apply shiftedNormMoment_lt_top (by norm_num)
      · intro l
        have hM : Continuous (fun k => auxModeMultiplier Q j l k) := by
          unfold auxModeMultiplier
          fun_prop
        exact hM.aestronglyMeasurable.mul (weightedMode_measurable (graphDensity_aestronglyMeasurable s z l))
      · intro i
        have hBound := ENNReal.sum_lt_top.mp (ENNReal.add_lt_top.mp ((hsplit (b i)) ▸ h i)).2 j hj
        first
        | simpa only [b,hd] using (ENNReal.add_lt_top.mp hBound).1
        | simpa only [b,hd] using (ENNReal.add_lt_top.mp hBound).2

end QG.Scalar.Geometry.AuxiliaryPrice
