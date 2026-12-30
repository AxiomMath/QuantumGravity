import QG.Scalar.Laboratory.Resets.FockEnergyRows
import QG.Scalar.Geometry.CalibrationNative.PhysicalEnergyWindow

/-! The extra correction leg in the original physical removal coordinates. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.PhysicalCorrectionRemovalPrice
open ScalarModel ScalarModel.BH Boson Boson.Removal Recognition QG.Spectral QG.Scalar.Fields
open QG.Scalar.Laboratory PhysicalEnergyWindow

/-- The native cut weight pulls back to `r²` times the physical active
weight at the exact calibration length. -/
theorem activeWeight_dilation (c : Constants) (s : Schedule) (j : ℕ) (k : Space3) :
    (r j)^2 * activeWeight c s j k =
      if ‖length c (r j) • k‖ ≤ (s.band j)^2 then ‖length c (r j) • k‖ else 0 := by
  have hr : 0 < r j := by unfold r; positivity
  have hℓ : 0 ≤ c.length := Real.sqrt_nonneg _
  have hScale : ‖length c (r j) • k‖ = r j * frequency c k := by
    have hL : 0 ≤ length c (r j) := mul_nonneg hr.le hℓ
    rw [norm_smul, Real.norm_of_nonneg hL]
    unfold length frequency
    ring
  rw [hScale]
  unfold activeWeight scaledEdge
  split_ifs with h
  · field_simp [hr.ne']
  · ring

variable {H : Hilbert} {hbar : ℝ}

private def mass (S : Sectors H) (u : H.E) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((sectorInner (S.wave n u) (S.wave n u)).re)

private theorem mass_tsum (S : Sectors H) (u : H.E) :
    (∑' n, mass S u n) = ENNReal.ofReal (‖u‖^2) := by
  have hsum : HasSum (fun n => (sectorInner (S.wave n u) (S.wave n u)).re) (‖u‖^2) := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact Complex.hasSum_re (S.inner u u)
  have hnon (n : ℕ) : 0 ≤ (sectorInner (S.wave n u) (S.wave n u)).re := by
    rw [← sector_integral_sq (S.valid n u)]
    exact integral_nonneg fun _ => sq_nonneg _
  unfold mass
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnon hsum.summable]

private theorem mass_integral (S : Sectors H) (u : H.E) (n : ℕ) :
    mass S u n = ∫⁻ p : Modes n, ENNReal.ofReal (‖S.wave n u p.1 p.2‖ ^ 2) ∂dm n := by
  rw [mass, ← sector_integral_sq (S.valid n u), ofReal_integral_eq_lintegral_ofReal
    ((sector_memLp (S.valid n u)).integrable_norm_pow (by decide)) (ae_of_all _ fun _ => sq_nonneg _)]

/-- The physical removed row with weight `sqrt w`, measured in the
one-label and spectator product measure. The power is on the spectator
number only. -/
def weightedRemovalMass (S : Sectors H) (w : Space3 → ℝ) (m : ℕ) (v : H.E) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((1+(n : ℝ))^m)^2) *
    (∫⁻ p : Modes 1 × Modes n, ENNReal.ofReal (w (p.1.1 0)) *
      ENNReal.ofReal (‖raw (S.wave (1+n) v) p.1 p.2‖^2) ∂(dm 1).prod (dm n))

/-- One extra weighted annihilation costs at most one number order on the
original carrier. The coefficient is the one-particle weight bound and
is independent of the number of momentum and spin labels. -/
theorem weighted_removal_number_graph (S : Sectors H) {w : Space3 → ℝ} (hw : Measurable w)
    {W : ℝ} (hW : 0 ≤ W) (hw₀ : ∀ k, 0 ≤ w k) (hwW : ∀ k, w k ≤ W)
    (m : ℕ) {v z : H.E} (hz : Graph ((S.fock hbar).number.power (m+1 : ℕ)) v z) :
    (∑' n, weightedRemovalMass S w m v n) ≤ ENNReal.ofReal W * ENNReal.ofReal (‖z‖^2) := by
  rw [← mass_tsum S z, ← ENNReal.tsum_mul_left]
  have hTail : (∑' n, ENNReal.ofReal W * mass S z (n+1)) ≤
      ∑' n, ENNReal.ofReal W * mass S z n := by
    conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
    exact le_add_of_nonneg_left bot_le
  refine (ENNReal.tsum_le_tsum fun n => ?_).trans hTail
  rw [Nat.add_comm n 1, mass_integral]
  unfold weightedRemovalMass
  rw [← weighted_removed_row_lintegral hw.ennreal_ofReal (S.valid (1+n) v),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  have hWave : ∀ᵐ p : Modes (1+n) ∂dm (1+n),
      S.wave (1+n) z p.1 = powerSymbol (m+1 : ℕ) (1+n : ℕ) • S.wave (1+n) v p.1 :=
    Measure.quasiMeasurePreserving_fst.ae
      ((S.number_graph (powerMeas (m+1 : ℕ)) v z).mp hz (1+n))
  filter_upwards [hWave] with p hp
  have hp' := congrFun hp p.2
  simp only [Pi.smul_apply] at hp'
  rw [hp', norm_smul, mul_pow, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hw₀ _)]
  have hWeight : (∑ i : Fin (1+n), w (p.1 i)) ≤ (1+(n : ℝ))*W := by
    calc
      _ ≤ ∑ _ : Fin (1+n), W := Finset.sum_le_sum fun i _ => hwW (p.1 i)
      _ = _ := by simp [Nat.cast_add, nsmul_eq_mul]
  have hNumber : (1+(n : ℝ))^m ≤ (1+((1+n : ℕ) : ℝ))^m := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  have hNumber' : (1+(n : ℝ)) ≤ (1+((1+n : ℕ) : ℝ))^2 := by
    push_cast
    nlinarith
  have hGraphNorm : ‖powerSymbol (m+1 : ℕ) (1+n : ℕ)‖ = (1+((1+n : ℕ) : ℝ))^(m+1) := by
    rw [powerSymbol, Real.rpow_natCast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hGraphNorm, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hW]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  calc
    _ ≤ ((1+((1+n : ℕ) : ℝ))^m)^2 * ((1+(n : ℝ))*W) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hNumber 2) hWeight
        (Finset.sum_nonneg fun _ _ => hw₀ _) (by positivity)
    _ ≤ ((1+((1+n : ℕ) : ℝ))^m)^2 * ((1+((1+n : ℕ) : ℝ))^2*W) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNumber' hW) (sq_nonneg _)
    _ = _ := by rw [pow_succ (1+((1+n : ℕ) : ℝ)) m, mul_pow]; ring

/-- The extra weighted row on an active spectral cap has a bounded
ordinary norm square. The bound is independent of the total occupation. -/
theorem weighted_removal_active_cap (S : Sectors H) {w : Space3 → ℝ} (hw : Measurable w)
    (hw₀ : ∀ k, 0 ≤ w k) (cap : ℝ) (v : H.E) :
    let E := (sharpAdditiveObservable w hw).spectral S
    (∑' n, weightedRemovalMass S w 0 (E.P (Set.Iic cap) v) n) ≤
      ENNReal.ofReal cap * ENNReal.ofReal (‖v‖^2) := by
  intro E
  let D := sharpAdditiveObservable w hw
  let u := E.P (Set.Iic cap) v
  rw [← mass_tsum S v, ← ENNReal.tsum_mul_left]
  have hTail : (∑' n, ENNReal.ofReal cap * mass S v (1+n)) ≤
      ∑' n, ENNReal.ofReal cap * mass S v n := by
    conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
    simpa only [Nat.add_comm 1] using
      (le_add_of_nonneg_left (bot_le : 0 ≤ ENNReal.ofReal cap * mass S v 0) :
        _ ≤ _ + ∑' n, ENNReal.ofReal cap * mass S v (1+n))
  refine (ENNReal.tsum_le_tsum fun n => ?_).trans hTail
  rw [mass_integral]
  unfold weightedRemovalMass
  simp only [pow_zero, one_pow, ENNReal.ofReal_one, one_mul]
  rw [← weighted_removed_row_lintegral hw.ennreal_ofReal (S.valid (1+n) u),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hu : ∀ᵐ p : Modes (1+n) ∂dm (1+n),
      S.wave (1+n) u p.1 = if D.value (1+n) p.1 ∈ Set.Iic cap then S.wave (1+n) v p.1 else 0 :=
    Measure.quasiMeasurePreserving_fst.ae (D.spectral_event S (Set.Iic cap) measurableSet_Iic (1+n) v)
  apply lintegral_mono_ae
  filter_upwards [hu] with p hp
  rw [hp, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hw₀ _)]
  by_cases h : D.value (1+n) p.1 ≤ cap
  · rw [ite_eq_left (Set.mem_Iic.mpr h)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl
  · simp [Set.mem_Iic, h]

end QG.Scalar.Geometry.PhysicalCorrectionRemovalPrice
