import QG.Scalar.Laboratory.Resets.FockEnergyRows
import QG.Boson.GraphCore

/-! Ordinary joint moments from a marked physical removal row. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Boson.Removal Recognition

private theorem shiftedSum_power_le {n : ℕ} (d : ℕ) (w : Fin n → ℝ) (hw : ∀ i, 1 ≤ w i) :
    (1 + ∑ i, w i)^(2*d) ≤ 1 + ((n : ℝ)+1)^(2*d) * ∑ i, (w i^d)^2 := by
  classical
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ w
      ⟨0, Finset.mem_univ _⟩
    have hsum : (∑ i, w i) ≤ (↑(n+1) : ℝ) * w j := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum (fun i hi => hmax i hi)
    have hw₀ (i : Fin (n+1)) : 0 ≤ w i := zero_le_one.trans (hw i)
    have hs₀ : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw₀ i
    have hbase : 1 + ∑ i, w i ≤ ((↑(n+1) : ℝ)+1) * w j := by
      rw [add_mul, one_mul]
      linarith only [hsum, hw j]
    have hp : w j^(2*d) = (w j^d)^2 := by rw [← pow_mul, Nat.mul_comm]
    calc
      _ ≤ (((↑(n+1) : ℝ)+1) * w j)^(2*d) :=
        pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ ((↑(n+1) : ℝ)+1)^(2*d) * ∑ i, (w i^d)^2 := by
        rw [mul_pow, hp]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i _ => sq_nonneg (w i^d)) hj) (by positivity)
      _ ≤ _ := le_add_of_nonneg_left zero_le_one

/-- The absorbed occupation factor and the outgoing momentum power of a
single marked leg, in physical Lebesgue and spin-counting measure. -/
def pathResetJointPowerRows {H : Hilbert} (S : Sectors H) (hbar : ℝ) (d : ℕ)
    (v : H.E) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (((k : ℝ)+2)^(2*d)) *
    ∫⁻ p : Modes 1 × Modes k, ENNReal.ofReal (((1 + hbar * ‖p.1.1 0‖)^d)^2) *
      ENNReal.ofReal (‖raw (S.wave (1+k) v) p.1 p.2‖^2) ∂(dm 1).prod (dm k)

set_option maxHeartbeats 900000 in
private theorem jointLaw_shellIntegral {H : Hilbert} (S : Sectors H) (hbar : ℝ)
    (v : H.E) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a, f a ∂(S.jointEnergy hbar 1).law v) =
      ∑' k, ∫⁻ p : Modes k, f ((shellEnergy hbar 1).value k p.1) *
        ENNReal.ofReal (‖S.wave k v p.1 p.2‖^2) ∂dm k := by
  let A := shellEnergy hbar 1
  change (∫⁻ a, f a ∂(A.spectral S).law v) = _
  rw [A.spectral_law S, lintegral_sum_measure, ENNReal.tsum_sigma']
  apply tsum_congr
  intro k
  have hprod : AEMeasurable (fun p : Modes k => f (A.value k p.1) *
      ENNReal.ofReal (‖S.wave k v p.1 p.2‖^2)) (dm k) :=
    ((hf.comp ((A.measurable k).comp measurable_fst)).aemeasurable).mul
      (((sector_memLp (S.valid k v)).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal)
  change _ = ∫⁻ p : Modes k, f (A.value k p.1) *
    ENNReal.ofReal (‖S.wave k v p.1 p.2‖^2) ∂volume.prod Measure.count
  rw [lintegral_prod_symm _ hprod, lintegral_count]
  apply tsum_congr
  intro j
  rw [lintegral_map hf (A.label_measurable ⟨k,j⟩)]
  have hμ : weight (waveMeasure ⟨k,j⟩) (S.coordinate ⟨k,j⟩ v) =
      volume.withDensity (fun p => ENNReal.ofReal (‖S.wave k v p j‖^2)) := by
    apply withDensity_congr_ae
    filter_upwards [S.coordinate_ae ⟨k,j⟩ v] with p hp
    simp only [hp]
  rw [hμ]
  let density (p : Shell k) := ENNReal.ofReal (‖S.wave k v p j‖^2)
  have hdensity : AEMeasurable density volume :=
    (((S.valid k v).1 j).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal
  change (∫⁻ p, (f ∘ A.value k) p ∂volume.withDensity density) =
    ∫⁻ p, f (A.value k p) * density p ∂volume
  rw [lintegral_withDensity_eq_lintegral_mul₀ hdensity ((hf.comp (A.measurable k)).aemeasurable)]
  exact lintegral_congr fun p => mul_comm _ _

set_option maxHeartbeats 1000000 in
/-- A single outgoing leg controls each ordinary joint moment on the
physical field, with the squared Hilbert norm accounting for the vacuum. -/
theorem pathReset_jointPower_le_rows {H : Hilbert} (S : Sectors H) {hbar : ℝ}
    (hh : 0 ≤ hbar) (d : ℕ) (v : H.E) :
    (∫⁻ a, ENNReal.ofReal ((1 + max a 0)^(2 * (d : ℝ))) ∂(S.jointEnergy hbar 1).law v) ≤
      ENNReal.ofReal (‖v‖^2) + pathResetJointPowerRows S hbar d v := by
  let w (p : Space3) := 1 + hbar * ‖p‖
  let W (p : Space3) := ENNReal.ofReal ((w p^d)^2)
  let f (a : ℝ) := ENNReal.ofReal ((1 + max a 0)^(2 * (d : ℝ)))
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hW : Measurable W := by dsimp [W, w]; fun_prop
  have hw (p : Space3) : 1 ≤ w p := le_add_of_nonneg_right (mul_nonneg hh (norm_nonneg _))
  let mass (k : ℕ) (p : Modes k) := ENNReal.ofReal (‖S.wave k v p.1 p.2‖^2)
  let row (k : ℕ) := ∫⁻ p : Modes k, (∑ i, W (p.1 i)) * mass k p ∂dm k
  let tail (k : ℕ) := ENNReal.ofReal (((k : ℝ)+1)^(2*d)) * row k
  have hm (k : ℕ) : AEMeasurable (mass k) (dm k) :=
    (((sector_memLp (S.valid k v)).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal)
  have hnorm : (∑' k, ∫⁻ p, mass k p ∂dm k) = ENNReal.ofReal (‖v‖^2) := by
    let M (k : ℕ) := ∫ p : Modes k, ‖S.wave k v p.1 p.2‖^2 ∂dm k
    have hs : HasSum M (‖v‖^2) := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact (Complex.hasSum_re (S.inner v v)).congr_fun fun k => sector_integral_sq (S.valid k v)
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => sq_nonneg _) hs.summable]
    apply tsum_congr
    intro k
    exact (ofReal_integral_eq_lintegral_ofReal
      ((sector_memLp (S.valid k v)).integrable_norm_pow (by decide))
      (ae_of_all _ fun _ => sq_nonneg _)).symm
  have hbound (k : ℕ) :
      (∫⁻ p : Modes k, f ((shellEnergy hbar 1).value k p.1) * mass k p ∂dm k) ≤
        (∫⁻ p, mass k p ∂dm k) + tail k := by
    unfold tail row
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' (hm k)]
    apply lintegral_mono
    intro p
    let s := ∑ i, w (p.1 i)
    have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => zero_le_one.trans (hw (p.1 i))
    have he : (shellEnergy hbar 1).value k p.1 = s := by
      simp only [shellEnergy, s, w, add_comm (hbar * _) (1 : ℝ)]
    have hc : f ((shellEnergy hbar 1).value k p.1) =
        ENNReal.ofReal ((1 + s)^(2*d)) := by
      dsimp only [f]
      have hd : 2 * (d : ℝ) = ((2*d : ℕ) : ℝ) := by push_cast; ring
      rw [he, max_eq_left hs, hd, Real.rpow_natCast]
    change f ((shellEnergy hbar 1).value k p.1) * mass k p ≤
      mass k p + ENNReal.ofReal (((k : ℝ)+1)^(2*d)) * ((∑ i, W (p.1 i)) * mass k p)
    rw [← mul_assoc, ← one_add_mul, hc]
    apply mul_le_mul' ?_ le_rfl
    refine (ENNReal.ofReal_le_ofReal (shiftedSum_power_le d _ fun i => hw (p.1 i))).trans_eq ?_
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  change (∫⁻ a, f a ∂(S.jointEnergy hbar 1).law v) ≤ _
  rw [jointLaw_shellIntegral S hbar v hf]
  refine (ENNReal.tsum_le_tsum hbound).trans_eq ?_
  rw [ENNReal.tsum_add, hnorm]
  congr 1
  rw [tsum_eq_zero_add' ENNReal.summable, show tail 0 = 0 by simp [tail, row], zero_add]
  apply tsum_congr
  intro k
  rw [Nat.add_comm k 1]
  have hr : row (1+k) = ∫⁻ p : Modes 1 × Modes k, W (p.1.1 0) *
      ENNReal.ofReal (‖raw (S.wave (1+k) v) p.1 p.2‖^2) ∂(dm 1).prod (dm k) :=
    weighted_removed_row_lintegral hW (S.valid (1+k) v)
  have hk : ((1+k : ℕ) : ℝ)+1 = (k : ℝ)+2 := by push_cast; ring
  change ENNReal.ofReal ((((1+k : ℕ) : ℝ)+1)^(2*d)) * row (1+k) = _
  rw [hk, hr]

end QG.Scalar.Laboratory
