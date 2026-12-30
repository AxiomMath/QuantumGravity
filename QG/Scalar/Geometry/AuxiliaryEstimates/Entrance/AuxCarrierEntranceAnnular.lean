import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialCarrierExtension

/-! Rescaling the global entrance Sobolev norms onto a fixed spatial annulus. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem eLpNorm_spatialDilate {r : ℝ} (hr : 0 < r) {p : ℝ≥0∞} (hp : p ≠ ∞)
    {f : Function3} (hf : Continuous f) :
    eLpNorm (fun x => f (r • x)) p volume =
      ENNReal.ofReal (r ^ (-(3 * (1 / p).toReal) : ℝ)) * eLpNorm f p volume := by
  have hpres : MeasurePreserving (fun x : Space3 => r • x) volume
      (ENNReal.ofReal ((r ^ (3 : ℕ))⁻¹) • volume) := by
    refine ⟨measurable_const_smul _, ?_⟩
    rw [Measure.map_addHaar_smul volume hr.ne', finrank_euclideanSpace_fin,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))]
  change eLpNorm (f ∘ (r • ·)) p volume = _
  rw [eLpNorm_comp_measurePreserving (hf.aestronglyMeasurable.smul_measure _) hpres,
    eLpNorm_smul_measure_of_ne_top hp f _ hf.aestronglyMeasurable, smul_eq_mul]
  congr 1
  rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)) (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_mul hr.le]
  congr 2
  push_cast
  ring

private theorem partialD_spatialDilate {r : ℝ} {f : Function3} (hf : ContDiff ℝ 1 f)
    (i : Axis) : partialD (fun x => f (r • x)) i = r • (fun x => partialD f i (r • x)) := by
  let D : Space3 →L[ℝ] Space3 := r • ContinuousLinearMap.id ℝ Space3
  have hD (x : Space3) : HasFDerivAt (fun y : Space3 => r • y) D x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_smul r
  funext x
  have hComp : fderiv ℝ (fun y => f (r • y)) x = fderiv ℝ f (r • x) ∘SL D :=
    ((hf.differentiable one_ne_zero (r • x)).hasFDerivAt.comp x (hD x)).fderiv
  rw [partialD, hComp]
  simp [D, partialD]

/-- The rescaled value also has the same radius factor in `L⁴` on a
fixed shell, paid for by its global `L⁶` norm. -/
theorem annular_eLpNorm_four {f : Function3} (hf : Continuous f) (A : Set Space3)
    {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x => f (r • x)) 4 (volume.restrict A) ≤ ENNReal.ofReal (r ^ (-1 / 2 : ℝ)) *
      (volume A ^ (1 / 12 : ℝ) * eLpNorm f 6 volume) := by
  let g : Function3 := fun x => f (r • x)
  have hSix : eLpNorm g 6 volume = ENNReal.ofReal (r ^ (-1 / 2 : ℝ)) * eLpNorm f 6 volume := by
    rw [show g = fun x => f (r • x) from rfl, eLpNorm_spatialDilate hr (by norm_num) hf]
    norm_num [ENNReal.toReal_div]
  have hLo := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict A)
    (p := 4) (q := 6) (by norm_num) (show Continuous g from hf.comp (by fun_prop)).aestronglyMeasurable
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hLo
  norm_num [ENNReal.toReal_ofNat] at hLo
  calc
    _ ≤ eLpNorm g 6 (volume.restrict A) * volume A ^ (1 / 12 : ℝ) := hLo
    _ ≤ eLpNorm g 6 volume * volume A ^ (1 / 12 : ℝ) :=
      mul_le_mul' (eLpNorm_mono_measure g Measure.restrict_le_self) le_rfl
    _ = _ := by rw [hSix]; ac_rfl

/-- On any fixed finite-volume set the rescaled value in `L²` is controlled
by the global value in `L⁶`, and each rescaled derivative in `L²` by its
global physical derivative in `L²`. Both have the factor `r⁻¹ᐟ²`. -/
theorem annular_eLpNorm_value_and_gradient {f : Function3} (hf : ContDiff ℝ 1 f)
    (A : Set Space3) {r : ℝ} (hr : 0 < r) :
    let g : Function3 := fun x => f (r • x)
    let J := ENNReal.ofReal (r ^ (-1 / 2 : ℝ))
    eLpNorm g 2 (volume.restrict A) ≤ J * (volume A ^ (1 / 3 : ℝ) * eLpNorm f 6 volume) ∧
    ∀ i : Axis, eLpNorm (partialD g i) 2 (volume.restrict A) ≤ J * eLpNorm (partialD f i) 2 volume := by
  let g : Function3 := fun x => f (r • x)
  let J := ENNReal.ofReal (r ^ (-1 / 2 : ℝ))
  change eLpNorm g 2 (volume.restrict A) ≤ J * (_ * _) ∧ _
  have hSix : eLpNorm g 6 volume = J * eLpNorm f 6 volume := by
    rw [show g = fun x => f (r • x) from rfl, eLpNorm_spatialDilate hr (by norm_num) hf.continuous]
    norm_num [J, ENNReal.toReal_div]
  refine ⟨?_, fun i => ?_⟩
  · have hLo := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict A)
      (p := 2) (q := 6) (by norm_num) (show Continuous g from hf.continuous.comp (by fun_prop)).aestronglyMeasurable
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hLo
    norm_num [ENNReal.toReal_ofNat] at hLo
    calc
      _ ≤ eLpNorm g 6 (volume.restrict A) * volume A ^ (1 / 3 : ℝ) := hLo
      _ ≤ eLpNorm g 6 volume * volume A ^ (1 / 3 : ℝ) :=
        mul_le_mul' (eLpNorm_mono_measure g Measure.restrict_le_self) le_rfl
      _ = _ := by rw [hSix]; ac_rfl
  · have hD := partialD_continuous hf i
    have hnorm : eLpNorm (partialD g i) 2 volume = J * eLpNorm (partialD f i) 2 volume := by
      rw [show g = fun x => f (r • x) from rfl, partialD_spatialDilate hf,
        eLpNorm_const_smul, eLpNorm_spatialDilate hr (by norm_num) hD,
        Real.enorm_eq_ofReal hr.le, ← mul_assoc, ← ENNReal.ofReal_mul hr.le]
      congr 2
      simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      calc
        r * r ^ (-(3 * (1 / 2)) : ℝ) = r ^ (1 : ℝ) * r ^ (-(3 * (1 / 2)) : ℝ) := by
          rw [Real.rpow_one]
        _ = r ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add hr]; norm_num
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq hnorm

/-- The fixed annular domain can be any bounded shell. The constant may
depend on the entrance phase data and the set, and is independent of `r`. -/
theorem CarrierEntranceSlice.annular_eLpNorm {c : Constants} {Q : ℝ} {u : CarrierData}
    {a : ℝ → Aux} (E : CarrierEntranceSlice c Q u a) (t : ℝ) (j : AuxiliarySlot)
    {A : Set Space3} (hA : volume A < ∞) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ r : ℝ, 0 < r →
      let g : Function3 := fun x => auxiliarySlot (a t) j (r • x)
      eLpNorm g 2 (volume.restrict A) ≤ ENNReal.ofReal (r ^ (-1 / 2 : ℝ)) * K ∧
      ∀ i : Axis, eLpNorm (partialD g i) 2 (volume.restrict A) ≤ ENNReal.ofReal (r ^ (-1 / 2 : ℝ)) * K := by
  let f := auxiliarySlot (a t) j
  obtain ⟨hf, _, hRate, hValue⟩ := (E.slice t).regular f (auxiliarySlot_mem (a t) j)
  let C := volume A ^ (1 / 3 : ℝ) * eLpNorm f 6 volume
  let D := ∑ i : Axis, eLpNorm (partialD f i) 2 volume
  have hC : C < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hA.ne)
    hValue.eLpNorm_lt_top
  have hD : D < ∞ := ENNReal.sum_lt_top.mpr fun i _ => (hRate i).eLpNorm_lt_top
  refine ⟨C + D, ENNReal.add_lt_top.mpr ⟨hC, hD⟩, fun r hr => ?_⟩
  obtain ⟨hVal, hGrad⟩ := annular_eLpNorm_value_and_gradient (hf.of_le (by decide)) A hr
  refine ⟨hVal.trans (mul_le_mul' le_rfl le_self_add), fun i => (hGrad i).trans ?_⟩
  exact mul_le_mul' le_rfl ((Finset.single_le_sum (fun k _ => (zero_le : 0 ≤ eLpNorm (partialD f k) 2 volume))
    (Finset.mem_univ i)).trans le_add_self)

/-- Every spatial derivative of the rescaled free profile decays to every
polynomial order on any shell of positive inner radius. `w = 1` also
accounts for the rescaling of the prescribed free momentum. -/
theorem rapid_annular_iteratedFDeriv {f : Periodic} (hf : Rapid f) (hfReg : SmoothPeriodic f)
    (Q : ℝ) {η : ℝ} (hη : 0 < η) (m n w : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t r : ℝ) (x : Space3), 0 < r → η ≤ ‖x‖ →
      r ^ (m + w) * ‖iteratedFDeriv ℝ n (fun y => alongCarrier Q t f (r • y)) x‖ ≤ C := by
  let d := m + w + n
  obtain ⟨C, hC⟩ := hf.bounds hfReg Q d n
  refine ⟨max 0 C / η ^ d, div_nonneg (le_max_left _ _) (pow_nonneg hη.le _), ?_⟩
  intro t r x hr hx
  let L : Space3 →L[ℝ] Space3 := r • ContinuousLinearMap.id ℝ Space3
  have hL : ‖L‖ ≤ r := by
    dsimp only [L]
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (ContinuousLinearMap.norm_id_le)
  have hfDiff : ContDiff ℝ n (alongCarrier Q t f) := by
    obtain ⟨g, hg⟩ := hf.trace hfReg Q t
    rw [← hg]
    exact g.smooth'.of_le (by simp)
  have hder : ‖iteratedFDeriv ℝ n (fun y => alongCarrier Q t f (r • y)) x‖ ≤
      ‖iteratedFDeriv ℝ n (alongCarrier Q t f) (r • x)‖ * r ^ n := by
    change ‖iteratedFDeriv ℝ n (alongCarrier Q t f ∘ L) x‖ ≤ _
    rw [L.iteratedFDeriv_comp_right hfDiff x le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL _) (norm_nonneg _)
  have hηr : η ^ d * r ^ d ≤ ‖r • x‖ ^ d := by
    rw [← mul_pow, norm_smul, Real.norm_of_nonneg hr.le, mul_comm η r]
    exact pow_le_pow_left₀ (mul_nonneg hr.le hη.le) (mul_le_mul_of_nonneg_left hx hr.le) _
  apply (le_div_iff₀ (pow_pos hη _)).2
  calc
    _ ≤ (r ^ (m + w) * (‖iteratedFDeriv ℝ n (alongCarrier Q t f) (r • x)‖ * r ^ n)) * η ^ d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hder (pow_nonneg hr.le _)) (pow_nonneg hη.le _)
    _ = (η ^ d * r ^ d) * ‖iteratedFDeriv ℝ n (alongCarrier Q t f) (r • x)‖ := by
      dsimp only [d]
      rw [pow_add r (m+w)]
      ac_rfl
    _ ≤ ‖r • x‖ ^ d * ‖iteratedFDeriv ℝ n (alongCarrier Q t f) (r • x)‖ :=
      mul_le_mul_of_nonneg_right hηr (norm_nonneg _)
    _ ≤ _ := (hC t (r • x)).trans (le_max_right _ _)

end QG.Scalar.Geometry.AuxiliaryPrice
