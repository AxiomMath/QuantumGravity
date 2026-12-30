import QG.Scalar.Laboratory.Resets.ResetComovingTrilinear

/-! High-band fibre mass of the actual physical white cubic. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson

open private resetLog_cube from QG.Scalar.Laboratory.Resets.ResetComovingSymbol

/-- Three physical incident-band projections of the comoving cubic.
The factor six changes the primitive polarization to the source's
trilinear `B_L/L`. -/
def faceHighBandSymbol (h : Space3 → ℝ) (R L : ℝ)
    (K : Shell 3 → Spins 3 → ℂ) (k : Shell 3) (a : Spins 3) : ℂ :=
  if ∀ i, R < h (k i) then 6 * resetComovingSymbol L K k a else 0

theorem faceHighBandSymbol_measurable {h : Space3 → ℝ} (hm : Measurable h)
    (R L : ℝ) {K : Shell 3 → Spins 3 → ℂ} {a : Spins 3}
    (hK : Measurable fun k => K k a) : Measurable fun k => faceHighBandSymbol h R L K k a := by
  have hd : Measurable fun k : Shell 3 => fun i => L⁻¹ • k i :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply i).const_smul L⁻¹
  have hs : MeasurableSet {k : Shell 3 | ∀ i, R < h (k i)} := by
    rw [show {k : Shell 3 | ∀ i, R < h (k i)} = ⋂ i : Fin 3, {k : Shell 3 | R < h (k i)} by
      ext k
      simp]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hm.comp (measurable_pi_apply i))
  have hf : Measurable (fun k : Shell 3 => 6 * resetComovingSymbol L K k a) :=
    measurable_const.mul (measurable_const.mul (hK.comp hd))
  have he : (fun k : Shell 3 => faceHighBandSymbol h R L K k a) =
      {k | ∀ i, R < h (k i)}.indicator (fun k => 6 * resetComovingSymbol L K k a) := by
    funext k
    by_cases hk : ∀ i, R < h (k i)
    · have hs' : k ∈ {q : Shell 3 | ∀ i, R < h (q i)} := hk
      rw [Set.indicator_of_mem hs', faceHighBandSymbol, ite_eq_left hk]
    · have hs' : k ∉ {q : Shell 3 | ∀ i, R < h (q i)} := hk
      rw [Set.indicator_of_notMem hs', faceHighBandSymbol, ite_eq_right hk]
  rw [he]
  exact hf.indicator hs

private theorem faceHighBandSymbol_uv (cut : ShearCut) {C L : ℝ} (hL : 0 < L)
    {K : Shell 3 → Spins 3 → ℂ} (hK : ∀ k a, ‖K k a‖ ≤ C * resetCutRatio cut k)
    (k : Shell 3) (a : Spins 3) (j : Fin 3) (hj : 2 < ‖k j‖ / L) :
    resetComovingSymbol L K k a = 0 := by
  let p : Shell 3 := fun i => L⁻¹ • k i
  have hp : cut.weight p = 0 := by
    by_contra hc
    have hb := (weight_small cut p hc).1
    have h1 : 1 ≤ (2 : ℝ)^cut.first := one_le_pow₀ (by norm_num)
    have h2 : ‖p j‖ ≤ Real.sqrt (∑ i, ‖p i‖ ^ 2) :=
      (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mpr
        (Finset.single_le_sum (fun i _ => sq_nonneg ‖p i‖) (Finset.mem_univ j))
    have h3 : ‖p j‖ = ‖k j‖ / L := by
      change ‖L⁻¹ • k j‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), div_eq_mul_inv, mul_comm]
    rw [h3] at h2
    exact (not_lt_of_ge (h2.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) h1))) (hb.trans hj)
  have hzero : K p a = 0 := norm_le_zero_iff.mp (by simpa [resetCutRatio, hp] using hK p a)
  exact mul_eq_zero_of_right _ hzero

def faceFibreConstant (C : ℝ) : ℝ :=
  ((volume : Measure Space3) (Metric.closedBall 0 1)).toReal *
    (576 * 160 * (1 + Real.log 4) ^ 3 * C ^ 2)

theorem faceFibreConstant_nonneg (C : ℝ) : 0 ≤ faceFibreConstant C := by
  unfold faceFibreConstant
  have h : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  positivity

/-- The physical strong-cut Fourier symbol has uniformly bounded outgoing
square mass on each spin fibre in Lebesgue momentum measure. -/
theorem faceHighBand_outgoing (cut : ShearCut) {C L : ℝ} (hL : 1 ≤ L)
    {K : Shell 3 → Spins 3 → ℂ} (hKm : ∀ a, Measurable fun k => K k a)
    (hK : ∀ k a, ‖K k a‖ ≤ C * resetCutRatio cut k)
    {h : Space3 → ℝ} (hm : Measurable h) (R : ℝ) (a : Spins 3) (w : Space3) :
    let g := fun q => ‖faceHighBandSymbol h R L K (planeTriple (w,q)) a‖ ^ 2
    Integrable g ∧ (∫ q, g q) ≤ 36 * faceFibreConstant C := by
  let g := fun q => ‖faceHighBandSymbol h R L K (planeTriple (w,q)) a‖ ^ 2
  let f := fun q => ‖resetComovingSymbol L K (planeTriple (w,q)) a‖ ^ 2
  change Integrable g ∧ (∫ q, g q) ≤ _
  have hL' : 0 < L := zero_lt_one.trans_le hL
  by_cases hz : w = 0
  · have h0 (q : Space3) : g q = 0 := by
      have hk : cut.weight (fun i => L⁻¹ • planeTriple (w,q) i) = 0 := by
        by_contra hn
        exact (weight_small cut _ hn).2 0 (by simp [planeTriple, hz])
      have hh := hK (fun i => L⁻¹ • planeTriple (w,q) i) a
      rw [resetCutRatio, hk, zero_mul, zero_div, mul_zero, norm_le_zero_iff] at hh
      simp [g, faceHighBandSymbol, resetComovingSymbol, hh]
    rw [show g = 0 from funext h0]
    simp [mul_nonneg (by norm_num : 0 ≤ (36 : ℝ)) (faceFibreConstant_nonneg C)]
  by_cases hw : 2 < ‖w‖ / L
  · have h0 (q : Space3) : g q = 0 := by
      have he := faceHighBandSymbol_uv cut hL' hK (planeTriple (w,q)) a 0 hw
      simp [g, faceHighBandSymbol, he]
    rw [show g = 0 from funext h0]
    simp [mul_nonneg (by norm_num : 0 ≤ (36 : ℝ)) (faceFibreConstant_nonneg C)]
  obtain ⟨hf, hfMass⟩ := resetComovingSymbol_outgoingWeighted cut hL' (hKm a) (fun k => hK k a) hz 0
  have hf' : Integrable f := by simpa only [f, mul_zero, pow_zero, mul_one] using hf
  have hMass : (∫ q, f q) ≤ faceFibreConstant C := by
    let r := ‖w‖ / L
    have hr : 0 < r := div_pos (norm_pos_iff.mpr hz) hL'
    have hr2 : r ≤ 2 := le_of_not_gt hw
    have hlog : 0 ≤ Real.log (2 + 2 / r) := Real.log_nonneg (by
      have := div_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hr.le
      linarith)
    have hrad : r^2 * (Real.sqrt (Real.log (2 + 2 / r)))^6 ≤
        160 * (1 + Real.log 4)^3 := by
      rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Real.sq_sqrt hlog]
      have he := resetLog_cube hr (by norm_num : (0 : ℝ) < 1)
      norm_num at he
      apply he.trans
      have h2 : r^2 ≤ (2 : ℝ)^2 := pow_le_pow_left₀ hr.le hr2 2
      have hh : 0 ≤ (1 + Real.log 4)^3 := by
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
        positivity
      gcongr
      linarith
    have hRaw : (∫ q, f q) ≤ C ^ 2 * (576 *
        ((volume : Measure Space3) (Metric.closedBall 0 1)).toReal *
        r^2 * (Real.sqrt (Real.log (2 + 2 / r)))^6) := by
      simpa only [r, f, mul_zero, pow_zero, mul_one] using hfMass
    refine hRaw.trans ?_
    unfold faceFibreConstant
    calc
      _ = (C^2 * 576 * ((volume : Measure Space3) (Metric.closedBall 0 1)).toReal) *
        (r^2 * (Real.sqrt (Real.log (2 + 2 / r)))^6) := by ring
      _ ≤ (C^2 * 576 * ((volume : Measure Space3) (Metric.closedBall 0 1)).toReal) *
        (160 * (1 + Real.log 4)^3) := mul_le_mul_of_nonneg_left hrad (by positivity)
      _ = _ := by ring
  have hg : Measurable g :=
    (((faceHighBandSymbol_measurable hm R L (hKm a)).comp
      (firstLeg_plane_measurable w)).norm.pow_const 2)
  have hle (q : Space3) : g q ≤ 36 * f q := by
    by_cases hh : ∀ i, R < h (planeTriple (w,q) i)
    · simp only [g, f, faceHighBandSymbol, ite_eq_left hh, norm_mul, mul_pow]
      norm_num
    · simp only [g, faceHighBandSymbol, ite_eq_right hh, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (by norm_num) (sq_nonneg _)
  have hI : Integrable g := (hf'.const_mul 36).mono' hg.aestronglyMeasurable (ae_of_all _ fun q =>
    (Real.norm_of_nonneg (sq_nonneg _)).symm ▸ hle q)
  refine ⟨hI, (integral_mono hI (hf'.const_mul 36) hle).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hMass (by norm_num)

/-- Per-spin physical contraction against any incident white amplitude.
The uniform constant quantifies over the original shear and all physical
regulators and thresholds. -/
theorem faceHighBand_firstLeg (cut : ShearCut) {C L : ℝ} (hL : 1 ≤ L)
    {K : Shell 3 → Spins 3 → ℂ} (hKm : ∀ a, Measurable fun k => K k a)
    (hK : ∀ k a, ‖K k a‖ ≤ C * resetCutRatio cut k)
    {h : Space3 → ℝ} (hm : Measurable h) (R : ℝ) (a : Spins 3) {u : Amp} (hu : Amplitude u) :
    let G := firstLeg (a 0) (fun k => faceHighBandSymbol h R L K k a) u
    MemLp G 2 volume ∧ (∫ p, ‖G p‖^2) ≤ 36 * faceFibreConstant C * normAmp u ^ 2 := by
  let S := fun k => faceHighBandSymbol h R L K k a
  let G := firstLeg (a 0) S u
  let F (p : Space3 × Space3) := ‖S (planeTriple p) * u p.1 (a 0)‖^2
  have hSm : Measurable S := faceHighBandSymbol_measurable hm R L (hKm a)
  have hPlane : Measurable (planeTriple : Space3 × Space3 → Shell 3) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
    · exact measurable_fst.neg.sub measurable_snd
  have hFm : AEStronglyMeasurable F (volume : Measure (Space3 × Space3)) :=
    (((hSm.comp hPlane).aestronglyMeasurable).mul
      ((hu.1 (a 0)).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)).norm.pow 2
  let D := 36 * faceFibreConstant C
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (faceFibreConstant_nonneg C)
  have hrow (w : Space3) : Integrable (fun q => F (w,q)) ∧ (∫ q, F (w,q)) ≤ D * ‖u w (a 0)‖^2 := by
    obtain ⟨hi, hb⟩ := faceHighBand_outgoing cut hL hKm hK hm R a w
    change Integrable (fun q => ‖S (planeTriple (w,q))‖^2) at hi
    change (∫ q, ‖S (planeTriple (w,q))‖^2) ≤ D at hb
    simp only [F, norm_mul, mul_pow]
    refine ⟨hi.mul_const _, ?_⟩
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  have hslice : Integrable fun w => ∫ q, F (w,q) := by
    apply ((hu.1 (a 0)).integrable_norm_pow (by decide)).const_mul D |>.mono'
    · have h := hFm
      rw [Measure.volume_eq_prod] at h
      exact h.integral_prod_right'
    · apply ae_of_all
      intro w
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact (hrow w).2
  have hFI : Integrable F (volume : Measure (Space3 × Space3)) := by
    rw [Measure.volume_eq_prod] at hFm ⊢
    rw [integrable_prod_iff hFm]
    have hn (w q : Space3) : ‖F (w,q)‖ = F (w,q) := Real.norm_of_nonneg (sq_nonneg _)
    exact ⟨ae_of_all _ fun w => (hrow w).1, by simpa only [hn] using hslice⟩
  let T (p : Space3 × Space3) := (-p.1-p.2, p.1)
  have hT : MeasurePreserving T volume volume := plane_pair 2 0 (by decide)
  have hGm := firstLeg_meas (a 0) hSm hu
  change MemLp G 2 volume ∧ (∫ p, ‖G p‖^2) ≤ D * normAmp u^2
  refine ⟨(memLp_two_iff_integrable_sq_norm hGm).mpr (hT.integrable_comp_of_integrable hFI), ?_⟩
  change (∫ p, F (T p)) ≤ _
  rw [plane_integral_comp hT hFm]
  rw [Measure.volume_eq_prod] at hFI ⊢
  rw [integral_prod F hFI]
  exact integral_mono hslice (((hu.1 (a 0)).integrable_norm_pow (by decide)).const_mul D) (fun w => (hrow w).2) |>.trans
    (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (component_sq_le (a 0) hu) hD)

end QG.Scalar.Laboratory
