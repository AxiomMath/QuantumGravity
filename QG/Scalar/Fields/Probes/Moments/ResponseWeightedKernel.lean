import QG.Scalar.Fields.Probes.Moments.ResponseWeightedFibre
import QG.Boson.Removal.Spin

/-! Hilbert--Schmidt control of the actual cubic contraction with the two
order `23 / 30` inverse momentum weights. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Fields
open QG.Boson ScalarModel WhiteSymbol Removal
open private firstLeg_apply from QG.Boson.Removal.Spin

/-- Attach one half of the order `23 / 15` momentum weight to each leg. -/
def responseWeightedPlane (K : MomentumPair → ℂ) (p : MomentumPair) : ℂ :=
  K p * (‖p.1‖ ^ (-23 / 30 : ℝ) : ℝ) * (‖p.2‖ ^ (-23 / 30 : ℝ) : ℝ)

private theorem responseLabelWeight_le (z : Space3) :
    ‖z‖ ^ (-8 / 15 : ℝ) ≤ labelWeight 0 z := by
  unfold labelWeight
  simp only [pow_zero, one_mul]
  by_cases hz : z = 0
  · simp [hz]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  by_cases h : ‖z‖ ≤ 1
  · exact (Real.rpow_le_rpow_of_exponent_ge hn h (by norm_num)).trans
      (le_add_of_nonneg_left zero_le_one)
  · exact (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge h) (by norm_num)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hn.le _))

private theorem responseLabelSquare_le (g : Amp) (a : Component) (z : Space3) :
    ‖g z a‖ ^ 2 * ‖z‖ ^ (-16 / 15 : ℝ) ≤ ‖weightAmp (labelWeight 0) g z a‖ ^ 2 := by
  have hw : 0 ≤ labelWeight 0 z := by unfold labelWeight; positivity
  have hpow : (‖z‖ ^ (-8 / 15 : ℝ)) ^ 2 = ‖z‖ ^ (-16 / 15 : ℝ) := by
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    norm_num
  rw [weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw,
    mul_pow, mul_comm, ← hpow]
  gcongr
  exact responseLabelWeight_le z

private theorem responseFibre_plane_le {K : Shell 3 → ℂ} {B : ℝ}
    (hK : ∀ k, (∑ j, k j = 0) → ‖K k‖ ≤ B / Real.sqrt (responseMinRadius k))
    (g : Amp) (a : Component) (p : MomentumPair) :
    ‖responseWeightedPlane (firstLeg a K g) p‖ ^ 2 ≤
      (B ^ 2 * ‖g (-p.1 - p.2) a‖ ^ 2) * responseFibre (p.1 + p.2) p.1 := by
  let k : Shell 3 := ![-p.1 - p.2, p.1, p.2]
  have hk : ∑ j, k j = 0 := by
    simp only [Fin.sum_univ_three]
    change -p.1 - p.2 + p.1 + p.2 = 0
    abel
  have hmin : responseMinRadius k = min ‖p.1‖ (min ‖p.2‖ ‖p.1 + p.2‖) := by
    change min ‖-p.1 - p.2‖ (min ‖p.1‖ ‖p.2‖) = _
    rw [show -p.1 - p.2 = -(p.1 + p.2) by abel, norm_neg]
    rw [min_left_comm, min_comm ‖p.1 + p.2‖ ‖p.2‖]
  have hmin' : 0 ≤ responseMinRadius k := by unfold responseMinRadius; positivity
  have hpow (v : Space3) : (‖v‖ ^ (-23 / 30 : ℝ)) ^ 2 = ‖v‖ ^ (-23 / 15 : ℝ) := by
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    norm_num
  rw [responseWeightedPlane, firstLeg_apply]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    mul_pow, hpow]
  change ‖K k‖ ^ 2 * ‖g (-p.1 - p.2) a‖ ^ 2 * ‖p.1‖ ^ (-23 / 15 : ℝ) *
    ‖p.2‖ ^ (-23 / 15 : ℝ) ≤ _
  have hh := pow_le_pow_left₀ (norm_nonneg _) (hK k hk) 2
  rw [div_pow, Real.sq_sqrt hmin'] at hh
  calc
    _ ≤ (B ^ 2 / responseMinRadius k) * ‖g (-p.1 - p.2) a‖ ^ 2 *
      ‖p.1‖ ^ (-23 / 15 : ℝ) * ‖p.2‖ ^ (-23 / 15 : ℝ) := by gcongr
    _ = _ := by rw [responseFibre, add_sub_cancel_left, hmin]; ring

set_option maxHeartbeats 1000000 in
/-- The first-leg contraction in the installed removal API satisfies the
    weighted bound on Lebesgue momentum pairs. The bound uses the existing
    degree-zero label norm and is uniform in the cutoff through `B`. -/
theorem response_firstLeg_weighted : ∃ D : ℝ, 0 < D ∧ ∀ {K : Shell 3 → ℂ} {B : ℝ},
    0 ≤ B → Measurable K →
    (∀ k, (∑ j, k j = 0) → ‖K k‖ ≤ B / Real.sqrt (responseMinRadius k)) →
    ∀ {g : Amp}, Amplitude g → Amplitude (weightAmp (labelWeight 0) g) → ∀ a : Component,
      MemLp (responseWeightedPlane (firstLeg a K g)) 2 volume ∧
        (∫ p, ‖responseWeightedPlane (firstLeg a K g) p‖ ^ 2) ≤
          (D * B ^ 2) * normAmp (weightAmp (labelWeight 0) g) ^ 2 := by
  obtain ⟨D, hD, hFibre⟩ := response_weighted_fibre
  refine ⟨D, hD, fun {K B} _hB hKm hK {g} hg hw a => ?_⟩
  let F (p : MomentumPair) := (B ^ 2 * ‖g p.1 a‖ ^ 2) * responseFibre (-p.1) p.2
  let G (z : Space3) := (D * B ^ 2) * ‖weightAmp (labelWeight 0) g z a‖ ^ 2
  have hFg : AEStronglyMeasurable (fun p : MomentumPair => ‖g p.1 a‖ ^ 2) volume :=
    ((hg.1 a).aestronglyMeasurable.norm.pow 2).comp_fst
  have hsign : Measurable (fun p : MomentumPair => (-p.1, p.2)) := by fun_prop
  have hFf : Measurable (fun p : MomentumPair => responseFibre (-p.1) p.2) :=
    measurable_responseFibre.comp hsign
  have hFm : AEStronglyMeasurable F volume :=
    (aestronglyMeasurable_const.mul hFg).mul hFf.aestronglyMeasurable
  have hG : Integrable G volume := ((hw.1 a).integrable_norm_pow (by decide)).const_mul _
  have hFn (z u : Space3) : 0 ≤ F (z, u) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (responseFibre_nonneg _ _)
  have hFibInt (z : Space3) : Integrable (fun u => F (z, u)) volume := by
    change Integrable (fun u => (B ^ 2 * ‖g z a‖ ^ 2) * responseFibre (-z) u) volume
    exact ((hFibre (-z)).1).const_mul _
  have hFibBound (z : Space3) : (∫ u, F (z, u)) ≤ G z := by
    change (∫ u, (B ^ 2 * ‖g z a‖ ^ 2) * responseFibre (-z) u) ≤ _
    have hf := (hFibre (-z)).2
    rw [norm_neg] at hf
    rw [integral_const_mul]
    calc
      _ ≤ (B ^ 2 * ‖g z a‖ ^ 2) * (D * ‖z‖ ^ (-16 / 15 : ℝ)) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
      _ = (D * B ^ 2) * (‖g z a‖ ^ 2 * ‖z‖ ^ (-16 / 15 : ℝ)) := by ring
      _ ≤ G z := mul_le_mul_of_nonneg_left (responseLabelSquare_le g a z) (by positivity)
  have hFi : Integrable F volume := by
    apply (integrable_prod_iff hFm).mpr
    refine ⟨ae_of_all _ hFibInt, hG.mono' hFm.norm.integral_prod_right' (ae_of_all _ fun z => ?_)⟩
    have he : (∫ u, ‖F (z, u)‖) = ∫ u, F (z, u) :=
      integral_congr_ae (ae_of_all _ fun u => Real.norm_of_nonneg (hFn z u))
    rw [he, Real.norm_of_nonneg (integral_nonneg (hFn z))]
    exact hFibBound z
  have hiG : (∫ p, F p) ≤ ∫ z, G z := by
    change (∫ p, F p ∂(volume : Measure Space3).prod volume) ≤ _
    rw [integral_prod _ hFi]
    exact integral_mono hFi.integral_prod_left hG hFibBound
  let T (p : MomentumPair) := (-p.1 - p.2, p.1)
  have hT : MeasurePreserving T volume volume := plane_pair 2 0 (by decide)
  have hFT : Integrable (fun p => F (T p)) volume := hT.integrable_comp_of_integrable hFi
  let L := responseWeightedPlane (firstLeg a K g)
  have hW : Measurable (fun k : Space3 => ((‖k‖ ^ (-23 / 30 : ℝ) : ℝ) : ℂ)) := by fun_prop
  have hLm : AEStronglyMeasurable L volume :=
    ((firstLeg_meas a hKm hg).mul (hW.comp measurable_fst).aestronglyMeasurable).mul
      (hW.comp measurable_snd).aestronglyMeasurable
  have hdom (p : MomentumPair) : ‖L p‖ ^ 2 ≤ F (T p) := by
    have h := responseFibre_plane_le hK g a p
    simpa only [L, F, T, show -(-p.1 - p.2) = p.1 + p.2 by abel] using h
  have hLi : MemLp L 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hLm).mpr
    refine hFT.mono' (hLm.norm.pow 2) (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hdom p
  refine ⟨hLi, (integral_mono (hLi.integrable_norm_pow (by decide)) hFT hdom).trans ?_⟩
  rw [plane_integral_comp hT hFm]
  apply hiG.trans
  rw [show (∫ z, G z) = (D * B ^ 2) * ∫ z, ‖weightAmp (labelWeight 0) g z a‖ ^ 2 from
    integral_const_mul _ _]
  exact mul_le_mul_of_nonneg_left (component_sq_le a hw) (by positivity)

/-- The shift used by `spin_pair_symbols`, contracted against the same
    symmetrized cut cubic, has uniform squared norm with both inverse weights. -/
theorem response_cut_weighted_shift (c : Constants) :
    ∃ (T : Shell 3 → Spins 3 → ℂ) (C : ℝ), 0 < C ∧
      (∀ cut f p, cutDensity c cut (white c.hbar f) p = ∑ a : Spins 3,
        spinTriple (a 0) (a 1) (a 2) (fun k => scaledSymbol c cut T k a) f f f p) ∧
      ∀ cut (f : Amp), Amplitude f → Amplitude (weightAmp (labelWeight 0) f) → ∀ a : Spins 3,
        let K := fun k => average (scaledSymbol c cut T) k a
        let g := frameRep (shift f)
        MemLp (responseWeightedPlane (firstLeg (a 0) K g)) 2 volume ∧
          (∫ p, ‖responseWeightedPlane (firstLeg (a 0) K g) p‖ ^ 2) ≤
            C * normAmp (weightAmp (labelWeight 0) f) ^ 2 := by
  obtain ⟨T, B, hB, hm, hd, hbound⟩ := response_cut_cubic_symbols c
  obtain ⟨D, hD, hpair⟩ := response_firstLeg_weighted
  refine ⟨T, (D * B ^ 2) * 4, by positivity, hd, fun cut f hf hw a => ?_⟩
  let K := fun k => average (scaledSymbol c cut T) k a
  let g := frameRep (shift f)
  have hg : Amplitude g := (frameRep_real (shift f)).1
  obtain ⟨hwg, hnorm⟩ := weighted_shift_bound (labelWeight 0)
    (fun k => by simp only [labelWeight, norm_neg]) hf hw
  have hKm : Measurable K := measurable_average (fun b => measurable_scaledSymbol c cut hm b) a
  obtain ⟨hL, hcost⟩ := hpair hB.le hKm (fun k hk => hbound cut k a hk) hg hwg (a 0)
  refine ⟨hL, hcost.trans ?_⟩
  calc
    _ ≤ (D * B ^ 2) * (2 * normAmp (weightAmp (labelWeight 0) f)) ^ 2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2) (by positivity)
    _ = _ := by ring

end QG.Scalar.Fields
