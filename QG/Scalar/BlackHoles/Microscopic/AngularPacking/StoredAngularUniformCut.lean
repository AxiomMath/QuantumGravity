import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularFrameDerivatives
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularScaledBands

/-! An opening-independent shape cutoff with independent physical momentum and energy widths. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Canonical.BindingRanges
open QG.ScalarModel hiding coefficient
open QG.ScalarModel.BH hiding count numerator
open scoped Classical ContDiff Topology

namespace QG.Scalar.Microscopic.StoredAngularUniformCut

open StoredPartnerColumns (count)
open StoredPartnerRegularity StoredPolygonCoordinates StoredPartnerGeometry StoredAngularPull
open StoredAngularProfiles StoredAngularFixedSelectors StoredAngularExplicitSeeds
open StoredAngularFrame (orientation orientation_smooth orientation_rotate orientation_neg orientation_perm)
open private bump bump_bound bump_center from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellCutoffs
open private gate gate_diff pairCut_even pairCut_nonzero pairCut_zero from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularCut
open private numerator mass from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerHalfDensity
open private rotor_one_mem_degree from QG.Scalar.BlackHoles.Records.Outgoing.PreparedRotorGraph
open private momentum_perm from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellCutoffs
open private asRotation asRotation_apply from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonFrame

variable {c : Constants} {s : IdleLaw.Setting} {e m τ C δ : ℝ} {odd : Bool}

private theorem count_bounds (odd : Bool) : 1 ≤ (count odd : ℝ) ∧ (count odd : ℝ) ≤ 7 := by
  cases odd <;> norm_num [StoredPartnerColumns.count]

private theorem count_pos (odd : Bool) : 0 < count odd := by cases odd <;> decide

private def leg (odd : Bool) (v : Space3) : ℝ :=
  bump 1 (show (0 : ℝ) < 1/4 by norm_num) (((count odd : ℝ) * ‖v‖)^2)

private theorem leg_diff (odd : Bool) : ContDiff ℝ ∞ (leg odd) := by
  apply (bump 1 (show (0 : ℝ) < 1/4 by norm_num)).contDiff.comp
  simpa only [mul_pow] using
    (contDiff_const (c := (count odd : ℝ)^2)).mul (contDiff_norm_sq ℝ)

private theorem leg_bound {v : Space3} (h : leg odd v ≠ 0) :
    |(count odd : ℝ)*‖v‖ - 1| ≤ 1/4 := by
  have hb := abs_lt.mp (bump_bound h)
  have hz : 0 ≤ (count odd : ℝ)*‖v‖ := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have h₁ : (3/4 : ℝ) ≤ (count odd : ℝ)*‖v‖ := by
    by_contra! hn
    have hp := mul_self_le_mul_self hz hn.le
    nlinarith only [hp, hb.1]
  have h₂ : (count odd : ℝ)*‖v‖ ≤ 5/4 := by
    by_contra! hn
    have hp := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 5/4) hn.le
    nlinarith only [hp, hb.2]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem leg_seed (i : Fin (count odd)) : leg odd (normalized odd (1/10000) i) = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  have h := abs_le.mp (normalized_length (odd := odd) (by norm_num : (0:ℝ) ≤ 1/10000) le_rfl i)
  have hlo : (24/25 : ℝ) ≤ (count odd : ℝ) * ‖normalized odd (1/10000) i‖ := by linarith [h.1]
  have hhi : (count odd : ℝ) * ‖normalized odd (1/10000) i‖ ≤ 26/25 := by linarith [h.2]
  have h₁ := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 24/25) hlo
  have h₂ := mul_self_le_mul_self (show 0 ≤ (count odd : ℝ) * ‖normalized odd (1/10000) i‖ by positivity) hhi
  change |((count odd : ℝ) * ‖normalized odd (1/10000) i‖)^2 - 1| ≤ (1/4)/2
  exact abs_le.mpr ⟨by nlinarith only [h₁], by nlinarith only [h₂]⟩

private def coreCoefficient (e : ℝ) (odd : Bool) (hδ : 0 < δ) (p : Space3) (E : ℝ)
    (y : Shell (count odd)) : ℂ :=
  ↑(momentumCut hδ p * energyCut e hδ E * ∏ j, leg odd (y j))

private def coreRaw (c : Constants) (e : ℝ) (odd : Bool) (hδ : 0 < δ) : Shell (count odd) → ℂ :=
  numerator c (coreCoefficient e odd hδ)

private theorem coreRaw_pointwise {hδ : 0 < δ} (he : 0 < e) (hsmall : δ ≤ e/(64*count odd))
    {k : Shell (count odd)} (hk : coreRaw c e odd hδ k ≠ 0) :
    (∀ j, |frequency c (k j)-e/count odd| ≤ e/count odd/2) ∧
      |Body.energy c k-e| ≤ δ ∧ ‖Body.momentum c k‖ ≤ δ := by
  have hN : 0 < (count odd : ℝ) := Nat.cast_pos.mpr (count_pos odd)
  have hs : δ ≤ (e/count odd)/64 := by rwa [div_div, mul_comm (count odd : ℝ)]
  have hs' : δ ≤ e/64 := hs.trans (div_le_div_of_nonneg_right (div_le_self he.le (count_bounds odd).1) (by norm_num))
  have hraw : bump 0 (sq_pos_of_pos hδ) (‖Body.momentum c k‖^2) * bump e hδ (Body.energy c k) *
      ∏ j, leg odd (shape k j) ≠ 0 := fun hz => hk (Complex.ofReal_eq_zero.mpr hz)
  have hE := (bump_bound (right_ne_zero_of_mul (left_ne_zero_of_mul hraw))).le
  have hP := bump_bound (left_ne_zero_of_mul (left_ne_zero_of_mul hraw))
  rw [sub_zero, abs_of_nonneg (sq_nonneg (‖Body.momentum c k‖))] at hP
  have hP' : ‖Body.momentum c k‖ ≤ δ := by nlinarith [norm_nonneg (Body.momentum c k)]
  have hR : radius c k ≠ 0 := by
    intro hz
    have hd := radius_deviation c (count_pos odd) k
    rw [hz, sub_zero] at hd
    linarith only [(le_abs_self _).trans hd, (abs_le.mp hE).1, hP', hs', he]
  refine ⟨fun j => ?_, hE, hP'⟩
  have hleg := leg_bound (fun hz => (right_ne_zero_of_mul hraw) (Finset.prod_eq_zero (Finset.mem_univ j) hz))
  have hrest : |e*‖shape k j‖ - e/count odd| ≤ (e/count odd)/4 := by
    rw [show e*‖shape k j‖ - e/count odd = (e/count odd)*((count odd : ℝ)*‖shape k j‖ - 1) by field_simp,
      abs_mul, abs_of_pos (div_pos he hN)]
    exact (mul_le_mul_of_nonneg_left hleg (div_nonneg he.le hN.le)).trans_eq (by ring)
  have htime : |(Body.energy c k-e)*‖shape k j‖| ≤ δ := by
    rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (shape_norm_le_one k j)).trans hE
  have hdev := lab_rest_deviation c (count_pos odd) k hR j
  calc
    _ = |(frequency c (k j) - Body.energy c k * ‖shape k j‖) +
        ((Body.energy c k-e)*‖shape k j‖ + (e*‖shape k j‖-e/count odd))| := by ring_nf
    _ ≤ _ := by
      apply (abs_add_le _ _).trans
      have ha := abs_add_le ((Body.energy c k-e)*‖shape k j‖) (e*‖shape k j‖-e/count odd)
      linarith only [ha, htime, hrest, hdev, hP', hs, div_pos he hN]

private theorem coreRaw_support {hδ : 0 < δ} (he : 0 < e) (hsmall : δ ≤ e/(64*count odd)) :
    tsupport (coreRaw c e odd hδ) ⊆
      {k | (∀ j, |frequency c (k j)-e/count odd| ≤ e/count odd/2) ∧
        |Body.energy c k-e| ≤ δ ∧ ‖Body.momentum c k‖ ≤ δ} := by
  apply closure_minimal (fun k hk => coreRaw_pointwise he hsmall hk)
  have hfreq (j : Fin (count odd)) : Continuous (fun k : Shell (count odd) => frequency c (k j)) := by
    unfold frequency
    fun_prop
  have hE : Continuous (Body.energy c : Shell (count odd) → ℝ) :=
    continuous_finsetSum _ fun j _ => hfreq j
  change IsClosed ({k : Shell (count odd) | ∀ j, |frequency c (k j)-e/count odd| ≤ e/count odd/2} ∩
    ({k | |Body.energy c k-e| ≤ δ} ∩ {k | ‖Body.momentum c k‖ ≤ δ}))
  rw [show {k : Shell (count odd) | ∀ j, |frequency c (k j)-e/count odd| ≤ e/count odd/2} =
      (⋂ j, {k | |frequency c (k j)-e/count odd| ≤ e/count odd/2}) by ext k; simp]
  exact (isClosed_iInter fun j => isClosed_le (((hfreq j).sub continuous_const).abs) continuous_const).inter
    ((isClosed_le ((hE.sub continuous_const).abs) continuous_const).inter
      (isClosed_le (contDiff_momentum c).continuous.norm continuous_const))

private theorem coreRaw_regular {hδ : 0 < δ} (he : 0 < e) (hsmall : δ ≤ e/(64*count odd)) :
    tsupport (coreRaw c e odd hδ) ⊆ {k | Regular c k} := by
  intro k hk
  obtain ⟨hleg, _, hP⟩ := coreRaw_support he hsmall hk
  have hN : 0 < (count odd : ℝ) := Nat.cast_pos.mpr (count_pos odd)
  have hs : δ ≤ (e/count odd)/64 := by rwa [div_div, mul_comm (count odd : ℝ)]
  apply regular_of_momentum c (count_pos odd)
  intro j
  have hp := div_le_self (norm_nonneg (Body.momentum c k)) (count_bounds odd).1
  linarith only [(abs_le.mp (hleg j)).1, hp, hP, hs, div_pos he hN]

private theorem coreRaw_compact {hδ : 0 < δ} (he : 0 < e) (hsmall : δ ≤ e/(64*count odd)) :
    HasCompactSupport (coreRaw c e odd hδ) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Shell (count odd)) (2*(e/c.length)))
  intro k hk
  by_contra! hn
  apply hk
  have hb : 0 ≤ 2 * (e/c.length) := mul_nonneg (by norm_num) (div_nonneg he.le (length_pos c).le)
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hb]
  intro j
  have h := (abs_le.mp ((coreRaw_pointwise he hsmall hn).1 j)).2
  have hE := div_le_self he.le (count_bounds odd).1
  rw [show 2*(e/c.length) = (2*e)/c.length by ring, le_div_iff₀ (length_pos c), mul_comm ‖k j‖]
  rw [frequency] at h
  linarith

private theorem coreRaw_smooth {hδ : 0 < δ} (he : 0 < e) (hsmall : δ ≤ e/(64*count odd))
    {k : Shell (count odd)} (hk : k ∈ tsupport (coreRaw c e odd hδ)) :
    ContDiffAt ℝ ∞ (coreRaw c e odd hδ) k := by
  have hreg := coreRaw_regular he hsmall hk
  have hy := shape_contDiffAt hreg.2.1 hreg.2.2.1.ne'
  have hE := energy_contDiffAt (c := c) hreg.1
  change ContDiffAt ℝ ∞ (fun q : Shell (count odd) =>
    (↑(bump 0 (sq_pos_of_pos hδ) (‖Body.momentum c q‖^2) * bump e hδ (Body.energy c q) *
      ∏ j, leg odd (shape q j)) : ℂ)) k
  apply Complex.ofRealCLM.contDiff.contDiffAt.comp
  apply ContDiffAt.mul
  · exact (((bump 0 (sq_pos_of_pos hδ)).contDiff.comp
      ((contDiff_norm_sq ℝ).comp (contDiff_momentum c))).contDiffAt).mul
      ((bump e hδ).contDiff.contDiffAt.comp k hE)
  · apply contDiffAt_prod
    intro j _
    exact (leg_diff odd).contDiffAt.comp k ((contDiff_apply ℝ Space3 j).contDiffAt.comp k hy)

def fixedWeights (odd : Bool) : Fin 3 → ℝ → ℝ := weights odd (1/10000)

theorem fixedWeights_smooth (odd : Bool) (i : Fin 3) : ContDiff ℝ ∞ (fixedWeights odd i) :=
  weights_smooth odd _ i

private def seedDet (odd : Bool) : ℝ := orientation (fixedWeights odd) (normalized odd (1/10000))

private theorem seedDet_margin (odd : Bool) : (1/6000 : ℝ) ≤ seedDet odd :=
  orientation_margin (by norm_num) le_rfl

private theorem seedDet_pos (odd : Bool) : 0 < seedDet odd :=
  (by norm_num : (0:ℝ) < 1/6000).trans_le (seedDet_margin odd)

private def angularGate (odd : Bool) (y : Shell (count odd)) : ℂ :=
  gate (fixedWeights odd) (seedDet_pos odd) y

private theorem angularGate_smooth (odd : Bool) : ContDiff ℝ ∞ (angularGate odd) :=
  gate_diff (fixedWeights_smooth odd) (seedDet_pos odd)

private theorem angularGate_rotate (y : Shell (count odd)) {G : Mat3} (hG : spinFrame G) :
    angularGate odd (spun G y) = angularGate odd y := by
  simp only [angularGate, gate, orientation_rotate _ _ hG]

private def cutCoefficient (e : ℝ) (odd : Bool) (hδ : 0 < δ) (p : Space3) (E : ℝ)
    (y : Shell (count odd)) : ℂ := coreCoefficient e odd hδ p E y * angularGate odd y

private theorem coefficient_rotate (e : ℝ) (hδ : 0 < δ) (p : Space3) (E : ℝ)
    (y : Shell (count odd)) {G : Mat3} (hG : spinFrame G) :
    cutCoefficient e odd hδ (PolygonView.rotate G p) E (spun G y) = cutCoefficient e odd hδ p E y := by
  have hn : ‖PolygonView.rotate G p‖ = ‖p‖ := by
    rw [← asRotation_apply G hG p, (asRotation G hG).val.norm_map]
  simp only [cutCoefficient, coreCoefficient, momentumCut, angularGate_rotate _ hG, hn, leg, spun_norm hG]

private theorem coefficient_shape_rotate (e : ℝ) (hδ : 0 < δ) (p : Space3) (E : ℝ)
    (y : Shell (count odd)) {G : Mat3} (hG : spinFrame G) :
    cutCoefficient e odd hδ p E (spun G y) = cutCoefficient e odd hδ p E y := by
  simp only [cutCoefficient, coreCoefficient, angularGate_rotate _ hG, leg, spun_norm hG]

private theorem coefficient_neg (e : ℝ) (hδ : 0 < δ) (p : Space3) (E : ℝ)
    (y : Shell (count odd)) : cutCoefficient e odd hδ (-p) E (-y) = cutCoefficient e odd hδ p E y := by
  simp only [cutCoefficient, coreCoefficient, momentumCut, leg, Pi.neg_apply, norm_neg, angularGate, gate,
    orientation_neg, pairCut_even _ _]

private theorem coefficient_perm (e : ℝ) (hδ : 0 < δ) (p : Space3) (E : ℝ)
    (y : Shell (count odd)) (π : Equiv.Perm (Fin (count odd))) :
    cutCoefficient e odd hδ p E (y ∘ π) = cutCoefficient e odd hδ p E y := by
  simp only [cutCoefficient, coreCoefficient, angularGate, gate, orientation_perm, Function.comp_apply]
  rw [Equiv.prod_comp π (fun j => leg odd (y j))]

private theorem cut_at_seed (c : Constants) (he : 0 < e) (hδ : 0 < δ) (odd : Bool) :
    numerator c (cutCoefficient e odd hδ) (physicalSeed c e odd (1/10000)) ≠ 0 := by
  obtain ⟨hp, hE, hy⟩ := physicalSeed_read c he (by norm_num : (0:ℝ) ≤ 1/10000) le_rfl odd
  unfold numerator
  rw [hp, hE, hy]
  have hgate : angularGate odd (normalized odd (1/10000)) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact pairCut_nonzero (seedDet_pos odd) (abs_of_pos (seedDet_pos odd))
  simpa only [cutCoefficient, coreCoefficient, momentumCut, energyCut, leg_seed, Finset.prod_const_one, norm_zero,
    zero_pow (by decide : 2 ≠ 0), bump_center, mul_one, Complex.ofReal_one, one_mul] using hgate

private theorem cut_raw_split (hδ : 0 < δ) : numerator c (cutCoefficient e odd hδ) =
    coreRaw c e odd hδ * (angularGate odd ∘ shape) := rfl

private theorem cut_raw_subset (hδ : 0 < δ) :
    tsupport (numerator c (cutCoefficient e odd hδ)) ⊆ tsupport (coreRaw c e odd hδ) := by
  rw [cut_raw_split]
  exact tsupport_mul_subset_left

private theorem cut_raw_margin (he : 0 < e) (hδ : 0 < δ) (hsmall : δ ≤ e/(64*count odd))
    {k : Shell (count odd)} (hk : k ∈ tsupport (numerator c (cutCoefficient e odd hδ))) :
    seedDet odd/2 ≤ |orientation (fixedWeights odd) (shape k)| := by
  by_contra! hn
  have hreg := coreRaw_regular he hsmall (cut_raw_subset hδ hk)
  have hc := ((orientation_smooth (n := count odd) (fixedWeights_smooth odd)).contDiffAt.comp k
    (shape_contDiffAt hreg.2.1 hreg.2.2.1.ne')).continuousAt
  have hb : ∀ᶠ q in 𝓝 k, |orientation (fixedWeights odd) (shape q)| < seedDet odd/2 :=
    hc.abs.eventually (eventually_lt_nhds hn)
  apply (notMem_tsupport_iff_eventuallyEq.mpr (hb.mono fun q hq => ?_)) hk
  change cutCoefficient e odd hδ (Body.momentum c q) (Body.energy c q) (shape q) = 0
  rw [cutCoefficient, angularGate, gate, pairCut_zero (seedDet_pos odd) hq, Complex.ofReal_zero, mul_zero]

private def cutData (he : 0 < e) (hδ : 0 < δ) (hsmall : δ ≤ e/(64*count odd))
    (hband : Icc (e/count odd/2) (2*(e/count odd)) ⊆ BodyPlacement.partnerBand s C)
    (hprice : 2*δ ≤ C*m^(-1+τ)) : StoredPartnerHalfDensity.Data c s e m τ C odd := by
  have hsub := cut_raw_subset (c := c) (e := e) (odd := odd) hδ
  refine ⟨cutCoefficient e odd hδ, ?_, ?_, ?_, hsub.trans (coreRaw_regular he hsmall), ?_, ?_,
    ⟨physicalSeed c e odd (1/10000), cut_at_seed c he hδ odd⟩⟩
  · intro p E y _ _
    refine ⟨cutCoefficient e odd hδ p E y • (1 : Mat3 → ℂ), Submodule.smul_mem _ _
      (rotor_one_mem_degree _), fun G hG => ?_⟩
    simpa only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using
      (coefficient_shape_rotate e hδ p E y hG).symm
  · intro k hk
    have hr := coreRaw_regular he hsmall (hsub hk)
    rw [cut_raw_split]
    exact (coreRaw_smooth he hsmall (hsub hk)).mul
      ((angularGate_smooth odd).contDiffAt.comp k (shape_contDiffAt hr.2.1 hr.2.2.1.ne'))
  · rw [cut_raw_split]
    exact (coreRaw_compact he hsmall).mul_right
  · intro π k
    simp only [pull, momentum_perm, PhysicalHardShellCutoffs.energy_perm, shape_perm, halfDensity_perm,
      coefficient_perm]
  · intro k hk
    obtain ⟨hleg, hE, hP⟩ := coreRaw_pointwise he hsmall (left_ne_zero_of_mul hk)
    exact ⟨fun j => hband ⟨by linarith only [(abs_le.mp (hleg j)).1],
      by linarith only [(abs_le.mp (hleg j)).2, div_nonneg he.le (Nat.cast_nonneg (count odd))]⟩,
      by linarith only [hE, hP, hprice]⟩

structure UniformEnvelope (c : Constants) (s : IdleLaw.Setting) (e m τ C : ℝ) (odd : Bool) where
  envelope : PriceEnvelope c s e m τ C (fixedWeights odd) odd
  scaled : ∀ k ∈ tsupport envelope.fn,
    ‖k‖ ≤ (e/c.length)*2 ∧ (∀ j, (e/c.length)*(1/28) ≤ ‖centred k j‖) ∧
      (1/12000 : ℝ) ≤ |orientation (fixedWeights odd) (shape k)|

/-- Normalized physical envelope with a scaled compact frame support. The
energy and momentum cut can shrink without changing the shape selectors. -/
def makeEnvelope (he : 0 < e) (hδ : 0 < δ) (hsmall : δ ≤ e/(64*count odd))
    (hband : Icc (e/count odd/2) (2*(e/count odd)) ⊆ BodyPlacement.partnerBand s C)
    (hprice : 2*δ ≤ C*m^(-1+τ)) : UniformEnvelope c s e m τ C odd := by
  let D := cutData (c := c) he hδ hsmall hband hprice
  let P := StoredPartnerHalfDensity.profile D
  let L : ℂ := ↑((Real.sqrt (mass D))⁻¹)
  let A (p : Space3) (E : ℝ) (y : Shell (count odd)) := L * cutCoefficient e odd hδ p E y
  have hpull : P.fn = pull c A := by
    funext k
    change L * pull c D.coefficient k = _
    simp only [pull, A, mul_div_assoc]
    rfl
  have hsub : tsupport P.fn ⊆ tsupport (numerator c (cutCoefficient e odd hδ)) :=
    closure_mono fun _ hk h => hk (StoredPartnerHalfDensity.profile_eq_zero D h)
  have hmargin (k : Shell (count odd)) (hk : k ∈ tsupport P.fn) := cut_raw_margin he hδ hsmall (hsub hk)
  let U : PriceEnvelope c s e m τ C (fixedWeights odd) odd := by
    refine ⟨⟨P.fn, P.smooth, P.compact, ?_, ?_, ?_, P.unit⟩, A, hpull, P.perm, ?_, hsub.trans D.regular, P.support⟩
    · intro G hG k
      simp only [hpull, pull, momentum_spun, energy_spun c hG, shape_spun hG, halfDensity_spun c hG,
        A, coefficient_rotate _ _ _ _ _ hG]
    · intro k
      simp only [hpull, pull, momentum_neg, energy_neg, shape_neg, halfDensity_neg, A, coefficient_neg]
    · intro k hk hz
      have h := hmargin k hk
      rw [hz, abs_zero] at h
      linarith only [h, seedDet_pos odd]
    · intro p E y G hG
      simp only [A, coefficient_shape_rotate _ _ _ _ _ hG]
  refine ⟨U, fun k hk => ?_⟩
  have hraw := coreRaw_support he hsmall (cut_raw_subset hδ (hsub hk))
  have hN : 0 < (count odd : ℝ) := Nat.cast_pos.mpr (count_pos odd)
  have hs : δ ≤ (e/count odd)/64 := by rwa [div_div, mul_comm (count odd : ℝ)]
  have hE := div_le_self he.le (count_bounds odd).1
  have hL : 0 ≤ (e/c.length)*2 := mul_nonneg (div_nonneg he.le (length_pos c).le) (by norm_num)
  refine ⟨(pi_norm_le_iff_of_nonneg hL).mpr fun j => ?_, fun j => ?_, ?_⟩
  · rw [mul_comm, ← mul_div_assoc]
    apply (le_div_iff₀ (length_pos c)).mpr
    have h := (abs_le.mp (hraw.1 j)).2
    rw [frequency] at h
    linarith
  · have hdev := (abs_le.mp (centred_deviation c k j)).2
    have hp := (div_le_self (norm_nonneg (Body.momentum c k)) (count_bounds odd).1).trans hraw.2.2
    have hfc : e/28 ≤ frequency c (centred k j) := by
      have hq : e/7 ≤ e/count odd := div_le_div_of_nonneg_left he.le hN (count_bounds odd).2
      linarith only [hdev, hp, hs, hq, (abs_le.mp (hraw.1 j)).1, div_pos he hN]
    unfold frequency at hfc
    rw [show e/c.length*(1/28) = (e/28)/c.length by ring]
    exact (div_le_iff₀ (length_pos c)).mpr (by simpa [mul_comm] using hfc)
  · linarith only [hmargin k hk, seedDet_margin odd]

end QG.Scalar.Microscopic.StoredAngularUniformCut
