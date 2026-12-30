import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellCutoffs
import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingPairedVolume

/-! Uniform oscillatory estimates with the original squared-frequency and
total-momentum cutoffs. The rescaled phase is the Records collar phase. -/

noncomputable section

set_option maxHeartbeats 1500000

open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace Interval ENNReal

namespace QG.Scalar.Microscopic.PhysicalHardShellOscillation

open QG.ScalarModel hiding axis
open QG.ScalarModel.BH QG.Scalar.Records.SmoothOutgoingHard
open private bump from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellCutoffs
open private boundedData boundedData_compact regularWidth regularWidth_open
  partner direction transverse linear strength base detuning point paired_phase_smooth
  line_deriv_continuous line_deriv_zero_width from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingPairedLines
open private cartesian cartesian_preserving cartesian_eq cartesian_ortho
  cartesian_transverse_bound large_axis axis axis_norm
  from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingPairedVolume

def unitCutoff : ContDiffBump (0 : ℝ) := bump 0 (show 0 < (1 : ℝ) by norm_num)

private theorem ballBump_zero {u : Space3} (hu : 1 ≤ ‖u‖) :
    unitCutoff (‖u‖ ^ 2) = 0 := by
  apply ContDiffBump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
  change 1 ≤ ‖u‖ ^ 2
  nlinarith

def coefficientBox : Set (ℝ × ℝ) := Icc (-100) 100 ×ˢ Icc 0 2048

def scaledBumps (P : Space3) (z : ℝ) (q : ℝ × ℝ) (u : Space3) : ℂ :=
  ((unitCutoff (q.1 + q.2 * (2 * ⟪P,u⟫_ℝ + z * ‖u‖ ^ 2)) *
    unitCutoff (‖u‖ ^ 2) : ℝ) : ℂ)

private def lineBumps (p : (ℝ × PairLineData) × (ℝ × ℝ)) (t : ℝ) : ℂ :=
  scaledBumps (partner p.1.2) p.1.1 p.2 (point p.1.2 t)

private theorem lineBumps_smooth :
    ContDiff ℝ ∞ (fun pt : (((ℝ × PairLineData) × (ℝ × ℝ)) × ℝ) => lineBumps pt.1 pt.2) := by
  let D := (((ℝ × PairLineData) × (ℝ × ℝ)) × ℝ)
  let u (pt : D) := point pt.1.1.2 pt.2
  have hu : ContDiff ℝ ∞ u := by unfold u point transverse direction; fun_prop
  have hP : ContDiff ℝ ∞ (fun pt : D => partner pt.1.1.2) := by unfold partner; fun_prop
  have hi := hP.inner ℝ hu
  have hn := (contDiff_norm_sq ℝ).comp hu
  have hz : ContDiff ℝ ∞ (fun pt : D => pt.1.1.1) := by fun_prop
  have ha : ContDiff ℝ ∞ (fun pt : D => pt.1.2.1) := by fun_prop
  have hb : ContDiff ℝ ∞ (fun pt : D => pt.1.2.2) := by fun_prop
  exact Complex.ofRealCLM.contDiff.comp ((unitCutoff.contDiff.comp
    (ha.add (hb.mul ((contDiff_const.mul hi).add (hz.mul hn))))).mul
    (unitCutoff.contDiff.comp hn))

private theorem phase_neighborhood (b ε : ℝ) (hε : 0 < ε) :
    ∃ ζ > 0, ∃ O : Set (ℝ × PairLineData), IsOpen O ∧ O ⊆ regularWidth ∧
      Icc (-ζ) ζ ×ˢ boundedData b ε ⊆ O ∧
      ∀ p ∈ O, ∀ t ∈ Icc (-2 : ℝ) 2, 0 < deriv (pairedLinePhase p.1 p.2) t := by
  let D := boundedData b ε
  let S := regularWidth ×ˢ Ioo (-3 : ℝ) 3
  let G := {pt ∈ S | 0 < deriv (pairedLinePhase pt.1.1 pt.1.2) pt.2}
  have hG : IsOpen G := line_deriv_continuous.isOpen_inter_preimage
    (regularWidth_open.prod isOpen_Ioo) isOpen_Ioi
  have hK : IsCompact (({0} : Set ℝ) ×ˢ D) := isCompact_singleton.prod (boundedData_compact b ε)
  have hb : (({0} : Set ℝ) ×ˢ D) ×ˢ Icc (-2 : ℝ) 2 ⊆ G := by
    rintro ⟨⟨z,p⟩,t⟩ ⟨⟨hz,hp⟩,ht⟩
    have hz' : z = 0 := hz
    subst z
    obtain ⟨hP, he, hv, _, _, _, _, _, hbase⟩ := hp
    have hP' : 0 < ‖partner p‖ := (by norm_num : (0 : ℝ) < 1/32).trans_le hP.1
    refine ⟨⟨⟨by norm_num, by linarith [hP.1], by linarith,
      by linarith⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, ?_⟩
    rw [line_deriv_zero_width p (norm_pos_iff.mp hP')]
    apply hε.trans_le
    rw [← le_div_iff₀ hP'] at hbase
    convert hbase using 1
    field_simp
  obtain ⟨O, V, hO, _, hKO, hIV, hOV⟩ := generalized_tube_lemma hK isCompact_Icc hG hb
  have hOR : O ⊆ regularWidth := by
    intro p hp
    have hm : (p, 0) ∈ O ×ˢ V := ⟨hp, hIV (by norm_num : (0 : ℝ) ∈ Icc (-2) 2)⟩
    exact (hOV hm).1.1
  have hpos : ∀ p ∈ O, ∀ t ∈ Icc (-2 : ℝ) 2, 0 < deriv (pairedLinePhase p.1 p.2) t := by
    intro p hp t ht
    have hm : (p, t) ∈ O ×ˢ V := ⟨hp, hIV ht⟩
    exact (hOV hm).2
  obtain ⟨U, _, hU, _, h0U, hDV, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton (boundedData_compact b ε) hO hKO
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU 0 (h0U rfl)
  let K₀ := Icc (-(δ / 2)) (δ / 2) ×ˢ D
  have hKO' : K₀ ⊆ O := by
    intro p hp
    apply hprod
    refine ⟨hδU ?_, hDV hp.2⟩
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact (abs_le.mpr hp.1).trans_lt (by linarith)
  exact ⟨δ/2, half_pos hδ, O, hO, hOR, hKO', hpos⟩

/-- The line phase has the same compact family of positive derivatives
as the paired estimate. The amplitude has two extra bounded parameters. -/
private theorem quadratic_line_bound (b ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∃ ζ > 0, ∃ C ≥ 0, ∀ z, |z| ≤ ζ → ∀ p ∈ boundedData b ε, ∀ q ∈ coefficientBox, ∀ L > 0,
      ‖∫ t in -(3/2 : ℝ)..(3/2), lineBumps ((z,p),q) t * cis (L * pairedLinePhase z p t)‖ ≤ C / L ^ n := by
  obtain ⟨ζ, hζ, O, hO, hOR, hKO', hpos⟩ := phase_neighborhood b ε hε
  let K₀ := Icc (-ζ) ζ ×ˢ boundedData b ε
  have hK' : IsCompact K₀ := isCompact_Icc.prod (boundedData_compact b ε)
  let K := K₀ ×ˢ coefficientBox
  let U := O ×ˢ (univ : Set (ℝ × ℝ))
  have hU' : IsOpen U := hO.prod isOpen_univ
  have hK'' : IsCompact K := hK'.prod (isCompact_Icc.prod isCompact_Icc)
  have hKU : K ⊆ U := prod_mono hKO' (subset_univ _)
  have hφ : ContDiffOn ℝ ∞
      (fun pt : (((ℝ × PairLineData) × (ℝ × ℝ)) × ℝ) =>
        pairedLinePhase pt.1.1.1 pt.1.1.2 pt.2) (U ×ˢ Ioo (-3 : ℝ) 3) :=
    by
      let project (pt : (((ℝ × PairLineData) × (ℝ × ℝ)) × ℝ)) := (pt.1.1, pt.2)
      have hsmooth : ContDiff ℝ ∞ project := contDiff_fst.fst.prodMk contDiff_snd
      have hmap : MapsTo project (U ×ˢ Ioo (-3 : ℝ) 3) (regularWidth ×ˢ Ioo (-3 : ℝ) 3) :=
        fun _ hp => ⟨hOR hp.1.1, hp.2⟩
      let phase (pt : (ℝ × PairLineData) × ℝ) := pairedLinePhase pt.1.1 pt.1.2 pt.2
      change ContDiffOn ℝ ∞ (phase ∘ project) (U ×ˢ Ioo (-3 : ℝ) 3)
      exact ContDiffOn.comp (f := project) (g := phase) (s := U ×ˢ Ioo (-3 : ℝ) 3)
        (t := regularWidth ×ˢ Ioo (-3 : ℝ) 3) paired_phase_smooth hsmooth.contDiffOn hmap
  have hS : ∀ p ∈ K, tsupport (fun t => lineBumps p t) ⊆ Ioo (-(3/2 : ℝ)) (3/2) := by
    intro p hp
    have hs : Function.support (fun t => lineBumps p t) ⊆ Icc (-1 : ℝ) 1 := by
      intro t ht
      obtain ⟨_, he, _, _, _, _, _, hv, _⟩ := hp.1.2
      have hn : ‖point p.1.2 t‖ ^ 2 = ‖transverse p.1.2‖ ^ 2 + t ^ 2 := by
        unfold point
        rw [norm_add_sq_real, real_inner_smul_right, hv, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs]
        ring
      have ht' : |t| ≤ 1 := by
        by_contra! h
        have hsq : 1 < t ^ 2 := by
          simpa only [one_pow, sq_abs] using pow_lt_pow_left₀ h (by norm_num : (0 : ℝ) ≤ 1) (by decide : 2 ≠ 0)
        have hnorm : 1 ≤ ‖point p.1.2 t‖ := by nlinarith only [hn, hsq, sq_nonneg ‖transverse p.1.2‖,
          (norm_nonneg (point p.1.2 t))]
        exact ht (by simp [lineBumps, scaledBumps, ballBump_zero hnorm])
      exact abs_le.mp ht'
    exact (closure_minimal hs isClosed_Icc).trans (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨C, hC, hbound⟩ := strip_phase_family_bound
    (φ := fun pt => pairedLinePhase pt.1.1.1 pt.1.1.2 pt.2)
    (A := fun pt => lineBumps pt.1 pt.2) (O := U) (K := K) hU' hK'' hKU hφ
    lineBumps_smooth.contDiffOn
    (fun p hp t ht => hpos p.1 hp.1 t ht) hS n
  exact ⟨ζ, hζ, C, hC, fun z hz p hp q hq L hL =>
    hbound ((z,p),q) ⟨⟨abs_le.mp hz, hp⟩, hq⟩ L hL⟩

private abbrev Transverse := Fin 2 → ℝ


def scaledIntegrand (P a : Space3) (B d z L : ℝ) (q : ℝ × ℝ) (u : Space3) : ℂ :=
  let R := radialDifference P z u
  scaledBumps P z q u * cis (L * (⟪a,u⟫_ℝ + B * (d * R + z / 2 * R ^ 2)))

private theorem scaledIntegrand_zero (P a : Space3) (B d z L : ℝ) (q : ℝ × ℝ)
    {u : Space3} (hu : 1 ≤ ‖u‖) : scaledIntegrand P a B d z L q u = 0 := by
  simp [scaledIntegrand, scaledBumps, ballBump_zero hu]

private theorem scaledIntegrand_continuous {P : Space3} (hP : P ≠ 0)
    (a : Space3) (B d z L : ℝ) (q : ℝ × ℝ) : Continuous (scaledIntegrand P a B d z L q) := by
  have hR : Continuous (radialDifference P z) := by
    unfold radialDifference
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro u
    exact (add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr hP)).ne'
  unfold scaledIntegrand scaledBumps cis
  dsimp only
  have hunit := (unitCutoff.contDiff (n := (⊤ : ℕ∞))).continuous
  fun_prop

/-- The volume estimate keeps physical spectator momentum fixed. -/
theorem quadratic_volume_bound (b ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∃ ζ > 0, ∃ C ≥ 0, ∀ z, |z| ≤ ζ → ∀ (P a : Space3) (B d L : ℝ) (q : ℝ × ℝ),
      ‖P‖ ∈ Icc (1/32 : ℝ) 1 → ‖a‖ ≤ 1 → B ∈ Icc 0 b → d ∈ Icc 0 2 →
      q ∈ coefficientBox → 0 < L → 3 * ε ≤ ‖a + (B * d / ‖P‖) • P‖ →
      ‖∫ u, scaledIntegrand P a B d z L q u‖ ≤ C / L ^ n := by
  obtain ⟨ζ, hζ, C, hC, hl⟩ := quadratic_line_bound b ε hε n
  let V := closedBall (0 : Transverse) 1
  refine ⟨ζ, hζ, (volume V).toReal * C, by positivity, ?_⟩
  intro z hz P a B d L q hP ha hB hd hcoeff hL hG
  let G := a + (B * d / ‖P‖) • P
  obtain ⟨j, hj⟩ := large_axis G
  have he : ε ≤ |⟪G, axis j⟫_ℝ| := (by linarith only [hG] : ε ≤ ‖G‖ / 3).trans hj
  let e := if 0 ≤ ⟪G, axis j⟫_ℝ then axis j else -axis j
  have hen : ‖e‖ = 1 := by unfold e; split_ifs <;> simp [axis_norm]
  have heG : ε ≤ ⟪G,e⟫_ℝ := by
    by_cases h : 0 ≤ ⟪G,axis j⟫_ℝ
    · simpa [e, h, abs_of_nonneg h] using he
    · simpa [e, h, abs_of_neg (lt_of_not_ge h)] using he
  have hPn : 0 < ‖P‖ := (by norm_num : (0 : ℝ) < 1/32).trans_le hP.1
  let F := scaledIntegrand P a B d z L q
  have hFc : Continuous F := scaledIntegrand_continuous (norm_pos_iff.mp hPn) a B d z L q
  have hFs : HasCompactSupport F := HasCompactSupport.intro (isCompact_closedBall (0 : Space3) 1)
    (fun u hu => scaledIntegrand_zero P a B d z L q (by
      rw [mem_closedBall, dist_zero_right, not_le] at hu
      exact hu.le))
  have hFI := (cartesian_preserving j).integrable_comp_of_integrable
    (hFc.integrable_of_hasCompactSupport hFs)
  rw [← (cartesian_preserving j).integral_comp' F]
  change ‖∫ q, (F ∘ cartesian j) q ∂(volume.prod volume)‖ ≤ _
  rw [integral_prod_symm _ hFI]
  let K (y : Transverse) := ∫ t : ℝ, F (cartesian j (t,y))
  have hline (y : Transverse) : K y = ∫ t : ℝ, F (cartesian j (0,y) + t • e) := by
    unfold K e
    split_ifs with h
    · apply integral_congr_ae
      filter_upwards with t
      rw [cartesian_eq j t y]
    · calc
        _ = ∫ t : ℝ, F (cartesian j (0,y) + (-t) • axis j) := by
          simp only [← cartesian_eq]
          exact (integral_neg_eq_self (fun t : ℝ => F (cartesian j (t,y))) volume).symm
        _ = _ := by simp only [neg_smul, smul_neg]
  have horth (y : Transverse) : ⟪cartesian j (0,y),e⟫_ℝ = 0 := by
    unfold e
    split_ifs <;> simp [cartesian_ortho]
  have hnorm (y : Transverse) (t : ℝ) :
      ‖cartesian j (0,y) + t • e‖ ^ 2 = ‖cartesian j (0,y)‖ ^ 2 + t ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, horth, norm_smul, hen, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hzero (y : Transverse) (hq : 1 < ‖cartesian j (0,y)‖) : K y = 0 := by
    rw [hline]
    apply integral_eq_zero_of_ae
    filter_upwards with t
    apply scaledIntegrand_zero
    nlinarith only [hnorm y t, sq_nonneg t, norm_nonneg (cartesian j (0,y) + t • e),
      mul_pos (sub_pos.mpr hq) (by positivity : 0 < ‖cartesian j (0,y)‖ + 1)]
  have hbound (y : Transverse) : ‖K y‖ ≤ C / L ^ n := by
    by_cases hq : ‖cartesian j (0,y)‖ ≤ 1
    · let p : PairLineData := (P,e,cartesian j (0,y),a,B,d,0)
      have hp : p ∈ boundedData b ε := by
        refine ⟨hP, hen, hq, ha, hB, hd, by norm_num, horth y, ?_⟩
        change ε * ‖P‖ ≤ ⟪a,e⟫_ℝ * ‖P‖ + B * (d * ⟪P,e⟫_ℝ)
        have h := mul_le_mul_of_nonneg_right heG hPn.le
        rw [show ⟪G,e⟫_ℝ * ‖P‖ = ⟪a,e⟫_ℝ * ‖P‖ + B * (d * ⟪P,e⟫_ℝ) by
          simp only [G, inner_add_left, real_inner_smul_left]
          field_simp] at h
        exact h
      rw [hline, ← intervalIntegral.integral_eq_integral_of_support_subset]
      · have heq (t : ℝ) : F (cartesian j (0,y) + t • e) =
            lineBumps ((z,p),q) t * cis (L * pairedLinePhase z p t) := rfl
        simp_rw [heq]
        exact hl z hz p hp q hcoeff L hL
      · intro t ht
        have ha' : |t| ≤ 1 := by
          by_contra! h
          have hu : 1 ≤ ‖cartesian j (0,y) + t • e‖ := by
            nlinarith only [hnorm y t, sq_nonneg ‖cartesian j (0,y)‖, sq_abs t,
              norm_nonneg (cartesian j (0,y) + t • e),
              mul_pos (sub_pos.mpr h) (by positivity : 0 < |t| + 1)]
          exact ht (scaledIntegrand_zero P a B d z L q hu)
        exact ⟨by linarith [(abs_le.mp ha').1], by linarith [(abs_le.mp ha').2]⟩
    · rw [hzero y (lt_of_not_ge hq), norm_zero]
      positivity
  change ‖∫ y, K y‖ ≤ _
  have hV : MeasurableSet V := isClosed_closedBall.measurableSet
  have hrestrict : (∫ y, K y) = ∫ y in V, K y := by
    rw [← integral_indicator hV]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hq : y ∈ V
    · rw [indicator_of_mem hq]
    · rw [indicator_of_notMem hq, hzero]
      exact lt_of_not_ge fun h => hq (cartesian_transverse_bound j h)
  rw [hrestrict]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := V) measure_closedBall_lt_top (fun q _ => hbound q)
  exact h.trans_eq (by unfold Measure.real; ring)

end QG.Scalar.Microscopic.PhysicalHardShellOscillation
