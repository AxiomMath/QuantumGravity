import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingCollarPhase
import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingCollarLines
import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingHardPacket

/-! The explicit paired-leg phase and two bump factors in the compact
all-order line estimate. -/

noncomputable section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

open Set Filter MeasureTheory Metric
open scoped ContDiff InnerProductSpace Interval Topology

namespace QG.Scalar.Records.SmoothOutgoingHard

open ScalarModel ScalarModel.BH

open private unitBump unitBump_smooth unitBump_zero from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingHardPacket
open private squish squish_smooth squish_bound squish_eq from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingCollarLines

/-- The line parameters are the partner center, direction, transverse
coordinate, linear coefficient, quadratic coefficient, base energy
and radial detuning. Width is kept independent. -/
abbrev PairLineData := Space3 × Space3 × Space3 × Space3 × ℝ × ℝ × ℝ

variable (p : PairLineData)
private abbrev partner := p.1
private abbrev direction := p.2.1
private abbrev transverse := p.2.2.1
private abbrev linear := p.2.2.2.1
private abbrev strength := p.2.2.2.2.1
private abbrev base := p.2.2.2.2.2.1
private abbrev detuning := p.2.2.2.2.2.2

private def point (p : PairLineData) (t : ℝ) : Space3 := transverse p + t • direction p

/-- The exact normalized quadratic phase in the rescaled coordinate. -/
def pairedLinePhase (z : ℝ) (p : PairLineData) (t : ℝ) : ℝ :=
  let u := point p t
  let d := radialDifference (partner p) z u
  ⟪linear p,u⟫_ℝ + strength p * (base p * d + z / 2 * d ^ 2)

/-- The two bumps that depend on the measured leg. -/
def pairedLineBumps (z : ℝ) (p : PairLineData) (t : ℝ) : ℂ :=
  (unitBump (detuning p + radialDifference (partner p) z (point p t)) *
    unitBump (point p t) : ℝ)

private def boundedData (b ε : ℝ) : Set PairLineData :=
  {p | ‖partner p‖ ∈ Icc (1/32 : ℝ) 1 ∧ ‖direction p‖ = 1 ∧
    ‖transverse p‖ ≤ 1 ∧ ‖linear p‖ ≤ 1 ∧
    strength p ∈ Icc 0 b ∧ base p ∈ Icc 0 2 ∧ detuning p ∈ Icc (-1) 1 ∧
    ⟪transverse p, direction p⟫_ℝ = 0 ∧
    ε * ‖partner p‖ ≤ ⟪linear p, direction p⟫_ℝ * ‖partner p‖ +
      strength p * (base p * ⟪partner p, direction p⟫_ℝ)}

private theorem boundedData_compact (b ε : ℝ) : IsCompact (boundedData b ε) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  swap
  · refine (isBounded_closedBall (x := (0 : PairLineData)) (r := max |b| 2)).subset ?_
    intro p hp
    rcases hp with ⟨hP, he, hv, ha, hB, hd, hdet, _, _⟩
    have hb : |strength p| ≤ max |b| 2 := by
      rw [abs_of_nonneg hB.1]
      exact hB.2.trans ((le_abs_self b).trans (le_max_left _ _))
    have hbd : |base p| ≤ max |b| 2 := by
      rw [abs_of_nonneg hd.1]
      exact hd.2.trans (le_max_right _ _)
    have hdet' : |detuning p| ≤ max |b| 2 := (abs_le.mpr hdet).trans
      ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))
    simpa only [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
      using And.intro (hP.2.trans (by exact le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_right _ _)))
        ⟨he.le.trans (by exact le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_right _ _)),
         hv.trans (by exact le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_right _ _)),
         ha.trans (by exact le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_right _ _)), hb, hbd, hdet'⟩
  · let C₁ : Set PairLineData := {p | ‖partner p‖ ∈ Icc (1/32 : ℝ) 1}
    let C₂ : Set PairLineData := {p | ‖direction p‖ = 1}
    let C₃ : Set PairLineData := {p | ‖transverse p‖ ≤ 1}
    let C₄ : Set PairLineData := {p | ‖linear p‖ ≤ 1}
    let C₅ : Set PairLineData := {p | strength p ∈ Icc 0 b}
    let C₆ : Set PairLineData := {p | base p ∈ Icc 0 2}
    let C₇ : Set PairLineData := {p | detuning p ∈ Icc (-1) 1}
    let C₈ : Set PairLineData := {p | ⟪transverse p, direction p⟫_ℝ = 0}
    let C₉ : Set PairLineData := {p | ε * ‖partner p‖ ≤
      ⟪linear p, direction p⟫_ℝ * ‖partner p‖ + strength p * (base p * ⟪partner p, direction p⟫_ℝ)}
    have h₁ : IsClosed C₁ := isClosed_Icc.preimage (by unfold partner; fun_prop)
    have h₂ : IsClosed C₂ := isClosed_eq (by unfold direction; fun_prop) continuous_const
    have h₃ : IsClosed C₃ := isClosed_le (by unfold transverse; fun_prop) continuous_const
    have h₄ : IsClosed C₄ := isClosed_le (by unfold linear; fun_prop) continuous_const
    have h₅ : IsClosed C₅ := isClosed_Icc.preimage (by unfold strength; fun_prop)
    have h₆ : IsClosed C₆ := isClosed_Icc.preimage (by unfold base; fun_prop)
    have h₇ : IsClosed C₇ := isClosed_Icc.preimage (by unfold detuning; fun_prop)
    have h₈ : IsClosed C₈ := isClosed_eq (continuous_inner.comp
      (show Continuous (fun p : PairLineData => (transverse p, direction p)) by
        unfold transverse direction
        fun_prop)) continuous_const
    have h₉ : IsClosed C₉ := isClosed_le (by unfold partner; fun_prop) (by
      unfold linear partner direction strength base
      fun_prop)
    exact h₁.inter (h₂.inter (h₃.inter (h₄.inter (h₅.inter (h₆.inter (h₇.inter (h₈.inter h₉)))))))

private def regularWidth : Set (ℝ × PairLineData) :=
  {p | |p.1| < 1/1024 ∧ 1/64 < ‖partner p.2‖ ∧ ‖transverse p.2‖ < 2 ∧ ‖direction p.2‖ < 2}

private theorem regularWidth_open : IsOpen regularWidth := by
  let O₁ : Set (ℝ × PairLineData) := {p | |p.1| < 1/1024}
  let O₂ : Set (ℝ × PairLineData) := {p | 1/64 < ‖partner p.2‖}
  let O₃ : Set (ℝ × PairLineData) := {p | ‖transverse p.2‖ < 2}
  let O₄ : Set (ℝ × PairLineData) := {p | ‖direction p.2‖ < 2}
  have h₁ : IsOpen O₁ := isOpen_lt (by fun_prop) continuous_const
  have h₂ : IsOpen O₂ := isOpen_lt continuous_const (by unfold partner; fun_prop)
  have h₃ : IsOpen O₃ := isOpen_lt (by unfold transverse; fun_prop) continuous_const
  have h₄ : IsOpen O₄ := isOpen_lt (by unfold direction; fun_prop) continuous_const
  exact h₁.inter (h₂.inter (h₃.inter h₄))

private theorem radial_regular {z : ℝ} {p : PairLineData} (hp : (z,p) ∈ regularWidth)
    {t : ℝ} (ht : |t| ≤ 3) :
    partner p ≠ 0 ∧ partner p + z • point p t ≠ 0 := by
  have hP : 1/64 < ‖partner p‖ := hp.2.1
  have hz : |z| < 1/1024 := hp.1
  have htr : ‖transverse p‖ < 2 := hp.2.2.1
  have hdir : ‖direction p‖ < 2 := hp.2.2.2
  have hu : ‖point p t‖ ≤ 8 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h := mul_le_mul ht hdir.le (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
    linarith
  refine ⟨norm_pos_iff.mp (by linarith), ?_⟩
  intro hzero
  have he : partner p = -(z • point p t) := eq_neg_of_add_eq_zero_left hzero
  have hn := congrArg norm he
  rw [norm_neg, norm_smul, Real.norm_eq_abs] at hn
  have h := mul_le_mul hz.le hu (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/1024)
  linarith

private theorem radial_line_smooth :
    ContDiffOn ℝ ∞ (fun pt : (ℝ × PairLineData) × ℝ =>
      radialDifference (partner pt.1.2) pt.1.1 (point pt.1.2 pt.2))
      (regularWidth ×ˢ Ioo (-3 : ℝ) 3) := by
  let g (pt : (ℝ × PairLineData) × ℝ) := (partner pt.1.2, pt.1.1, point pt.1.2 pt.2)
  have hg : ContDiff ℝ ∞ g := by unfold g partner point transverse direction; fun_prop
  exact radialDifference_smooth.comp hg.contDiffOn (fun pt hpt =>
    radial_regular hpt.1 (abs_le.mpr ⟨hpt.2.1.le, hpt.2.2.le⟩))

private theorem paired_phase_smooth :
    ContDiffOn ℝ ∞ (fun pt : (ℝ × PairLineData) × ℝ => pairedLinePhase pt.1.1 pt.1.2 pt.2)
      (regularWidth ×ˢ Ioo (-3 : ℝ) 3) := by
  let S := regularWidth ×ˢ Ioo (-3 : ℝ) 3
  have hlin : ContDiffOn ℝ ∞ (fun pt : (ℝ × PairLineData) × ℝ =>
      ⟪linear pt.1.2, point pt.1.2 pt.2⟫_ℝ) S := by
    exact ((show ContDiff ℝ ∞ (fun pt : (ℝ × PairLineData) × ℝ => linear pt.1.2) by
      unfold linear; fun_prop).inner ℝ
      (show ContDiff ℝ ∞ (fun pt : (ℝ × PairLineData) × ℝ => point pt.1.2 pt.2) by
        unfold point transverse direction; fun_prop)).contDiffOn
  have hB : ContDiffOn ℝ ∞ (fun pt : (ℝ × PairLineData) × ℝ => strength pt.1.2) S := by
    unfold strength
    fun_prop
  have hd : ContDiffOn ℝ ∞ (fun pt : (ℝ × PairLineData) × ℝ => base pt.1.2) S := by
    unfold base
    fun_prop
  have hz : ContDiffOn ℝ ∞ (fun pt : (ℝ × PairLineData) × ℝ => pt.1.1 / 2) S := by fun_prop
  exact hlin.add (hB.mul ((hd.mul radial_line_smooth).add (hz.mul (radial_line_smooth.pow 2))))

private theorem line_deriv_continuous :
    ContinuousOn (fun pt : (ℝ × PairLineData) × ℝ =>
      deriv (pairedLinePhase pt.1.1 pt.1.2) pt.2) (regularWidth ×ˢ Ioo (-3 : ℝ) 3) := by
  have hs := regularWidth_open.prod (isOpen_Ioo (a := (-3 : ℝ)) (b := 3))
  have hc := (paired_phase_smooth.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := ((0, 1) : (ℝ × PairLineData) × ℝ)))
  refine hc.continuousOn.congr ?_
  intro pt hp
  have hF := (paired_phase_smooth.differentiableOn (by simp) pt hp).differentiableAt (hs.mem_nhds hp)
  have ht : HasDerivAt (fun t : ℝ => (pt.1,t)) ((0,1) : (ℝ × PairLineData) × ℝ) pt.2 :=
    (hasDerivAt_const pt.2 pt.1).prodMk (hasDerivAt_id' _)
  exact (hF.hasFDerivAt.comp_hasDerivAt pt.2 ht).deriv

private theorem line_deriv_zero_width (p : PairLineData) {t : ℝ} (hP : partner p ≠ 0) :
    deriv (pairedLinePhase 0 p) t =
      ⟪linear p, direction p⟫_ℝ +
        strength p * (base p * (⟪partner p, direction p⟫_ℝ / ‖partner p‖)) := by
  have hR (t : ℝ) : radialDifference (partner p) 0 (point p t) =
      ⟪partner p, point p t⟫_ℝ / ‖partner p‖ := by
    unfold radialDifference
    simp only [zero_smul, add_zero, zero_mul]
    field_simp [norm_ne_zero_iff.mpr hP]
    ring
  have heq : pairedLinePhase 0 p = fun t =>
      (⟪linear p, transverse p⟫_ℝ +
        strength p * (base p * (⟪partner p, transverse p⟫_ℝ / ‖partner p‖))) +
        (⟪linear p, direction p⟫_ℝ +
          strength p * (base p * (⟪partner p, direction p⟫_ℝ / ‖partner p‖))) * t := by
    funext t
    unfold pairedLinePhase
    dsimp only
    rw [hR]
    simp only [zero_div, zero_mul, add_zero, point, inner_add_right, real_inner_smul_right]
    ring
  rw [heq]
  exact ((hasDerivAt_id' t).const_mul _ |>.const_add _).deriv.trans (mul_one _)

private def extendedBumps (pt : (ℝ × PairLineData) × ℝ) : ℂ :=
  (unitBump (detuning pt.1.2 + radialDifference (partner pt.1.2) pt.1.1
    (point pt.1.2 (squish pt.2))) * unitBump (point pt.1.2 pt.2) : ℝ)

private theorem extendedBumps_smooth :
    ContDiffOn ℝ ∞ extendedBumps (regularWidth ×ˢ univ) := by
  have hc : ContDiff ℝ ∞ (fun pt : (ℝ × PairLineData) × ℝ => (pt.1, squish pt.2)) :=
    contDiff_fst.prodMk (squish_smooth.comp contDiff_snd)
  have hR := radial_line_smooth.comp hc.contDiffOn (s := regularWidth ×ˢ univ)
    (fun pt hp => ⟨hp.1, ⟨by linarith [(squish_bound pt.2).1], by linarith [(squish_bound pt.2).2]⟩⟩)
  have hD : ContDiffOn ℝ ∞ (fun pt : (ℝ × PairLineData) × ℝ => detuning pt.1.2)
      (regularWidth ×ˢ univ) := by unfold detuning; fun_prop
  have hu : ContDiff ℝ ∞ (fun pt : (ℝ × PairLineData) × ℝ => point pt.1.2 pt.2) := by
    unfold point transverse direction
    fun_prop
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((unitBump_smooth.comp_contDiffOn (hD.add hR)).mul
      (unitBump_smooth.comp hu).contDiffOn)

/-- All fixed integration orders are uniform in the regular paired
line parameters, including in the limit of zero relative width. -/
theorem paired_line_integral_bound (b ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∃ ζ > 0, ∃ C ≥ 0, ∀ z, |z| ≤ ζ → ∀ p ∈ boundedData b ε, ∀ L > 0,
      ‖∫ t in -(3/2 : ℝ)..(3/2), pairedLineBumps z p t * cis (L * pairedLinePhase z p t)‖ ≤ C / L ^ n := by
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
  let K := Icc (-(δ / 2)) (δ / 2) ×ˢ D
  have hK' : IsCompact K := isCompact_Icc.prod (boundedData_compact b ε)
  have hKO' : K ⊆ O := by
    intro p hp
    apply hprod
    refine ⟨hδU ?_, hDV hp.2⟩
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact (abs_le.mpr hp.1).trans_lt (by linarith)
  have hS : ∀ p ∈ K, tsupport (fun t => extendedBumps (p,t)) ⊆ Ioo (-(3/2 : ℝ)) (3/2) := by
    intro p hp
    have hs : Function.support (fun t => extendedBumps (p,t)) ⊆ Icc (-1 : ℝ) 1 := by
      intro t ht
      obtain ⟨_, he, _, _, _, _, _, hv, _⟩ := hp.2
      have hn : ‖point p.2 t‖ ^ 2 = ‖transverse p.2‖ ^ 2 + t ^ 2 := by
        unfold point
        rw [norm_add_sq_real, real_inner_smul_right, hv, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs]
        ring
      have ht' : |t| ≤ 1 := by
        by_contra! h
        have hsq : 1 < t ^ 2 := by
          simpa only [one_pow, sq_abs] using pow_lt_pow_left₀ h (by norm_num : (0 : ℝ) ≤ 1) (by decide : 2 ≠ 0)
        have hnorm : 1 ≤ ‖point p.2 t‖ := by nlinarith only [hn, hsq, sq_nonneg ‖transverse p.2‖,
          (norm_nonneg (point p.2 t))]
        exact ht (by simp [extendedBumps, unitBump_zero _ hnorm])
      exact abs_le.mp ht'
    exact (closure_minimal hs isClosed_Icc).trans (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨C, hC, hbound⟩ := strip_phase_family_bound hO hK' hKO'
    (paired_phase_smooth.mono (prod_mono hOR Subset.rfl))
    (extendedBumps_smooth.mono (prod_mono hOR Subset.rfl)) hpos hS n
  refine ⟨δ/2, half_pos hδ, C, hC, fun z hz p hp L hL => ?_⟩
  have h := hbound (z,p) ⟨abs_le.mp hz, hp⟩ L hL
  convert h using 2
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (-(3/2 : ℝ)) (3/2) := by
    simpa [uIcc_of_le (by norm_num : (-(3/2) : ℝ) ≤ 3/2)] using ht
  simp [pairedLineBumps, extendedBumps, squish_eq ht']

end QG.Scalar.Records.SmoothOutgoingHard
