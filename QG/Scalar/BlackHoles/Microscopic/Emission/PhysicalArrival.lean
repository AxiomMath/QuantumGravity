import QG.Canonical.BlackHoles.ClockChart
import QG.Scalar.BlackHoles.Records.Histories.Mesh
import QG.Scalar.BlackHoles.Barriers.Apertures.MeshPowerSource

/-! The occupied admission test of Volume V, on the original measured label law. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology ENNReal
open QG.ScalarModel.BH (Barrier Tag Letters selected active total prompt M last alpha sigmaRate)
open QG.ScalarModel.BH.IdleLaw (key tag opens reserve spacing mass length₂)
open QG.Canonical.BH (startTime sourceEnd atExhaustion oldEntropy mf valid)
open QG.Canonical.BH.IdleLaw (Opening Table stopped entry activeKey actualAt arrive)

namespace QG.Scalar.Microscopic.PhysicalArrival

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- The remaining fraction after the full stopped aperture. -/
def retainedFraction (F : Barrier) : ℝ :=
  (1 - 600 * alpha F) ^ ((1 : ℝ) / 3)

private theorem retainedFraction_mem (F : Barrier) : retainedFraction F ∈ Icc 0 1 := by
  have ha := Barriers.alpha_mesh_lt F
  have hp := Barriers.alpha_pos F
  have hbase : 0 ≤ 1 - 600 * alpha F := by linarith
  refine ⟨Real.rpow_nonneg hbase _, ?_⟩
  unfold retainedFraction
  exact Real.rpow_le_one hbase (by linarith) (by norm_num)

theorem exhaustion_eq_retained (i : Bool) :
    atExhaustion B.pair F i = mf B.pair i * retainedFraction F := by
  have hmf := Barriers.mf_pos B.pair i
  have ha := Barriers.alpha_mesh_lt F
  have hbase : 0 ≤ 1 - 600 * alpha F := by linarith
  unfold atExhaustion QG.Canonical.BH.muLaw sourceEnd retainedFraction
  rw [show mf B.pair i ^ 3 - 3 * alpha F * (200 * mf B.pair i ^ 3) =
    mf B.pair i ^ 3 * (1 - 600 * alpha F) by ring,
    Real.mul_rpow (pow_nonneg hmf.le 3) hbase, ← Real.rpow_natCast_mul hmf.le]
  norm_num

/-- The actual accepted integral at the tag of the grid key. This is the
conditional prediction integrated over the full aperture in crossing time. -/
def apertureIntegral (l : Tag) (hv : valid B.clock.s (tag (key l))) : ℝ :=
  let a := tag (key l)
  let W := B.wave.value a hv
  ∫ v in (0:ℝ)..last a,
    QG.ScalarModel.BH.accepted (B.designs.design (total a)) (QG.Canonical.BH.ρ W.h v)

@[simp] private theorem total_tag_key (l : Tag) : total (tag (key l)) = total l := rfl
@[simp] private theorem prompt_tag_key (l : Tag) : prompt (tag (key l)) = prompt l := rfl
@[simp] private theorem M_tag_key (l : Tag) : M (tag (key l)) = M l := rfl

theorem stopped_eq_aperture (l : Tag) (hv : valid B.clock.s (tag (key l))) :
    stopped B (key l) = total l * prompt l + apertureIntegral (B := B) l hv / M l := by
  unfold stopped
  rw [dite_eq_left hv]
  simp only [apertureIntegral, total_tag_key, prompt_tag_key, M_tag_key]

/-- The normalized full-aperture prediction gives the stopped-price test
with one factor of the normalized hard mass. -/
theorem stopped_error_le (i : Bool) (l : Tag) {R : ℝ} (hR : 0 < R) (hM : 0 < M l)
    (hv : valid B.clock.s (tag (key l))) :
    |stopped B (key l) / R - (1 - atExhaustion B.pair F i)| ≤
      |total l / R - 1| + |M l / R - mf B.pair i| +
        (M l / R) * |apertureIntegral (B := B) l hv / (M l)^2 - (1 - retainedFraction F)| := by
  have hk := retainedFraction_mem F
  have heq : stopped B (key l) / R - (1 - atExhaustion B.pair F i) =
      (total l / R - 1) - (M l / R - mf B.pair i) * retainedFraction F +
        (M l / R) * (apertureIntegral (B := B) l hv / (M l)^2 - (1 - retainedFraction F)) := by
    rw [stopped_eq_aperture l hv, exhaustion_eq_retained (B := B) i]
    have hc : total l * prompt l = total l - M l := by
      change total l * prompt l = total l - total l * (1 - prompt l)
      ring
    rw [hc]
    field_simp [hR.ne', hM.ne']
    ring
  rw [heq]
  calc
    _ ≤ |(total l / R - 1) - (M l / R - mf B.pair i) * retainedFraction F| +
        |(M l / R) * (apertureIntegral (B := B) l hv / (M l)^2 - (1 - retainedFraction F))| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul (M l / R), abs_of_nonneg (div_nonneg hM.le hR.le)]
      apply add_le_add_left
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_nonneg hk.1]
      exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) hk.2) _

/-- The opening is dated from the hard mass of the measured label. The
dyadic guard contributes its own positive term to the error budget. -/
theorem date_error_le (i : Bool) (l : Tag) {R : ℝ} (hR : 0 < R)
    (hM : M l / R ∈ Icc 0 2) :
    |opens (key l) / R^3 - sourceEnd B.pair i| ≤
      1400 * |M l / R - mf B.pair i| +
        (M l / R) * (QG.ScalarModel.BH.r l.1 ^ (3 / 2 : ℝ) / R^2) := by
  let u := M l / R
  let a := mf B.pair i
  have ha := Barriers.mf_bounds B.pair i
  have ha0 : 0 ≤ a := by dsimp [a]; linarith only [ha.1]
  have ha1 : a ≤ 1 := ha.2.le
  have heq : opens (key l) / R^3 - sourceEnd B.pair i =
      200 * ((u - a) * (u^2 + u*a + a^2)) +
        u * (QG.ScalarModel.BH.r l.1 ^ (3 / 2 : ℝ) / R^2) := by
    simp only [opens, last, M_tag_key, sourceEnd,
      show (key l).1 = l.1 from rfl]
    dsimp only [u, a]
    field_simp [hR.ne']
    ring
  have h₁ : u^2 ≤ 4 := by nlinarith only [hM.1, hM.2, mul_nonneg hM.1 (sub_nonneg.mpr hM.2)]
  have h₂ : u*a ≤ 2 := (mul_le_of_le_one_right hM.1 ha1).trans hM.2
  have h₃ : a^2 ≤ 1 := by nlinarith only [ha0, ha1, mul_nonneg ha0 (sub_nonneg.mpr ha1)]
  have hn : 0 ≤ u^2 + u*a + a^2 :=
    add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hM.1 ha0)) (sq_nonneg _)
  have hg : 0 ≤ u * (QG.ScalarModel.BH.r l.1 ^ (3 / 2 : ℝ) / R^2) := by
    exact mul_nonneg hM.1 (div_nonneg (Real.rpow_nonneg (by unfold QG.ScalarModel.BH.r; positivity) _) (sq_nonneg _))
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hg, abs_mul, abs_mul, abs_of_nonneg hn,
    abs_of_pos (by norm_num : (0:ℝ) < 200)]
  have hb : u^2 + u*a + a^2 ≤ 7 := by linarith only [h₁, h₂, h₃]
  have hm := mul_le_mul_of_nonneg_left hb (abs_nonneg (u-a))
  linarith only [hm]

/-- Passing to the exact rounded level adds at most half a mesh spacing
to the price that remains after the partner and clock reserve. -/
theorem entry_error_le {l : Tag} (P : Opening B (key l)) (i : Bool) {R : ℝ} (hR : 0 < R)
    (hs : 0 < spacing (key l))
    (hp : 0 ≤ (key l).2.1 - stopped B (key l) - P.d.partner - reserve (key l)) :
    |mass (key l) P.initial / R - atExhaustion B.pair F i| ≤
      |total l / R - 1| + |stopped B (key l) / R - (1 - atExhaustion B.pair F i)| +
        (|P.d.partner| + |reserve (key l)| + spacing (key l) / 2) / R := by
  let p := (key l).2.1 - stopped B (key l) - P.d.partner - reserve (key l)
  have hr : |mass (key l) P.initial - p| ≤ spacing (key l) / 2 := by
    rw [P.starting]
    change |mass (key l) (QG.ScalarModel.BH.Driven.nearest (p/spacing (key l))) - p| ≤ _
    have hround := QG.Scalar.Records.nearest (p/spacing (key l)) (div_nonneg hp hs.le)
    have he : mass (key l) (QG.ScalarModel.BH.Driven.nearest (p/spacing (key l))) - p =
        ((QG.ScalarModel.BH.Driven.nearest (p/spacing (key l)) : ℝ) - p/spacing (key l)) * spacing (key l) := by
      rw [sub_mul, div_mul_cancel₀ _ hs.ne']
      rfl
    rw [he, abs_mul, abs_of_pos hs]
    linarith only [mul_le_mul_of_nonneg_right hround hs.le]
  have heq : mass (key l) P.initial / R - atExhaustion B.pair F i =
    (total l / R - 1) - (stopped B (key l) / R - (1 - atExhaustion B.pair F i)) +
      ((mass (key l) P.initial - p) - (P.d.partner + reserve (key l))) / R := by
    dsimp only [p, key, QG.ScalarModel.BH.total]
    ring
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [sub_eq_add_neg]
    simpa only [abs_neg] using (abs_add_le (total l / R - 1)
      (-(stopped B (key l) / R - (1 - atExhaustion B.pair F i))))
  · rw [abs_div, abs_of_pos hR, sub_eq_add_neg]
    apply div_le_div_of_nonneg_right _ hR.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith only [hr, abs_add_le P.d.partner (reserve (key l))]


/-- The cut on the original measured labels, before computing the
rounded entry or applying the table. -/
def sourceLabels (B : QG.Canonical.BH.System w f J F) (i : Bool) (R η : ℝ) : Set Tag :=
  {l | selected l ∧ active R l.1 ∧ l.2.2.1 ≤ 1/16 ∧
    |total l / R - 1| ≤ η ∧ |M l / R - mf B.pair i| ≤ η ∧
    ∃ hv : valid B.clock.s (tag (key l)),
      |apertureIntegral (B := B) l hv / (M l)^2 - (1 - retainedFraction F)| ≤ η}

/-- The aperture, dyadic guard and exact entry-grid estimates imply the
canonical arrival event on the actual measured, selected labels. -/
theorem arrive_of_sourceLabels (A : QG.Canonical.BH.Occupation B) (T : Table B)
    (i : Bool) {R δ ε η : ℝ} (hR : 0 < R) (h : R ≥ A.first)
    (hσ : sigmaRate F ≤ 0.0036)
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1/100)
    (hη₂ : 8*η ≤ 1 - atExhaustion B.pair F i) (hε : 1412*η ≤ ε)
    (hguard : ∀ j, active R j → QG.ScalarModel.BH.r j ^ (3 / 2 : ℝ) / R^2 ≤ η)
    (hgrid : ∀ l ∈ sourceLabels B i R η, ∀ hk : activeKey B (key l),
      let P := T.atKey ⟨key l,hk⟩
      0 < spacing (key l) ∧
      (|P.d.partner| + |reserve (key l)| + spacing (key l) / 2) / R ≤ η)
    (horient : ∀ l ∈ sourceLabels B i R η, ∀ hk : activeKey B (key l),
      Real.log (T.atKey ⟨key l,hk⟩).orient ≤
        R^2 * (oldEntropy B.pair F i (sourceEnd B.pair i) + ε))
    (hsource : ∀ v : Letters.E, ‖v‖ = 1 →
      1 - δ ≤ (B.Y.μ (startTime B R) (actualAt A i h (startTime B R) v)).real
        (sourceLabels B i R η)) :
    arrive (T := T) A i h δ ε := by
  let m := atExhaustion B.pair F i
  have hm : m ∈ Ioo (9/10 : ℝ) 1 := by
    have he := Barriers.sourceEnd_bounds B.pair i
    exact Barriers.mass_before_source_mesh B.pair F i ⟨by linarith only [he.1], le_rfl⟩
  have hEnt := Barriers.oldEntropy_at_exhaustion_mesh B.pair F i hσ
  refine ⟨hEnt.1, hEnt.2, ?_⟩
  intro v hv
  let t := startTime B R
  let u := actualAt A i h t v
  let μ := B.Y.μ t u
  have hlaw := B.Y.actualLaw t u
  let : IsFiniteMeasure μ := hlaw.1
  refine (hsource v hv).trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_))
  filter_upwards [hlaw.2.2.1] with l hlabel hl
  change l ∈ sourceLabels B i R η at hl
  rcases hl with ⟨hsel, hact, hprompt, htotal, hmass, hvalid, haperture⟩
  have htotal' := abs_le.mp htotal
  have hmass' := abs_le.mp hmass
  have hmf := Barriers.mf_bounds B.pair i
  have hM : M l / R ∈ Icc 0 2 :=
    ⟨by linarith only [hmass'.1, hmf.1, hη₁], by linarith only [hmass'.2, hmf.2, hη₁]⟩
  have hMpos : 0 < M l := by
    have hx : 0 < M l / R := by linarith only [hmass'.1, hmf.1, hη₁]
    simpa only [zero_mul] using (lt_div_iff₀ hR).mp hx
  have hstop : |stopped B (key l) / R - (1-m)| ≤ 4*η := by
    refine (stopped_error_le i l hR hMpos hvalid).trans ?_
    have hproduct := mul_le_mul hM.2 haperture (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    linarith only [htotal, hmass, hproduct]
  have hstop' := abs_le.mp hstop
  have hnonnegative : 0 ≤ stopped B (key l) := by
    have hx : 0 ≤ stopped B (key l) / R := by linarith only [hstop'.1, hη₂, hη₀]
    simpa only [zero_mul] using (le_div_iff₀ hR).mp hx
  have hbelow : stopped B (key l) < total l / 4 := by
    apply (div_lt_div_iff_of_pos_right hR).mp
    rw [div_right_comm (total l)]
    linarith only [hstop'.2, hm.1, htotal'.1, hη₁]
  have hk : activeKey B (key l) := by
    obtain ⟨n, hn, _⟩ := hlabel.2.2.2
    exact ⟨hvalid, hvalid.2.1, hprompt, ⟨hnonnegative, hbelow⟩, hlabel.2.2.1, ⟨n, hn⟩⟩
  let P := T.atKey ⟨key l,hk⟩
  have hg := hgrid l ⟨hsel, hact, hprompt, htotal, hmass, hvalid, haperture⟩ hk
  have hrawCost : (P.d.partner + reserve (key l)) / R ≤ η := by
    refine (div_le_div_of_nonneg_right ?_ hR.le).trans hg.2
    linarith only [le_abs_self P.d.partner, le_abs_self (reserve (key l)), hg.1]
  have hp : 0 ≤ (key l).2.1 - stopped B (key l) - P.d.partner - reserve (key l) := by
    have hp' : 0 ≤ ((key l).2.1 - stopped B (key l) - P.d.partner - reserve (key l)) / R := by
      change 0 ≤ (total l - stopped B (key l) - P.d.partner - reserve (key l)) / R
      simp only [sub_div, add_div] at hrawCost ⊢
      linarith only [htotal'.1, hstop'.2, hrawCost, hm.1, hη₁]
    simpa only [zero_mul] using (le_div_iff₀ hR).mp hp'
  have hentry := entry_error_le P i hR hg.1 hp
  have hd := date_error_le (B := B) i l hR hM
  have hguard' := mul_le_mul hM.2 (hguard l.1 hact)
    (div_nonneg (Real.rpow_nonneg (by unfold QG.ScalarModel.BH.r; positivity) _) (sq_nonneg _))
    (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨hsel, hact, hk, ?_, horient l ⟨hsel, hact, hprompt, htotal, hmass, hvalid, haperture⟩ hk⟩
  change |opens (key l) / R^3 - sourceEnd B.pair i| +
    |stopped B (key l) / R - (1-m)| + |mass (key l) P.initial / R - m| ≤ ε
  linarith only [hd, hentry, hguard', hstop, hg.2, htotal, hmass, hε]


/-- The dyadic guard vanishes uniformly over the working dyads. -/
theorem guard_eventually {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j →
      QG.ScalarModel.BH.r j ^ (3/2 : ℝ) / R^2 ≤ η := by
  have hlim : Tendsto (fun R : ℝ => (4:ℝ)^(3/2:ℝ) * R^(-(1/2:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).const_mul
      ((4:ℝ)^(3/2:ℝ))
  filter_upwards [eventually_gt_atTop (0:ℝ), hlim.eventually (gt_mem_nhds hη)] with R hR hsmall
  intro j hj
  have hr : 0 ≤ QG.ScalarModel.BH.r j := by unfold QG.ScalarModel.BH.r; positivity
  calc
    _ ≤ (4 * R)^(3/2:ℝ)/R^2 :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow hr hj.2 (by norm_num)) (sq_nonneg R)
    _ = (4:ℝ)^(3/2:ℝ) * R^(-(1/2:ℝ)) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hR.le, mul_div_assoc,
        ← Real.rpow_two R, ← Real.rpow_sub hR]
      norm_num
    _ ≤ η := hsmall.le

/-- The mesh bound on each actual opening, the dyadic price range
and the reserve formula control all three entry deductions uniformly. -/
theorem grid_eventually (T : Table B) {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η)
    (hMesh : ∀ᶠ j : ℕ in atTop, ∀ s : QG.Canonical.BH.IdleLaw.Live B, s.val.1 = j →
      (T.atKey s).d.C ≤ C * QG.ScalarModel.BH.r j ^ (1/5 : ℝ)) :
    ∀ᶠ R : ℝ in atTop, ∀ l : Tag, active R l.1 → ∀ hk : activeKey B (key l),
    let P := T.atKey ⟨key l,hk⟩
    0 < spacing (key l) ∧
    (|P.d.partner| + |reserve (key l)| + spacing (key l)/2) / R ≤ η := by
  have hlog : Tendsto (fun R : ℝ => Real.log (R/10)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_mul_const (by norm_num : 0 < (10:ℝ)⁻¹))
  have hpartner : Tendsto (fun R : ℝ => C*(4:ℝ)^(3/5:ℝ)*R^(-(2/5:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/5)).const_mul (C*(4:ℝ)^(3/5:ℝ))
  have hreserve : Tendsto (fun R : ℝ => 9 * (Real.sqrt (Real.log (R/10)))⁻¹) atTop (𝓝 0) := by
    have hzero : Tendsto (fun R : ℝ => (Real.sqrt (Real.log (R/10)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hlog)
    simpa only [mul_zero] using hzero.const_mul 9
  have hspacing : Tendsto (fun R : ℝ => 10 * Real.pi * R^(-(2:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2)).const_mul (10*Real.pi)
  have hlim := (hpartner.add hreserve).add hspacing
  simp only [add_zero] at hlim
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hMesh
  filter_upwards [eventually_gt_atTop (0:ℝ), hlog.eventually_ge_atTop 1,
    hlim.eventually (gt_mem_nhds hη), eventually_ge_atTop (4 * QG.ScalarModel.BH.r j₀)]
    with R hR hlogR hsmall hRj
  intro l hd hk
  have hj : j₀ ≤ l.1 := by
    by_contra! hlt
    have hp : QG.ScalarModel.BH.r l.1 < QG.ScalarModel.BH.r j₀ :=
      pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) hlt
    linarith only [hRj, hd.1, hp]
  let P := T.atKey ⟨key l,hk⟩
  have hs₀ : R/10 ≤ (key l).2.1 := by
    change R/10 ≤ total l
    have hh : 0.45 * QG.ScalarModel.BH.r l.1 ≤ total l := hk.2.1.1
    linarith only [hh, hd.1, hR]
  have hs₁ : (key l).2.1 ≤ 9*R := by
    change total l ≤ 9*R
    have hh : total l ≤ 2.1 * QG.ScalarModel.BH.r l.1 := hk.2.1.2
    linarith only [hh, hd.2, hR]
  have hspos : 0 < (key l).2.1 := (by positivity : 0 < R/10).trans_le hs₀
  have hls : 1 ≤ Real.log (key l).2.1 :=
    hlogR.trans (Real.log_le_log (by positivity) hs₀)
  have hL : 1 ≤ length₂ (key l) := by
    unfold length₂
    nlinarith only [hls, sq_nonneg (Real.log (key l).2.1 - 1)]
  have hS : 0 < spacing (key l) :=
    div_pos (mul_pos (by norm_num) Real.pi_pos) (mul_pos hspos (zero_lt_one.trans_le hL))
  refine ⟨hS, ?_⟩
  have hp : |P.d.partner| / R ≤ C*(4:ℝ)^(3/5:ℝ)*R^(-(2/5:ℝ)) := by
    obtain ⟨_, _, _, _, _, _, _, _, hp0, hp1⟩ := P.d.allowed
    rw [abs_of_pos hp0]
    have hr0 : 0 ≤ QG.ScalarModel.BH.r l.1 := by unfold QG.ScalarModel.BH.r; positivity
    have hr1 := Real.rpow_nonneg hr0 (2/5:ℝ)
    have hscale := Real.rpow_le_rpow hr0 hd.2 (by norm_num : (0:ℝ) ≤ 3/5)
    have hp' : P.d.partner ≤ C*QG.ScalarModel.BH.r l.1^(3/5:ℝ) := calc
      _ ≤ P.d.C * QG.ScalarModel.BH.r l.1^(2/5:ℝ) := hp1
      _ ≤ (C*QG.ScalarModel.BH.r l.1^(1/5:ℝ))*QG.ScalarModel.BH.r l.1^(2/5:ℝ) :=
        mul_le_mul_of_nonneg_right (hj₀ l.1 hj ⟨key l,hk⟩ rfl) hr1
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add_of_nonneg hr0 (by norm_num) (by norm_num)]
        norm_num
    calc
      _ ≤ C*(4*R)^(3/5:ℝ)/R :=
        div_le_div_of_nonneg_right (hp'.trans (mul_le_mul_of_nonneg_left hscale hC)) hR.le
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hR.le, ← mul_assoc, mul_div_assoc]
        congr 1
        calc
          R^(3/5:ℝ) / R = R^(3/5:ℝ) / R^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_sub hR]; norm_num
  have hroot : 0 < Real.sqrt (Real.log (R/10)) := Real.sqrt_pos.2 (zero_lt_one.trans_le hlogR)
  have hrs : |reserve (key l)| / R ≤ 9 * (Real.sqrt (Real.log (R/10)))⁻¹ := by
    have hroots := Real.sqrt_le_sqrt (Real.log_le_log (by positivity : 0 < R/10) hs₀)
    rw [reserve, abs_of_nonneg (div_nonneg hspos.le (Real.sqrt_nonneg _)),
      div_right_comm, ← div_eq_mul_inv]
    have hnum : (key l).2.1 / R ≤ 9 := (div_le_iff₀ hR).2 hs₁
    exact (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left (by norm_num) hroot hroots)
  have hsp : (spacing (key l)/2) / R ≤ 10 * Real.pi * R^(-(2:ℝ)) := by
    have hden : R/10 ≤ (key l).2.1 * length₂ (key l) :=
      hs₀.trans (le_mul_of_one_le_right hspos.le hL)
    have hs' : spacing (key l) ≤ (2 * Real.pi)/(R/10) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    calc
      _ ≤ ((2 * Real.pi)/(R/10)/2)/R :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hs' (by norm_num)) hR.le
      _ = _ := by
        rw [Real.rpow_neg hR.le, Real.rpow_two]
        field_simp [hR.ne']
  rw [add_div, add_div]
  exact (add_le_add (add_le_add hp hrs) hsp).trans hsmall.le


private theorem sourceLabels_mono (i : Bool) (R : ℝ) {η ζ : ℝ} (h : η ≤ ζ) :
    sourceLabels B i R η ⊆ sourceLabels B i R ζ := by
  rintro l ⟨hs, ha, hp, hc, hm, hv, hi⟩
  exact ⟨hs, ha, hp, hc.trans h, hm.trans h, hv, hi.trans h⟩

/-- Eventual canonical arrival with any requested inverse-power loss.
The chosen table and occupied input both precede all tolerances. -/
theorem arrive_eventually (A : QG.Canonical.BH.Occupation B) (T : Table B) (i : Bool)
    {C : ℝ} (hC : 0 ≤ C) (hσ : sigmaRate F ≤ 0.0036)
    (hMesh : ∀ᶠ j : ℕ in atTop, ∀ s : QG.Canonical.BH.IdleLaw.Live B, s.val.1 = j →
      (T.atKey s).d.C ≤ C * QG.ScalarModel.BH.r j ^ (1/5:ℝ))
    (horient : ∀ ε > (0:ℝ), ∃ ζ > (0:ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ l ∈ sourceLabels B i R ζ, ∀ hk : activeKey B (key l),
      Real.log (T.atKey ⟨key l,hk⟩).orient ≤
        R^2 * (oldEntropy B.pair F i (sourceEnd B.pair i) + ε))
    (hsource : ∀ η > (0:ℝ), ∀ q > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∀ h : R ≥ A.first,
      ∀ v : Letters.E, ‖v‖ = 1 →
        1 - R^(-q) ≤ (B.Y.μ (startTime B R) (actualAt A i h (startTime B R) v)).real
          (sourceLabels B i R η)) :
    ∀ ε > (0:ℝ), ∀ q > (0:ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ h : R ≥ A.first, arrive (T := T) A i h (R^(-q)) ε := by
  intro ε hε q hq
  obtain ⟨ζ, hζ, hO⟩ := horient ε hε
  let m := atExhaustion B.pair F i
  have hm : m < 1 := by
    have he := Barriers.sourceEnd_bounds B.pair i
    exact (Barriers.mass_before_source_mesh B.pair F i
      (y := sourceEnd B.pair i) ⟨by linarith only [he.1], le_rfl⟩).2
  let η := min ζ (min (1/100) (min ((1-m)/8) (ε/1412)))
  have hη : 0 < η := by
    exact lt_min hζ (lt_min (by norm_num) (lt_min (by linarith only [hm]) (by positivity)))
  have hηζ : η ≤ ζ := min_le_left _ _
  have hη₁ : η ≤ 1/100 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₂ : 8*η ≤ 1-m := by
    have hb : η ≤ (1-m)/8 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [hb]
  have hηε : 1412*η ≤ ε := by
    have hb : η ≤ ε/1412 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [hb]
  filter_upwards [eventually_gt_atTop (0:ℝ), guard_eventually hη, grid_eventually T hC hη hMesh,
    hO, hsource η hη q hq] with R hR hG hP hO' hS
  intro h
  exact arrive_of_sourceLabels A T i hR h hσ hη.le hη₁ hη₂ hηε hG
    (fun l hl => hP l hl.2.1) (fun l hl => hO' l (sourceLabels_mono i R hηζ hl)) (hS h)

end QG.Scalar.Microscopic.PhysicalArrival
