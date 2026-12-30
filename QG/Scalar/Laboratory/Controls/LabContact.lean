import QG.Canonical.Timing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Robust late contact and early clearance on the physical laboratory offer and read boxes. -/

noncomputable section

open Metric Set MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab

private theorem flatMetric_quad (v : Four) :
    metricPair flat4 v v = -v.1 ^ 2 + ‖v.2‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [metricPair, flat4, assemble, at4, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply, mul_zero, zero_mul,
    add_zero, zero_add]
  simp
  ring

private theorem at4_square_sum (v : Four) : ∑ i, at4 v i ^ 2 = v.1 ^ 2 + ‖v.2‖ ^ 2 := by
  rw [Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq]
  rfl

/-- Entrywise closeness controls the physical quadratic form with respect
to the Euclidean time-space norm, without a differentiability premise on
the perturbed metric. -/
theorem metricPair_close_flat {G : Tensor} {ε : ℝ} (hε : 0 ≤ ε)
    (hG : ∀ i j, |G i j - flat4 i j| ≤ ε) (v : Four) :
    |metricPair G v v - (-v.1 ^ 2 + ‖v.2‖ ^ 2)| ≤
      4 * ε * (v.1 ^ 2 + ‖v.2‖ ^ 2) := by
  rw [← flatMetric_quad]
  simp only [metricPair, ← Finset.sum_sub_distrib, ← sub_mul]
  have hterm (i j : Index) :
      |(G i j - flat4 i j) * at4 v i * at4 v j| ≤
        (ε / 2) * (at4 v i ^ 2 + at4 v j ^ 2) := by
    rw [abs_mul, abs_mul]
    have hxy : |at4 v i| * |at4 v j| ≤ (at4 v i ^ 2 + at4 v j ^ 2) / 2 := by
      nlinarith only [sq_nonneg (|at4 v i| - |at4 v j|),
        sq_abs (at4 v i), sq_abs (at4 v j)]
    calc
      _ ≤ (ε * |at4 v i|) * |at4 v j| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hG i j) (abs_nonneg _)) (abs_nonneg _)
      _ = ε * (|at4 v i| * |at4 v j|) := mul_assoc _ _ _
      _ ≤ ε * ((at4 v i ^ 2 + at4 v j ^ 2) / 2) := mul_le_mul_of_nonneg_left hxy hε
      _ = _ := by ring
  calc
    _ ≤ ∑ i : Index, ∑ j : Index, |(G i j - flat4 i j) * at4 v i * at4 v j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ i : Index, ∑ j : Index, (ε / 2) * (at4 v i ^ 2 + at4 v j ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, at4_square_sum]
      ring

private def contactLine (p q : Four) (t : ℝ) : Four := p + t • (q - p)

private theorem contactLine_deriv (p q : Four) (t : ℝ) :
    HasDerivAt (contactLine p q) (q - p) t := by
  change HasDerivAt ((fun _ : ℝ => p) + fun t => t • (q - p)) (q - p) t
  simpa only [id_eq, one_smul, zero_add] using
    (hasDerivAt_const (𝕜 := ℝ) t p).add ((hasDerivAt_id t).smul_const (q - p))

/-- A whole timelike segment fits in the strip on an actual perturbed
metric when the marked endpoints have time margin (7/4) and spatial
separation at most (5/4). -/
theorem contactLine_of_flat_margin (g : Metric4) {p q : Four}
    (hp : p.1 ∈ Icc (-1 : ℝ) 4 ∧ ‖p.2‖ ≤ 100)
    (hq : q.1 ∈ Icc (-1 : ℝ) 4 ∧ ‖q.2‖ ≤ 100)
    (ht : (7 : ℝ) / 4 ≤ q.1 - p.1) (hd : ‖q.2 - p.2‖ ≤ 5 / 4)
    (hg : ∀ r : Four, r.1 ∈ Icc (-1 : ℝ) 4 → ‖r.2‖ ≤ 100 →
      ∀ i j, |g r i j - flat4 i j| ≤ 1 / 1000) :
    ∃ y : ℝ → Four, y 0 = p ∧ y 1 = q ∧ ContDiff ℝ 1 y ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (1 : ℝ) / 8 ≤ (deriv y t).1 ∧
        metricPair (g (y t)) (deriv y t) (deriv y t) ≤ -((1 : ℝ) / 8)^2 := by
  refine ⟨contactLine p q, by simp [contactLine], by simp [contactLine], ?_, ?_⟩
  · exact contDiff_const.add (contDiff_id.smul contDiff_const)
  intro t htI
  rw [(contactLine_deriv p q t).deriv]
  let y := contactLine p q t
  have hy : y = (1 - t) • p + t • q := by
    dsimp only [y, contactLine]
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hyt : y.1 ∈ Icc (-1 : ℝ) 4 := by
    rw [hy]
    simp only [Prod.fst_add, Prod.smul_fst]
    exact convex_Icc _ _ hp.1 hq.1 (sub_nonneg.mpr htI.2) htI.1 (by ring)
  have hys : ‖y.2‖ ≤ 100 := by
    have hconvex := (convex_closedBall (0 : Space3) 100)
      (show p.2 ∈ closedBall 0 100 by simpa [mem_closedBall] using hp.2)
      (show q.2 ∈ closedBall 0 100 by simpa [mem_closedBall] using hq.2)
      (a := 1-t) (b := t) (sub_nonneg.mpr htI.2) htI.1 (by ring)
    rw [hy]
    simpa only [Prod.snd_add, Prod.smul_snd, mem_closedBall, dist_zero_right] using hconvex
  refine ⟨by change 1 / 8 ≤ q.1 - p.1; linarith, ?_⟩
  have e := metricPair_close_flat (by norm_num : (0 : ℝ) ≤ 1/1000)
    (hg y hyt hys) (q - p)
  have htmax : q.1 - p.1 ≤ 5 := by linarith [hq.1.2, hp.1.1]
  have htimeLow : (7/4 : ℝ)^2 ≤ (q.1 - p.1)^2 :=
    (sq_le_sq₀ (by norm_num) (by linarith : 0 ≤ q.1 - p.1)).mpr ht
  have htimeHigh : (q.1 - p.1)^2 ≤ (5 : ℝ)^2 :=
    (sq_le_sq₀ (by linarith : 0 ≤ q.1 - p.1) (by norm_num)).mpr htmax
  have hsp : ‖q.2 - p.2‖^2 ≤ (5/4 : ℝ)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hd
  have eh := (abs_le.mp e).2
  change metricPair (g y) (q-p) (q-p) - (-(q.1 - p.1)^2 + ‖q.2-p.2‖^2) ≤
    4 * (1/1000) * ((q.1-p.1)^2 + ‖q.2-p.2‖^2) at eh
  change metricPair (g y) (q-p) (q-p) ≤ _
  linarith only [eh, htimeLow, htimeHigh, hsp]


private def readOffset : Use → ℝ
  | .entry => 1
  | .first => 4
  | .second => 8

private theorem readOffset_range (k : Use) : readOffset k ∈ Icc (0 : ℝ) 8 := by
  cases k <;> norm_num [readOffset]

private theorem long_terminal_scaled {s : Program} {S : ℝ} {n : ℕ}
    (hs : s.trial = .long) (hS : 0 < S) (hn : 0 < n) (k : Use) :
    terminal s S n k / S =
      (if s.early then 1/2 else 2) + readOffset k / (10 * (n : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  cases k <;> cases he : s.early <;>
    simp [terminal, Lab.guard, hs, he, cell, link, readOffset] <;>
    field_simp

private theorem long_cell_scaled {S : ℝ} {n : ℕ} (hS : 0 < S) (hn : 0 < n) :
    0.01 * cell S n / S = 1 / (1000 * (n : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold cell link
  field_simp
  ring

private theorem long_offer_scaled {s : Program} {S : ℝ} {n : ℕ}
    (hs : s.trial = .long) (hS : 0 < S) (hn : 0 < n) {p : Four}
    (hp : p ∈ offerBox s S n) :
    |p.1| ≤ 1/(1000*(n:ℝ)) ∧ ‖p.2‖ ≤ 1/(n:ℝ) := by
  have he : link S n / S = 1 / (n : ℝ) := by
    unfold link
    field_simp
  have ht := long_cell_scaled hS hn
  simpa [offerBox, offer, sourcePoint, hs, he, ht] using hp

private theorem long_read_scaled {s : Program} {S : ℝ} {n : ℕ}
    (hs : s.trial = .long) (hS : 0 < S) (hn : 0 < n) {k : Use} {q : Four}
    (hq : q ∈ readBox s S n k) :
    |q.1 - ((if s.early then 1/2 else 2) + readOffset k/(10*(n:ℝ)))| ≤ 1/(1000*(n:ℝ)) ∧
      ‖q.2 - axis 2‖ ≤ 1/(n:ℝ) := by
  have he : link S n / S = 1 / (n : ℝ) := by
    unfold link
    field_simp
  have ht := long_cell_scaled hS hn
  rw [readBox, mem_ofPred_eq, long_terminal_scaled hs hS hn, ht, he] at hq
  have hlong : Trial.long ≠ Trial.sender := by decide
  simpa only [readPoint, hs, hlong, ite_false, inv_smul_smul₀ hS.ne'] using hq

private theorem axis2_norm : ‖(axis 2 : Space3)‖ = 1 := by
  simp [axis, EuclideanSpace.single, PiLp.norm_single]

private theorem long_box_nonempty {s : Program} {S : ℝ} {n : ℕ} (hS : 0 < S)
    {k : Use} :
    (offerBox s S n).Nonempty ∧ (readBox s S n k).Nonempty := by
  refine ⟨⟨(offer s S n/S, S⁻¹ • sourcePoint s S n), ?_⟩,
    ⟨(terminal s S n k/S, S⁻¹ • readPoint s S), ?_⟩⟩
  · simp only [offerBox, mem_ofPred_eq, sub_self, abs_zero, norm_zero]
    exact ⟨by unfold cell link; positivity, by unfold link; positivity⟩
  · simp only [readBox, mem_ofPred_eq, sub_self, abs_zero, norm_zero]
    exact ⟨by unfold cell link; positivity, by unfold link; positivity⟩

/-- Every late long-program terminal window has quantitative physical
contact with the entire offer box for every metric in the fixed strip
envelope. This uses the same endpoint boxes as Timing.Delivery. -/
theorem late_long_contact (g : Metric4) {s : Program} {S : ℝ} {n : ℕ}
    (hs : s.trial = .long) (hlate : s.early = false) (hS : 0 < S) (hn : 16 ≤ n)
    (k : Use)
    (hg : ∀ r : Four, r.1 ∈ Icc (-1 : ℝ) 4 → ‖r.2‖ ≤ 100 →
      ∀ i j, |g r i j - flat4 i j| ≤ 1/1000) :
    Contact g (offerBox s S n) (readBox s S n k) (1/8) := by
  obtain ⟨ho, hr⟩ := long_box_nonempty (s := s) (n := n) (k := k) hS
  refine ⟨ho, hr, ?_⟩
  intro p hp q hq
  have hn' : 0 < n := by omega
  have hnR : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  have hsmall : 1/(n:ℝ) ≤ 1/16 := (div_le_div_iff₀ hpos (by norm_num)).2 (by linarith)
  have hδ : 1/(1000*(n:ℝ)) ≤ 1/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hshift : readOffset k / (10 * (n : ℝ)) ∈ Icc (0 : ℝ) 1 := by
    have hm := readOffset_range k
    exact ⟨div_nonneg hm.1 (by positivity),
      (div_le_one (by positivity)).2 (by linarith [hm.2])⟩
  obtain ⟨hpt, hps⟩ := long_offer_scaled hs hS hn' hp
  obtain ⟨hqt, hqs⟩ := long_read_scaled hs hS hn' hq
  simp only [hlate, Bool.false_eq_true, ite_false] at hqt
  have ht₁ := abs_le.mp (hpt.trans hδ)
  have ht₂ := abs_le.mp (hqt.trans hδ)
  have hqnorm : ‖q.2‖ ≤ 1/16 + 1 := by
    rw [← sub_add_cancel q.2 (axis 2)]
    exact (norm_add_le _ _).trans (by rw [axis2_norm]; exact add_le_add_left (hqs.trans hsmall) _)
  have hdist : ‖q.2 - p.2‖ ≤ 5/4 := by
    calc
      _ ≤ ‖q.2‖ + ‖p.2‖ := norm_sub_le _ _
      _ ≤ (1/16 + 1) + 1/16 := add_le_add hqnorm (hps.trans hsmall)
      _ ≤ _ := by norm_num
  exact contactLine_of_flat_margin g
    ⟨⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩, by linarith [hps.trans hsmall]⟩
    ⟨⟨by linarith [ht₂.1, hshift.1], by linarith [ht₂.2, hshift.2]⟩, by linarith⟩
    (by linarith [ht₂.1, ht₁.2, hshift.1]) hdist hg


private theorem flat_cone_speed {G : Tensor}
    (hG : ∀ i j, |G i j - flat4 i j| ≤ 1/1000)
    {v : Four} (hv : metricPair G v v ≤ 0) :
    ‖v.2‖ ≤ (21/20 : ℝ) * |v.1| := by
  have he := (abs_le.mp
    (metricPair_close_flat (by norm_num : (0 : ℝ) ≤ 1/1000) hG v)).1
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, sq_abs]
  nlinarith only [he, hv, sq_nonneg v.1]

private def LabMetricNearFlat (g : Metric4) : Prop :=
  ∀ p : Four, p.1 ∈ Icc (-1 : ℝ) 4 → ‖p.2‖ ≤ 100 →
    ∀ i j, |g p i j - flat4 i j| ≤ 1/1000

private def directedPiece (g : Metric4) (σ : ℝ) (p q : Four) : Prop :=
  ∃ f : ℝ → Four, f 0 = p ∧ f 1 = q ∧ ContDiff ℝ 1 f ∧
    ∀ t ∈ Icc (0 : ℝ) 1, (f t).1 ∈ Icc (-1 : ℝ) 4 ∧
      0 ≤ σ * (deriv f t).1 ∧ metricPair (g (f t)) (deriv f t) (deriv f t) ≤ 0

private theorem local_curve_displacement {g : Metric4} (hg : LabMetricNearFlat g)
    {σ b : ℝ} (hσ : σ = 1 ∨ σ = -1) (hb : b ∈ Icc (0 : ℝ) 1)
    {f : ℝ → Four} (hf : ContDiff ℝ 1 f)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, (f t).1 ∈ Icc (-1 : ℝ) 4 ∧
      0 ≤ σ * (deriv f t).1 ∧ metricPair (g (f t)) (deriv f t) (deriv f t) ≤ 0)
    (hinside : ∀ t ∈ Icc (0 : ℝ) b, ‖(f t).2‖ ≤ 100) :
    0 ≤ σ * ((f b).1 - (f 0).1) ∧
      ‖(f b).2 - (f 0).2‖ ≤ (21/20 : ℝ) * (σ * ((f b).1 - (f 0).1)) := by
  let v : ℝ → Space3 := fun t => (deriv f t).2
  let d : ℝ → ℝ := fun t => σ * (deriv f t).1
  have hv : Continuous v := hf.continuous_deriv_one.snd
  have hd : Continuous d := hf.continuous_deriv_one.fst.const_mul σ
  have hdiff (t : ℝ) := (hf.differentiable one_ne_zero t).hasDerivAt
  have hdiffTime (t : ℝ) : HasDerivAt (fun z => (f z).1) (deriv f t).1 t := (hdiff t).fst
  have htime : (∫ t in (0 : ℝ)..b, d t) = σ * ((f b).1 - (f 0).1) := by
    rw [mul_sub]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hdiffTime t).const_mul σ) (hd.intervalIntegrable 0 b)
  have hspace : (∫ t in (0 : ℝ)..b, v t) = (f b).2 - (f 0).2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hdiff t).snd) (hv.intervalIntegrable 0 b)
  have subI : Icc (0 : ℝ) b ⊆ Icc 0 1 :=
    fun _ hx => ⟨hx.1, hx.2.trans hb.2⟩
  rw [← htime, ← hspace, ← intervalIntegral.integral_const_mul]
  refine ⟨intervalIntegral.integral_nonneg hb.1 (fun t ht => (hc t (subI ht)).2.1), ?_⟩
  refine (intervalIntegral.norm_integral_le_integral_norm hb.1).trans ?_
  refine intervalIntegral.integral_mono_on hb.1 (hv.norm.intervalIntegrable 0 b)
    ((continuous_const.mul hd).intervalIntegrable 0 b) (fun t ht => ?_)
  obtain ⟨hdate, hsgn, hcausal⟩ := hc t (subI ht)
  have h := flat_cone_speed (hg (f t) hdate (hinside t ht)) hcausal
  have he : |(deriv f t).1| = d t := by
    rcases hσ with rfl | rfl
    · simpa only [d, one_mul] using abs_of_nonneg (by simpa using hsgn)
    · simpa only [d, neg_mul, one_mul] using abs_of_nonpos (by linarith)
  exact he ▸ h

private theorem curve_stays_in_strip {g : Metric4} (hg : LabMetricNearFlat g)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {f : ℝ → Four} (hf : ContDiff ℝ 1 f)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, (f t).1 ∈ Icc (-1 : ℝ) 4 ∧
      0 ≤ σ * (deriv f t).1 ∧ metricPair (g (f t)) (deriv f t) (deriv f t) ≤ 0)
    (h0 : ‖(f 0).2‖ ≤ 10) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖(f t).2‖ ≤ 100 := by
  let radius : ℝ → ℝ := fun t => ‖(f t).2‖
  have hcont : Continuous radius := hf.continuous.snd.norm
  have hfind (t : ℝ) (ht : 0 ≤ t) (hr : 100 ≤ radius t) :
      ∃ a ∈ Icc 0 t, radius a = 100 :=
    intermediate_value_Icc ht hcont.continuousOn
      ⟨show radius 0 ≤ 100 by dsimp [radius]; linarith, hr⟩
  intro t ht
  by_contra! hbad
  obtain ⟨a, ha, he⟩ := hfind t ht.1 hbad.le
  let hits := Icc (0 : ℝ) 1 ∩ radius ⁻¹' {100}
  have hcompact : IsCompact hits := isCompact_Icc.inter_right (isClosed_singleton.preimage hcont)
  have hnonempty : hits.Nonempty := ⟨a, ⟨ha.1, ha.2.trans ht.2⟩, he⟩
  obtain ⟨b, hb, hmin⟩ := hcompact.exists_isMinOn hnonempty continuous_id.continuousOn
  have hins (p : ℝ) (hp : p ∈ Icc (0 : ℝ) b) : ‖(f p).2‖ ≤ 100 := by
    by_contra! hout
    obtain ⟨d, hd, hd100⟩ := hfind p hp.1 hout.le
    have hmem : d ∈ hits := ⟨⟨hd.1, hd.2.trans (hp.2.trans hb.1.2)⟩, hd100⟩
    have hdmin : b ≤ d := hmin hmem
    have hpeq : p = d := le_antisymm (hp.2.trans hdmin) hd.2
    have hp100 : radius p = 100 := hpeq.symm ▸ hd100
    exact (ne_of_gt hout) hp100
  have hstep := (local_curve_displacement hg hσ hb.1 hf hc hins).2
  have hdate : σ * ((f b).1 - (f 0).1) ≤ 5 := by
    have hfirst := (hc 0 (by norm_num)).1
    have hlast := (hc b hb.1).1
    rcases hσ with rfl | rfl <;>
      linarith only [hfirst.1, hfirst.2, hlast.1, hlast.2]
  have hadd := norm_add_le ((f b).2 - (f 0).2) (f 0).2
  rw [sub_add_cancel] at hadd
  have hb100 : ‖(f b).2‖ = 100 := hb.2
  linarith only [hb100, hadd, h0, hstep, hdate]

private theorem directedPiece_bound {g : Metric4} (hg : LabMetricNearFlat g)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p q : Four}
    (h : directedPiece g σ p q) (hp : ‖p.2‖ ≤ 10) :
    q.1 ∈ Icc (-1 : ℝ) 4 ∧ 0 ≤ σ * (q.1 - p.1) ∧
      ‖q.2 - p.2‖ ≤ (21/20 : ℝ) * (σ * (q.1 - p.1)) := by
  obtain ⟨f, h0, h1, hf, hc⟩ := h
  have hs := curve_stays_in_strip hg hσ hf hc (h0 ▸ hp)
  obtain ⟨ht, hd⟩ := local_curve_displacement hg hσ (b := 1) (by norm_num) hf hc hs
  exact ⟨h1 ▸ (hc 1 (by norm_num)).1, h0 ▸ h1 ▸ ht, h0 ▸ h1 ▸ hd⟩

private theorem directedReach_bound {g : Metric4} (hg : LabMetricNearFlat g)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p q : Four}
    (hp : p.1 ∈ Icc (-1 : ℝ) 4 ∧ ‖p.2‖ ≤ 1)
    (hq : Relation.ReflTransGen (directedPiece g σ) p q) :
    q.1 ∈ Icc (-1 : ℝ) 4 ∧ 0 ≤ σ * (q.1 - p.1) ∧
      ‖q.2 - p.2‖ ≤ (21/20 : ℝ) * (σ * (q.1 - p.1)) := by
  induction hq with
  | refl => simpa using hp.1
  | @tail y z _ hyz ih =>
    have hdate : σ * (y.1 - p.1) ≤ 5 := by
      rcases hσ with rfl | rfl <;> linarith only [ih.1.1, ih.1.2, hp.1.1, hp.1.2]
    have hadd := norm_add_le (y.2 - p.2) p.2
    rw [sub_add_cancel] at hadd
    have hy : ‖y.2‖ ≤ 10 := by linarith only [hadd, hp.2, ih.2.2, hdate]
    obtain ⟨hz, hm, hd⟩ := directedPiece_bound hg hσ hyz hy
    refine ⟨hz, by linarith only [ih.2.1, hm], ?_⟩
    have hadd' := norm_add_le (z.2 - y.2) (y.2 - p.2)
    rw [sub_add_sub_cancel] at hadd'
    linarith only [hadd', ih.2.2, hd]


private theorem forward_directed {g : Metric4} {p q : Four}
    (h : causalPiece g (Icc (-1 : ℝ) 4) p q) :
    directedPiece g 1 p q := by
  obtain ⟨f, h0, h1, hf, hc⟩ := h
  exact ⟨f, h0, h1, hf, by simpa only [one_mul] using hc⟩

private theorem reverse_directed {g : Metric4} {p q : Four}
    (h : causalPiece g (Icc (-1 : ℝ) 4) q p) :
    directedPiece g (-1) p q := by
  obtain ⟨f, h0, h1, hf, hc⟩ := h
  let r : ℝ → Four := fun t => f (1 - t)
  have hd (t : ℝ) : deriv r t = -deriv f (1 - t) := by
    have hf' := (hf.differentiable one_ne_zero (1-t)).hasDerivAt
    have hi : HasDerivAt (fun z : ℝ => 1-z) (-1) t := by
      exact (hasDerivAt_id t).const_sub (1 : ℝ)
    simpa only [r, Function.comp_def, zero_sub, neg_smul, one_smul] using (hf'.scomp t hi).deriv
  refine ⟨r, by simp [r, h1], by simp [r, h0],
    hf.comp (contDiff_const.sub contDiff_id), ?_⟩
  intro t ht
  obtain ⟨hc₁, hc₂, hc₃⟩ := hc (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hquad (G : Tensor) (v : Four) : metricPair G (-v) (-v) = metricPair G v v := by
    have h4 (i : Index) : at4 (-v) i = - at4 v i := by
      cases i using Fin.cases <;> simp [at4, PiLp.neg_apply]
    simp only [metricPair, h4, mul_neg, neg_mul, neg_neg]
  rw [hd, hquad]
  exact ⟨hc₁, by simpa using hc₂, hc₃⟩

private theorem nearFlat_reaches {g : Metric4} (hg : LabMetricNearFlat g) {p q : Four}
    (hp : p.1 ∈ Icc (-1 : ℝ) 4 ∧ ‖p.2‖ ≤ 1)
    (h : Reaches g (Icc (-1 : ℝ) 4) p q) :
    p.1 ≤ q.1 ∧ ‖q.2 - p.2‖ ≤ (21/20 : ℝ) * (q.1 - p.1) := by
  have hincl : causalPiece g (Icc (-1 : ℝ) 4) ≤ directedPiece g 1 :=
    fun _ _ => forward_directed
  have hreach := Relation.ReflTransGen.mono hincl p q h
  have hh := (directedReach_bound hg (Or.inl rfl) hp hreach).2
  simpa only [one_mul, sub_nonneg] using hh

private theorem nearFlat_reverse {g : Metric4} (hg : LabMetricNearFlat g) {p q : Four}
    (hp : p.1 ∈ Icc (-1 : ℝ) 4 ∧ ‖p.2‖ ≤ 1)
    (h : Reaches g (Icc (-1 : ℝ) 4) q p) : q.1 ≤ p.1 := by
  have hrev : Relation.ReflTransGen (Function.swap (causalPiece g (Icc (-1 : ℝ) 4))) p q :=
    Relation.reflTransGen_swap.mpr h
  have hincl : Function.swap (causalPiece g (Icc (-1 : ℝ) 4)) ≤ directedPiece g (-1) :=
    fun _ _ => reverse_directed
  have hreach := Relation.ReflTransGen.mono hincl p q hrev
  have hh := (directedReach_bound hg (Or.inr rfl) hp hreach).2.1
  linarith only [hh]

private theorem spatial_le_euclidean (v : Four) : ‖v.2‖ ≤ euclidean4 v := by
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

/-- Every early long-program terminal window stays separated from both
forward and backward causal reach of the entire offer box. The speed
comparison needs metric bounds only on the certified radius-100 strip
because the causal curves cannot exit it. -/
theorem early_long_clearance (g : Metric4) {s : Program} {S : ℝ} {n : ℕ}
    (hs : s.trial = .long) (hearly : s.early = true) (hS : 0 < S) (hn : 16 ≤ n)
    (k : Use)
    (hg : ∀ r : Four, r.1 ∈ Icc (-1 : ℝ) 4 → ‖r.2‖ ≤ 100 →
      ∀ i j, |g r i j - flat4 i j| ≤ 1/1000) :
    Clearance g (Icc (-1 : ℝ) 4) (offerBox s S n) (readBox s S n k) (1/8) := by
  obtain ⟨ho, hr⟩ := long_box_nonempty (s := s) (n := n) (k := k) hS
  refine ⟨ho, hr, ?_⟩
  intro p hp q hq y h
  have hn' : 0 < n := by omega
  have hnR : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  have hsmall : 1/(n:ℝ) ≤ 1/16 := (div_le_div_iff₀ hpos (by norm_num)).2 (by linarith)
  have hδ : 1/(1000*(n:ℝ)) ≤ 1/1000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hshift : readOffset k / (10 * (n : ℝ)) ∈ Icc (0 : ℝ) (1/20) := by
    have hm := readOffset_range k
    refine ⟨div_nonneg hm.1 (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]
    linarith only [hm.2, hnR]
  obtain ⟨hpt, hps⟩ := long_offer_scaled hs hS hn' hp
  obtain ⟨hqt, hqs⟩ := long_read_scaled hs hS hn' hq
  simp only [hearly, ite_true] at hqt
  have ht₁ := abs_le.mp (hpt.trans hδ)
  have ht₂ := abs_le.mp (hqt.trans hδ)
  have hp' : p.1 ∈ Icc (-1 : ℝ) 4 ∧ ‖p.2‖ ≤ 1 :=
    ⟨⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩, by linarith [hps.trans hsmall]⟩
  by_contra! hbad
  have htime : |q.1-y.1| < 1/8 := by
    apply lt_of_le_of_lt _ hbad
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _))
  have hspace : ‖q.2-y.2‖ < 1/8 := (spatial_le_euclidean (q-y)).trans_lt hbad
  rcases h with hforward | hback
  · obtain ⟨_, hdy⟩ := nearFlat_reaches hg hp' hforward
    obtain ⟨hy₁, hy₂⟩ := abs_lt.mp htime
    have hgap : y.1-p.1 ≤ (677 : ℝ)/1000 := by linarith [ht₂.2, ht₁.1, hshift.2]
    have htriangle : (1 : ℝ) ≤ ‖q.2-axis 2‖ + ‖q.2-y.2‖ + ‖y.2-p.2‖ + ‖p.2‖ := by
      rw [← axis2_norm, ← norm_neg (q.2 - axis 2), neg_sub]
      calc
        _ = ‖(axis 2-q.2) + (q.2-y.2) + (y.2-p.2) + p.2‖ := congrArg norm (by abel)
        _ ≤ _ := by
          exact (norm_add_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    linarith only [htriangle, hdy, hgap, hqs.trans hsmall, hspace, hps.trans hsmall]
  · have hdy := nearFlat_reverse hg hp' hback
    have hh := (abs_lt.mp htime).2
    linarith only [hh, hdy, ht₁.2, ht₂.1, hshift.1]


open Filter in
/-- One common tail supplies the full contact and clearance condition
of the native delivery at all terminal reads and both long presets. -/
theorem eventually_long_contact_clearance {n : ℕ → ℕ} {δ : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (hδ : Tendsto δ atTop (𝓝[>] 0)) :
    ∀ᶠ j in atTop, ∀ s : Program, s.trial = .long → ∀ k : Use, ∀ g : Metric4,
      (∀ p : Four, p.1 ∈ Icc (-1 : ℝ) 4 → ‖p.2‖ ≤ 100 → ∀ i l,
        |g p i l - flat4 i l| ≤ physicalS j ^ (-1 + δ j)) →
      if s.early then
        Clearance g (Icc (-1 : ℝ) 4) (offerBox s (physicalS j) (n j))
          (readBox s (physicalS j) (n j) k) (1/8)
      else Contact g (offerBox s (physicalS j) (n j))
        (readBox s (physicalS j) (n j) k) (1/8) := by
  have hgrow : Tendsto physicalS atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hr : Tendsto (fun j => physicalS j ^ (-(1/2) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hgrow
  have hδ' := (tendsto_nhdsWithin_iff.mp hδ).1.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)
  filter_upwards [hδ', hr.eventually_lt_const (by norm_num : (0 : ℝ) < 1/1000),
    hn.eventually (eventually_ge_atTop 16)] with j hjδ hjr hjn
  intro s hs k g hg
  have hS : 1 ≤ physicalS j := one_le_pow₀ (by norm_num)
  have hm : LabMetricNearFlat g := fun p hp hr i l =>
    (hg p hp hr i l).trans ((Real.rpow_le_rpow_of_exponent_le hS (by linarith)).trans hjr.le)
  cases hEarly : s.early
  · simp only [Bool.false_eq_true, ite_false]
    exact late_long_contact g hs hEarly (zero_lt_one.trans_le hS) hjn k hm
  · simp only [ite_true]
    exact early_long_clearance g hs hEarly (zero_lt_one.trans_le hS) hjn k hm

end QG.Scalar.Laboratory
