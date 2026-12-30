import QG.Scalar.Measurements.Area.VacuumArea
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The exact vacuum diamond at the canonical zero mark. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Interval InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null QG.Canonical.Null
open private vacuumTensor vacuum_metric_of_ae from QG.Scalar.Measurements.Area.VacuumArea
private theorem vacuum_cone_quad (v : Four) :
    metricPair vacuumTensor v v = ‖v.2‖ ^ 2 - v.1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  unfold metricPair vacuumTensor
  simp only [Fin.sum_univ_succ, assemble, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
    at4, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, one_pow,
    zero_add, neg_one_mul, zero_mul]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp [Matrix.one_apply, Fin.sum_univ_three, mul_comm, add_assoc]
  ring

private theorem vacuum_causalPiece_displacement {I : Set ℝ} {p q : Four}
    (h : causalPiece (fun _ => vacuumTensor) I p q) :
    ‖q.2 - p.2‖ ≤ q.1 - p.1 := by
  obtain ⟨f, h₀, h₁, hf, hc⟩ := h
  let v : ℝ → Space3 := fun t => (deriv f t).2
  let d : ℝ → ℝ := fun t => (deriv f t).1
  have hv : Continuous v := hf.continuous_deriv_one.snd
  have hd : Continuous d := hf.continuous_deriv_one.fst
  have hf' (t : ℝ) := (hf.differentiable one_ne_zero t).hasDerivAt
  have htime : (∫ t in (0 : ℝ)..1, d t) = q.1 - p.1 := by
    rw [← h₀, ← h₁]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hf' t).fst) (hd.intervalIntegrable 0 1)
  have hspace : (∫ t in (0 : ℝ)..1, v t) = q.2 - p.2 := by
    rw [← h₀, ← h₁]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hf' t).snd) (hv.intervalIntegrable 0 1)
  rw [← htime, ← hspace]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one (hv.norm.intervalIntegrable 0 1)
      (hd.intervalIntegrable 0 1) fun t ht => ?_)
  obtain ⟨_, htime, hcone⟩ := hc t ht
  rw [vacuum_cone_quad] at hcone
  exact (sq_le_sq₀ (norm_nonneg _) htime).mp (sub_nonpos.mp hcone)

private theorem vacuum_reaches_displacement {I : Set ℝ} {p q : Four}
    (h : Reaches (fun _ => vacuumTensor) I p q) :
    ‖q.2 - p.2‖ ≤ q.1 - p.1 := by
  induction h with
  | refl => simp
  | @tail r q _ hrq ih =>
    have hlast := vacuum_causalPiece_displacement hrq
    have htriangle := norm_add_le (q.2 - r.2) (r.2 - p.2)
    rw [sub_add_sub_cancel] at htriangle
    linarith only [hlast, ih, htriangle]

private theorem vacuum_reaches_of_displacement {I : Set ℝ} {p q : Four}
    (hI : Icc p.1 q.1 ⊆ I) (h : ‖q.2 - p.2‖ ≤ q.1 - p.1) :
    Reaches (fun _ => vacuumTensor) I p q := by
  have htime := (norm_nonneg (q.2 - p.2)).trans h
  apply Relation.ReflTransGen.single
  let f : ℝ → Four := fun t => p + t • (q - p)
  have hf (t : ℝ) : HasDerivAt f (q - p) t := by
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id t).smul_const (q - p)).const_add p)
  refine ⟨f, by simp [f], by simp [f], ?_, fun t ht => ?_⟩
  · exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hl := mul_nonneg ht.1 htime
  have hu := mul_le_mul_of_nonneg_right ht.2 htime
  refine ⟨hI ⟨by change p.1 ≤ p.1 + t * (q.1 - p.1); linarith,
    by change p.1 + t * (q.1 - p.1) ≤ q.1; linarith⟩, ?_⟩
  rw [(hf t).deriv, vacuum_cone_quad]
  exact ⟨htime, sub_nonpos.mpr ((sq_le_sq₀ (norm_nonneg _) htime).mpr h)⟩

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} (D : Diamond e b 0)

private theorem flatDiamond_vacuum : D.g = fun _ => vacuumTensor := by
  change metricPath c e.lift (e.flow (0 + energyData c (0 : Label))) = _
  apply vacuum_metric_of_ae
  simp

/-- The two canonical null arrivals fix the two vacuum tip dates. -/
theorem flatDiamond_tip_dates : D.past = -b ∧ D.future = b := by
  have hDates := D.regular.2.1
  have hn : ‖axis (0 : Axis)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq]
    simp [axis]
  let p : Four := (0, b • axis (0 : Axis))
  have hb : 0 < b := D.regular.2.2.2.2.1
  have hnorm : ‖p.2‖ = b := by
    simp [p, norm_smul, Real.norm_eq_abs, abs_of_pos hb, hn]
  have hp : p ∈ rimSphere b := ⟨rfl, hnorm⟩
  obtain ⟨hPast, hFuture⟩ := D.upper.arrivals p hp
  change nullBoundary D.g D.slab (D.past, 0) p at hPast
  change nullBoundary D.g D.slab p (D.future, 0) at hFuture
  rw [flatDiamond_vacuum D] at hPast hFuture
  have hl := vacuum_reaches_displacement hPast.1
  have hu := vacuum_reaches_displacement hFuture.1
  change ‖p.2 - 0‖ ≤ 0 - D.past at hl
  have hl' : b ≤ -D.past := by simpa only [sub_zero, hnorm, zero_sub] using hl
  change ‖0 - p.2‖ ≤ D.future - 0 at hu
  have hu' : b ≤ D.future := by simpa only [zero_sub, norm_neg, hnorm, sub_zero] using hu
  constructor
  · by_contra hne
    have hlt : b < -D.past := lt_of_le_of_ne hl' (by intro h; apply hne; linarith)
    let U : Set Four := {z | ‖z.2‖ < z.1 - D.past ∧ z.1 < D.future}
    have hU : IsOpen U := (isOpen_lt continuous_snd.norm (continuous_fst.sub continuous_const)).inter
      (isOpen_lt continuous_fst continuous_const)
    have hpU : p ∈ U := by
      change ‖p.2‖ < 0 - D.past ∧ 0 < D.future
      rw [hnorm, zero_sub]
      exact ⟨hlt, D.regular.2.2.2.1⟩
    have hSub : U ⊆ {z | Reaches (fun _ => vacuumTensor) D.slab (D.past, 0) z} := by
      intro z hz
      change ‖z.2‖ < z.1 - D.past ∧ z.1 < D.future at hz
      exact vacuum_reaches_of_displacement
        (fun _ ht => hDates ⟨ht.1, ht.2.trans hz.2.le⟩) (by simpa using hz.1.le)
    exact hPast.2.1.2 (interior_maximal hSub hU hpU)
  · by_contra hne
    have hlt : b < D.future := lt_of_le_of_ne hu' (Ne.symm hne)
    let U : Set Four := {z | ‖z.2‖ < D.future - z.1 ∧ D.past < z.1}
    have hU : IsOpen U := (isOpen_lt continuous_snd.norm (continuous_const.sub continuous_fst)).inter
      (isOpen_lt continuous_const continuous_fst)
    have hpU : p ∈ U := by
      change ‖p.2‖ < D.future - 0 ∧ D.past < 0
      rw [hnorm, sub_zero]
      exact ⟨hlt, D.regular.2.2.1⟩
    have hSub : U ⊆ {z | Reaches (fun _ => vacuumTensor) D.slab z (D.future, 0)} := by
      intro z hz
      change ‖z.2‖ < D.future - z.1 ∧ D.past < z.1 at hz
      exact vacuum_reaches_of_displacement
        (fun _ ht => hDates ⟨hz.2.le.trans ht.1, ht.2⟩) (by simpa using hz.1.le)
    exact hFuture.2.2.2 (interior_maximal hSub hU hpU)

/-- The canonical zero-mark domain is the open speed-one double cone. -/
theorem flatDiamond_domain : D.domain = {p | ‖p.2‖ + |p.1| < b} := by
  obtain ⟨hPast, hFuture⟩ := flatDiamond_tip_dates D
  have hDates : Icc (-b) b ⊆ D.slab := by
    simpa only [hPast, hFuture] using D.regular.2.1
  have hb : 0 < b := D.regular.2.2.2.2.1
  rw [D.diamond]
  change interior {p | Reaches D.g D.slab (D.past, 0) p ∧
    Reaches D.g D.slab p (D.future, 0)} = _
  rw [flatDiamond_vacuum D, hPast, hFuture]
  have hClosed : {p : Four | Reaches (fun _ => vacuumTensor) D.slab (-b, 0) p ∧
      Reaches (fun _ => vacuumTensor) D.slab p (b, 0)} = {p | ‖p.2‖ + |p.1| ≤ b} := by
    ext p
    constructor
    · rintro ⟨hl, hu⟩
      have h₁ : ‖p.2‖ ≤ p.1 + b := by simpa using vacuum_reaches_displacement hl
      have h₂ : ‖p.2‖ ≤ b - p.1 := by simpa using vacuum_reaches_displacement hu
      change ‖p.2‖ + |p.1| ≤ b
      rcases le_total 0 p.1 with hp | hp
      · rw [abs_of_nonneg hp]; linarith
      · rw [abs_of_nonpos hp]; linarith
    · intro hp
      have h : ‖p.2‖ + |p.1| ≤ b := hp
      have ht : |p.1| ≤ b := by linarith [norm_nonneg p.2]
      obtain ⟨hl, hu⟩ := abs_le.mp ht
      refine ⟨vacuum_reaches_of_displacement (fun t ht => hDates ⟨ht.1, ht.2.trans hu⟩) ?_,
        vacuum_reaches_of_displacement (fun t ht => hDates ⟨hl.trans ht.1, ht.2⟩) ?_⟩
      · change ‖p.2 - 0‖ ≤ p.1 - -b
        simp only [sub_zero, sub_neg_eq_add]
        linarith [neg_le_abs p.1]
      · change ‖0 - p.2‖ ≤ b - p.1
        simp only [zero_sub, norm_neg]
        linarith [le_abs_self p.1]
  rw [hClosed]
  apply Subset.antisymm _ (interior_maximal (fun _ hp => le_of_lt hp)
    (isOpen_lt (continuous_snd.norm.add continuous_fst.abs) continuous_const))
  intro p hp
  let S : Set Four := {p | ‖p.2‖ + |p.1| ≤ b}
  have hle : p ∈ S := interior_subset hp
  change ‖p.2‖ + |p.1| < b
  by_contra! hge
  have he := le_antisymm (show ‖p.2‖ + |p.1| ≤ b from hle) hge
  have hcont : Continuous (fun s : ℝ => s • p) := continuous_id.smul continuous_const
  have hbase : interior S ∈ 𝓝 p := isOpen_interior.mem_nhds hp
  have htend : Tendsto (fun s : ℝ => s • p) (𝓝 1) (𝓝 p) := by
    simpa only [one_smul] using (hcont.continuousAt (x := 1)).tendsto
  have hnear : ∀ᶠ s : ℝ in 𝓝 1, s • p ∈ interior S := htend.eventually hbase
  have hright : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hg⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and hright).exists
  have hmem : s • p ∈ S := interior_subset hs
  have hval : ‖(s • p).2‖ + |(s • p).1| ≤ b := hmem
  have hspos : 0 < s := zero_lt_one.trans hg
  simp only [Prod.smul_snd, Prod.smul_fst, norm_smul, Real.norm_eq_abs, smul_eq_mul,
      abs_mul, abs_of_pos hspos, ← mul_add, he] at hval
  exact (not_le_of_gt (lt_mul_of_one_lt_left hb hg)) hval

end QG.Scalar.Laboratory
