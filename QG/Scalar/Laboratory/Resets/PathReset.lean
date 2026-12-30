import QG.ScalarModel.Entanglement
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Compact profiles for the four independent path resets. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Classical Topology

namespace QG.Scalar.Laboratory
open ScalarModel
open ScalarModel.Paths

private def packetBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def packetMass : ℝ := ∫ y, packetBump y ^ 2

private theorem packetMass_pos : 0 < packetMass := by
  have hc : Continuous (fun y => packetBump y ^ 2) := packetBump.continuous.pow 2
  have hcmp : HasCompactSupport (fun y => packetBump y ^ 2) := by
    simp only [pow_two]
    exact packetBump.hasCompactSupport.mul_left
  exact integral_pos_of_integrable_nonneg_nonzero (x := 0) hc
    (hc.integrable_of_hasCompactSupport hcmp) (fun _ => sq_nonneg _)
    (pow_ne_zero 2 (packetBump.pos_of_mem_ball (mem_ball_self packetBump.rOut_pos)).ne')

private def resetPacket (y : ℝ) : ℝ := (Real.sqrt packetMass)⁻¹ * packetBump y

private theorem resetPacket_fresh :
    (∀ n : ℕ, ContDiff ℝ n resetPacket) ∧ tsupport resetPacket ⊆ Ioo (-1) 1 ∧
      Function.Even resetPacket ∧ (∫ s, resetPacket s ^ 2) = 1 := by
  refine ⟨fun _ => contDiff_const.mul packetBump.contDiff, ?_, ?_, ?_⟩
  · have h : tsupport resetPacket ⊆ tsupport (packetBump : ℝ → ℝ) :=
      tsupport_smul_subset_right (fun _ : ℝ => (Real.sqrt packetMass)⁻¹) _
    apply h.trans
    rw [packetBump.tsupport_eq]
    intro y hy
    have habs : |y| ≤ 1 / 2 := by simpa [Real.dist_eq, packetBump] using hy
    obtain ⟨hneg, hpos⟩ := abs_le.mp habs
    exact ⟨by linarith, by linarith⟩
  · intro y
    simp only [resetPacket, packetBump.neg]
  · simp only [resetPacket, mul_pow, integral_const_mul]
    change (Real.sqrt packetMass)⁻¹ ^ 2 * packetMass = 1
    rw [inv_pow, Real.sq_sqrt packetMass_pos.le, inv_mul_cancel₀ packetMass_pos.ne']

private def collarBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private def resetCollar (y : ℝ) : ℝ := (Real.pi / 2) * collarBump y

private theorem resetCollar_spec :
    (∀ n : ℕ, ContDiff ℝ n resetCollar) ∧ ∀ y,
      resetCollar y ∈ Icc 0 (Real.pi / 2) ∧
      (|y| ≤ 1 / 8 → resetCollar y = Real.pi / 2) ∧
      (1 / 4 ≤ |y| → resetCollar y = 0) := by
  refine ⟨fun _ => contDiff_const.mul collarBump.contDiff, fun y => ⟨?_, ?_, ?_⟩⟩
  · exact ⟨mul_nonneg (by positivity) (collarBump.nonneg' y),
      mul_le_of_le_one_right (by positivity) collarBump.le_one⟩
  · intro hy
    have h := collarBump.one_of_mem_closedBall (x := y) (by simpa [Real.dist_eq, collarBump] using hy)
    simp [resetCollar, h]
  · intro hy
    have h := collarBump.zero_of_le_dist (x := y) (by simpa [Real.dist_eq, collarBump] using hy)
    simp [resetCollar, h]

private theorem pathProfile_nonzero (l : Layout) (i : Paths.Slot) : l.f i ≠ 0 := by
  intro h
  apply l.compact.2.1
  ext x
  let a := (if i.2 = 0 then l.u else -l.u) • axis 0 + (if i.1 then -l.v else l.v) • axis 1
  have ht : l.f i (x + a) = l.bump x := by
    simpa [a] using l.translate i (x + a)
  rw [h] at ht
  exact ht.symm

private def pathProfileMass (l : Layout) (i : Paths.Slot) : ℝ := ∫ y, l.f i y ^ 2

private theorem pathProfileMass_pos (l : Layout) (i : Paths.Slot) : 0 < pathProfileMass l i := by
  have hn : ∃ x : Space3, l.f i x ≠ 0 := by
    by_contra! he
    exact pathProfile_nonzero l i (SchwartzMap.ext fun x => by simpa using he x)
  obtain ⟨x, hx⟩ := hn
  have hi : Integrable (fun y => l.f i y ^ 2) := by
    simp only [pow_two]
    exact ((l.f i).memLp 2 volume).integrable_mul ((l.f i).memLp 2 volume)
  exact integral_pos_of_integrable_nonneg_nonzero ((l.f i).continuous.pow 2) hi
    (fun _ => sq_nonneg _) (pow_ne_zero 2 hx)

private def pathPlaneCoeff (c : Constants) (l : Layout) (r : ℝ) (i : Paths.Slot) : ℝ :=
  -c.hbar / (r * pathProfileMass l i)

private def pathPlaneLabel (c : Constants) (l : Layout) (r : ℝ) (i : Paths.Slot) : Label :=
  configPulse (pathPlaneCoeff c l r i • l.f i)

private theorem pathPlane_support (c : Constants) (l : Layout) (r : ℝ) (i : Paths.Slot) :
    SliceSupport (pathPlaneLabel c l r i).1 (tsupport (l.f i)) ∧
      SliceSupport (pathPlaneLabel c l r i).2 (tsupport (l.f i)) := by
  refine ⟨⟨?_, fun a b => ?_⟩, ?_⟩
  · change tsupport (pathPlaneCoeff c l r i • (l.f i : Function3)) ⊆ tsupport (l.f i)
    exact tsupport_smul_subset_right (fun _ : Space3 => pathPlaneCoeff c l r i) _
  · change tsupport ((0 : TT).val a b) ⊆ _
    simp
  · change SliceSupport 0 _
    simp [SliceSupport]

private theorem pathPlane_sigma (c : Constants) (l : Layout) (r : ℝ) (i j : Paths.Slot) :
    sigma (legLoad l r i) (pathPlaneLabel c l r j) =
      -(r * pathPlaneCoeff c l r j) * ∫ y, l.f i y * l.f j y := by
  simp [sigma, pathPlaneLabel, legLoad, momentumPulse, configPulse, flat]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

private theorem pathPlane_bracket (c : Constants) (l : Layout) {r : ℝ} (hr : r ≠ 0)
    (i j : Paths.Slot) :
    sigma (legLoad l r i) (pathPlaneLabel c l r j) = if i = j then c.hbar else 0 := by
  rw [pathPlane_sigma]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    simp only [← pow_two]
    change -(r * (-c.hbar / (r * pathProfileMass l i))) * pathProfileMass l i = _
    field_simp [hr, (pathProfileMass_pos l i).ne']
  · rw [ite_eq_right h]
    have hz (x : Space3) : l.f i x * l.f j x = 0 := by
      by_cases hi : x ∈ tsupport (l.f i)
      · rw [image_eq_zero_of_notMem_tsupport (fun hj => Set.disjoint_left.mp (l.separate h) hi hj),
          mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hi, zero_mul]
    simp only [hz, integral_zero, mul_zero]

/-- The four compact symplectic pairs, normalized fresh packet and smooth
export collar for any layout and any nonzero load amplitude. -/
def pathReset (c : Constants) (l : Layout) {r : ℝ} (hr : r ≠ 0) : Reset l r c where
  packet := fun _ => resetPacket
  fresh := fun _ => resetPacket_fresh
  q := pathPlaneLabel c l r
  plane := fun i => ⟨(pathPlane_support c l r i).1, (pathPlane_support c l r i).2,
    (pathPlane_bracket c l hr i i).trans (ite_eq_left rfl)⟩
  α := resetCollar
  collar := resetCollar_spec

theorem pathReset_nonempty (c : Constants) (l : Layout) {r : ℝ} (hr : r ≠ 0) :
    Nonempty (Reset l r c) :=
  ⟨pathReset c l hr⟩

/-- A unit load shifts its own normalized position and leaves the three
other reset coordinates unchanged. -/
theorem pathReset_bracket (c : Constants) (l : Layout) {r : ℝ} (hr : r ≠ 0)
    (i j : Paths.Slot) :
    sigma (legLoad l r i) ((pathReset c l hr).q j) = if i = j then c.hbar else 0 :=
  pathPlane_bracket c l hr i j

/-- The nonzero-load condition is precisely the obstruction to the specified
canonical normalization. -/
theorem pathReset_nonempty_iff (c : Constants) (l : Layout) (r : ℝ) :
    Nonempty (Reset l r c) ↔ r ≠ 0 := by
  refine ⟨?_, pathReset_nonempty c l⟩
  rintro ⟨R⟩ rfl
  have hp := (R.plane (false, 0)).2.2
  simp [sigma, legLoad, flat] at hp
  exact c.quantum.ne' hp.symm

/-- The fresh packet characteristic is normalized at the zero displacement. -/
theorem pathReset_value_zero {c : Constants} {l : Layout} {r : ℝ} (R : Reset l r c) :
    resetValue R 0 0 = 1 := by
  unfold resetValue
  apply Finset.prod_eq_one
  intro i _
  simp only [Pi.zero_apply, zero_div, sub_zero, zero_mul, cis, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one, ← pow_two, ← Complex.ofReal_pow, integral_complex_ofReal]
  rw [(R.fresh i).2.2.2, Complex.ofReal_one]

/-- The two successful local outcomes and the retained local erasure have
total squared amplitude one, including at each partial export angle. -/
theorem pathReset_local_export_norm {c : Constants} {l : Layout} {r : ℝ}
    (R : Reset l r c) (t y : ℝ) :
    Real.sin (t * R.α y) ^ 2 + Real.sin (t * R.α (y - 1)) ^ 2 +
      (Real.cos (t * R.α y) * Real.cos (t * R.α (y - 1))) ^ 2 = 1 := by
  by_cases hy : 1 / 4 ≤ |y|
  · simp only [(R.collar.2 y).2.2 hy, mul_zero, Real.sin_zero, zero_pow (by decide : 2 ≠ 0),
      zero_add, Real.cos_zero, one_mul]
    exact Real.sin_sq_add_cos_sq _
  · have htriangle : 1 ≤ |y| + |y - 1| := by
      have h := abs_sub y (y - 1)
      rw [show y - (y - 1) = 1 by ring, abs_one] at h
      exact h
    have hy' : 1 / 4 ≤ |y - 1| := by
      linarith only [htriangle, lt_of_not_ge hy]
    simp only [(R.collar.2 (y - 1)).2.2 hy', mul_zero, Real.sin_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero, Real.cos_zero, mul_one]
    exact Real.sin_sq_add_cos_sq _

end QG.Scalar.Laboratory
