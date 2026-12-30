import QG.Canonical.BlackHoles.Driven

/-! The Page curve's crossing and peak, and exact attainment on a finite tape. -/

noncomputable section

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.RecordTape
open QG.ScalarModel.BH (alpha sigmaRate Barrier)
open QG.ScalarModel.BH.Page (fraction peak)
open QG.Canonical.BH QG.Canonical.BH.Page
open scoped Classical

variable {J : ℝ} (a : Pair J) (F : Barrier) (i : Bool)

private theorem mass_pos : 0 < mf a i := by
  have hm : mf a i ∈ Set.Ioo (31 / 32 : ℝ) 1 := (a.calibration i).1
  exact (by norm_num : 0 < (31 / 32 : ℝ)).trans hm.1

private theorem fraction_bounds (hα : 0 < alpha F) (hσ : 0 < sigmaRate F) :
    fraction F ∈ Set.Ioo (0 : ℝ) 1 := by
  have hp := Real.pi_pos
  have hd : 0 < sigmaRate F + 8 * Real.pi * alpha F := by positivity
  exact ⟨div_pos hσ hd, (div_lt_one hd).mpr (lt_add_of_pos_right _ (by positivity))⟩

private theorem extinction_scale (hα : 0 < alpha F) :
    3 * alpha F * extinction a F i = (mf a i) ^ 3 := by
  rw [extinction, mul_div_cancel₀ _ (by positivity)]

theorem pageDate_mem_Ioo (hα : 0 < alpha F) (hσ : 0 < sigmaRate F) :
    pageDate a F i ∈ Set.Ioo (0 : ℝ) (extinction a F i) := by
  have hf := fraction_bounds F hα hσ
  have he : 0 < extinction a F i := by unfold extinction; have := mass_pos a i; positivity
  have hp := Real.rpow_pos_of_pos hf.1 (3 / 2 : ℝ)
  have hq := Real.rpow_lt_one hf.1.le hf.2 (by norm_num : 0 < (3 / 2 : ℝ))
  exact ⟨mul_pos he (sub_pos.mpr hq),
    mul_lt_of_lt_one_right he (sub_lt_self _ hp)⟩

private theorem z_sq (y : ℝ) :
    z a F i y ^ 2 = (max ((mf a i) ^ 3 - 3 * alpha F * y) 0) ^ (2 / 3 : ℝ) := by
  rw [z, ← Real.rpow_mul_natCast (le_max_right _ _)]
  norm_num

private theorem z_sq_at_pageDate (hα : 0 < alpha F) (hσ : 0 < sigmaRate F) :
    z a F i (pageDate a F i) ^ 2 = (mf a i) ^ 2 * fraction F := by
  have hm := mass_pos a i
  have hf := (fraction_bounds F hα hσ).1
  have hrad :
      (mf a i) ^ 3 - 3 * alpha F * pageDate a F i =
        (mf a i) ^ 3 * fraction F ^ (3 / 2 : ℝ) := by
    calc
      _ = (mf a i) ^ 3 - (3 * alpha F * extinction a F i) *
          (1 - fraction F ^ (3 / 2 : ℝ)) := by rw [pageDate]; ring
      _ = _ := by rw [extinction_scale a F i hα]; ring
  rw [z_sq, hrad, max_eq_left (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (mf a i) 3, ← Real.rpow_mul hm.le, ← Real.rpow_mul hf.le]
  norm_num [Real.rpow_natCast]

theorem pageDate_crossing (hα : 0 < alpha F) (hσ : 0 < sigmaRate F) :
    h a F i (pageDate a F i) = capacity a F i (pageDate a F i) := by
  have hp := Real.pi_pos
  have hd : 0 < sigmaRate F + 8 * Real.pi * alpha F := by positivity
  rw [h, capacity, z_sq_at_pageDate a F i hα hσ, fraction]
  field_simp [hα.ne', hd.ne']
  ring

private theorem z_sq_antitone (hα : 0 < alpha F) : Antitone fun y => z a F i y ^ 2 := by
  intro s t hst
  change z a F i t ^ 2 ≤ z a F i s ^ 2
  rw [z_sq, z_sq]
  refine Real.rpow_le_rpow (le_max_right _ _) (max_le_max ?_ le_rfl) (by norm_num)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hst (by positivity)) _

private theorem z_sq_strict (hα : 0 < alpha F) {s t : ℝ} (hst : s < t)
    (hs : s < extinction a F i) : z a F i t ^ 2 < z a F i s ^ 2 := by
  have hp : 0 < 3 * alpha F := by positivity
  have hpos : 0 < (mf a i) ^ 3 - 3 * alpha F * s := by
    rw [← extinction_scale a F i hα]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left hs hp)
  rw [z_sq, z_sq, max_eq_left hpos.le]
  exact Real.rpow_lt_rpow (le_max_right _ _)
    (max_lt (sub_lt_sub_left (mul_lt_mul_of_pos_left hst hp) _) hpos) (by norm_num)

private theorem h_monotone (hα : 0 < alpha F) (hσ : 0 < sigmaRate F) :
    Monotone (h a F i) := by
  intro s t hst
  unfold h
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (z_sq_antitone a F i hα hst) _)
    (by positivity)

private theorem capacity_antitone (hα : 0 < alpha F) : Antitone (capacity a F i) := by
  intro s t hst
  unfold capacity
  exact mul_le_mul_of_nonneg_left (z_sq_antitone a F i hα hst) (by positivity)

private theorem h_lt (hα : 0 < alpha F) (hσ : 0 < sigmaRate F)
    {s t : ℝ} (hst : s < t) (hs : s < extinction a F i) :
    h a F i s < h a F i t := by
  unfold h
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (z_sq_strict a F i hα hst hs) _)
    (by positivity)

private theorem capacity_lt (hα : 0 < alpha F) {s t : ℝ} (hst : s < t)
    (hs : s < extinction a F i) : capacity a F i t < capacity a F i s := by
  unfold capacity
  exact mul_lt_mul_of_pos_left (z_sq_strict a F i hα hst hs) (by positivity)

theorem curve_strictMax (hα : 0 < alpha F) (hσ : 0 < sigmaRate F)
    {y : ℝ} (hy : y ≠ pageDate a F i) :
    curve a F i y < curve a F i (pageDate a F i) := by
  have hd := (pageDate_mem_Ioo a F i hα hσ).2
  have hc := pageDate_crossing a F i hα hσ
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · rw [curve, curve, min_eq_left hc.le]
    exact (min_le_left _ _).trans_lt (h_lt a F i hα hσ hlt (hlt.trans hd))
  · rw [curve, curve, min_eq_right hc.ge]
    exact (min_le_right _ _).trans_lt (capacity_lt a F i hα hgt hd)

/-- A positive time radius gives a uniform positive gap below the peak. -/
theorem curve_gap (hα : 0 < alpha F) (hσ : 0 < sigmaRate F) {r : ℝ} (hr : 0 < r) :
    ∃ gap > 0, ∀ y, r ≤ |y - pageDate a F i| →
      curve a F i y ≤ curve a F i (pageDate a F i) - gap := by
  let e := pageDate a F i
  have hd : e < extinction a F i := (pageDate_mem_Ioo a F i hα hσ).2
  have hl : e - r < e := sub_lt_self _ hr
  have ht : e < e + r := lt_add_of_pos_right _ hr
  have hc : h a F i e = capacity a F i e := pageDate_crossing a F i hα hσ
  have heh : curve a F i e = h a F i e := min_eq_left hc.le
  have hec : curve a F i e = capacity a F i e := min_eq_right hc.ge
  let leftGap := h a F i e - h a F i (e - r)
  let rightGap := capacity a F i e - capacity a F i (e + r)
  let gap := min leftGap rightGap
  refine ⟨gap, lt_min (sub_pos.mpr (h_lt a F i hα hσ hl (hl.trans hd)))
    (sub_pos.mpr (capacity_lt a F i hα ht hd)), ?_⟩
  intro y hy
  change r ≤ |y - e| at hy
  change curve a F i y ≤ curve a F i e - gap
  rcases le_abs.mp hy with hy | hy
  · have hy' : e + r ≤ y := by linarith
    calc
      curve a F i y ≤ capacity a F i y := min_le_right _ _
      _ ≤ capacity a F i (e + r) := capacity_antitone a F i hα hy'
      _ = curve a F i e - rightGap := by rw [hec]; dsimp [rightGap]; ring
      _ ≤ _ := sub_le_sub_left (min_le_right _ _) _
  · have hy' : y ≤ e - r := by linarith
    calc
      curve a F i y ≤ h a F i y := min_le_left _ _
      _ ≤ h a F i (e - r) := h_monotone a F i hα hσ hy'
      _ = curve a F i e - leftGap := by rw [heh]; dsimp [leftGap]; ring
      _ ≤ _ := sub_le_sub_left (min_le_left _ _) _

/-- Choosing one entropy witness at each attainable cut suffices to attain a peak. -/
theorem peak_exists {P : Tape} (d : Marginals P) (τ : State P.H) (last : ℝ)
    (hlast : 0 ≤ last)
    (hs : ∀ y ∈ Set.Icc (0 : ℝ) last, ∃ m, d.size τ (P.through y) m) :
    ∃ y, QG.ScalarModel.BH.Page.peak d τ last y 0 := by
  classical
  let times : Finset ℝ :=
    (insert 0 (Finset.univ.image P.time)).filter fun y => y ∈ Set.Icc (0 : ℝ) last
  have htimes (t : ℝ) : t ∈ times ↔ t ∈ insert 0 (Set.range P.time) ∧ t ∈ Set.Icc 0 last := by
    simp [times]
  have hzero : 0 ∈ times := (htimes 0).mpr ⟨Set.mem_insert _ _, ⟨le_rfl, hlast⟩⟩
  have hcovered (t : ℝ) (ht : t ∈ Set.Icc 0 last) :
      ∃ y ∈ times, P.through y = P.through t := by
    obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image (times.filter (· ≤ t)) id
      ⟨0, Finset.mem_filter.mpr ⟨hzero, ht.1⟩⟩
    obtain ⟨hy, hyt⟩ := Finset.mem_filter.mp hy
    refine ⟨y, hy, Finset.Subset.antisymm (nested P hyt) ?_⟩
    intro j hj
    have hjt : P.time j ≤ t := by simpa [Tape.through] using hj
    have hjy : P.time j ≤ y := by
      by_cases hj0 : 0 ≤ P.time j
      · exact hmax _ (Finset.mem_filter.mpr
          ⟨(htimes _).mpr ⟨Set.mem_insert_of_mem _ (Set.mem_range_self j),
            ⟨hj0, hjt.trans ht.2⟩⟩, hjt⟩)
      · exact (le_of_lt (lt_of_not_ge hj0)).trans ((htimes y).mp hy).2.1
    simpa [Tape.through] using hjy
  let size (t : ℝ) := if ht : t ∈ Set.Icc (0 : ℝ) last then (hs t ht).choose else 0
  have hsize (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) last) : d.size τ (P.through t) (size t) := by
    dsimp only [size]
    rw [dite_eq_left ht]
    exact (hs t ht).choose_spec
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image times size ⟨0, hzero⟩
  obtain ⟨hydate, hywin⟩ := (htimes y).mp hy
  refine ⟨y, hydate, hywin, size y, hsize y hywin, ?_⟩
  intro t ht
  obtain ⟨s, hs, hcut⟩ := hcovered t ht
  refine ⟨size s, hcut ▸ hsize s ((htimes s).mp hs).2, ?_⟩
  simpa using hmax s hs

theorem size_unique {P : Tape} (d : Marginals P) (τ : State P.H) (A : P.Part)
    {m n : ℝ} (hm : d.size τ A m) (hn : d.size τ A n) : m = n := by
  obtain ⟨σ, hσ, hm⟩ := hm
  obtain ⟨ρ, hρ, hn⟩ := hn
  have hread (B : Op (d.H A)) : σ.read B = ρ.read B := (hσ B).trans (hρ B).symm
  have hdiag : Diagonalizes σ = Diagonalizes ρ := by
    funext s
    have hstate : SameState σ s ↔ SameState ρ s := by
      unfold SameState
      simp only [hread]
    exact propext (and_congr hstate Iff.rfl)
  have hentropy : vonNeumann σ = vonNeumann ρ := by
    unfold vonNeumann
    rw [hdiag]
  have heq := congrArg ENNReal.toReal (hm.2.2.symm.trans (hentropy.trans hn.2.2))
  simpa only [ENNReal.toReal_ofReal hm.2.1, ENNReal.toReal_ofReal hn.2.1] using heq

/-- Uniform cut estimates localize every near-maximizing tape cut when the
normalized peak loss and twice the uniform error lie below the curve gap. -/
theorem peak_localized (hα : 0 < alpha F) (hσ : 0 < sigmaRate F) {r : ℝ} (hr : 0 < r) :
    ∃ gap > 0, ∀ {P : Tape} (d : Marginals P) (τ : State P.H) {last R ε δ y : ℝ},
      pageDate a F i ≤ last → 0 < R → 2 * ε + δ / R ^ 2 < gap →
      (∀ t ∈ Set.Icc (0 : ℝ) last, ∃ s, d.size τ (P.through t) s ∧
        |s / R ^ 2 - curve a F i t| ≤ ε) →
      peak d τ last y δ → |y - pageDate a F i| < r := by
  obtain ⟨gap, hpos, hgap⟩ := curve_gap a F i hα hσ hr
  refine ⟨gap, hpos, ?_⟩
  intro P d τ last R ε δ y hlast hR hbudget hall hpeak
  have hpage : pageDate a F i ∈ Set.Icc (0 : ℝ) last :=
    ⟨(pageDate_mem_Ioo a F i hα hσ).1.le, hlast⟩
  obtain ⟨_, hy, m, hm, hnear⟩ := hpeak
  obtain ⟨n, hn, hnm⟩ := hnear _ hpage
  obtain ⟨sy, hsy, hyclose⟩ := hall y hy
  obtain ⟨sp, hsp, hpclose⟩ := hall _ hpage
  rw [size_unique d τ _ hsy hm] at hyclose
  rw [size_unique d τ _ hsp hn] at hpclose
  have hscale := div_le_div_of_nonneg_right hnm (le_of_lt (sq_pos_of_pos hR))
  rw [add_div] at hscale
  apply lt_of_not_ge
  intro hfar
  have hcurve := hgap y hfar
  have hupper := (abs_le.mp hyclose).2
  have hlower := (abs_le.mp hpclose).1
  linarith

end QG.Scalar.Records
