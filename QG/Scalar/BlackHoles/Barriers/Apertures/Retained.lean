import QG.Scalar.BlackHoles.Barriers.Apertures.UpperBandsCertificate
import QG.Scalar.BlackHoles.Barriers.Apertures.FiniteBands

/-! Reduction of the complete rates to the twelve scalar and odd rows through degree six. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped ENNReal

namespace QG.Scalar.Barriers

/-- Rate of a single magnetic sublevel on its retained frequency band. -/
def retainedRow (F : Barrier) (φ : ℝ → ℝ → ℝ) (s : Species) (l : ℕ) : ℝ≥0∞ :=
  ∫⁻ z in Ioc (finiteBandCut l) (3/2),
    ENNReal.ofReal (φ z (Γ F s l z * thermal z) / (2 * Real.pi))

/-- Multiplet sum for one species through degree six. -/
def retainedSector (F : Barrier) (φ : ℝ → ℝ → ℝ) (s : Species) : ℝ≥0∞ :=
  ∑ l ∈ Finset.Icc (start s) 6, ((2 * l + 1 : ℕ) : ℝ≥0∞) * retainedRow F φ s l

/-- Seven scalar rows and two copies of the five odd rows. -/
def retainedRate (F : Barrier) (φ : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  retainedSector F φ .scalar + 2 * retainedSector F φ .odd

private theorem finiteBandSector_split (F : Barrier) (φ : ℝ → ℝ → ℝ) (s : Species) :
    finiteBandSector F φ s = retainedSector F φ s + UpperBands.sector F φ s := by
  have hs : start s ≤ 6 := by cases s <;> decide
  have hsplit : Finset.Icc (start s) 6 ∪ Finset.Icc 7 17 = Finset.Icc (start s) 17 := by
    ext l
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hd : Disjoint (Finset.Icc (start s) 6) (Finset.Icc 7 17) := by
    rw [Finset.disjoint_left]
    intro l hl hr
    simp only [Finset.mem_Icc] at hl hr
    omega
  unfold finiteBandSector retainedSector UpperBands.sector retainedRow
  rw [← hsplit, Finset.sum_union hd]

/-- The retained and upper-degree pieces partition the original finite band. -/
theorem finiteBandRate_eq_retained_add_upper (F : Barrier) (φ : ℝ → ℝ → ℝ) :
    finiteBandRate F φ = retainedRate F φ + UpperBands.rate F φ := by
  simp only [finiteBandRate, finiteBandSector_split, retainedRate, UpperBands.rate, mul_add]
  ac_rfl

private theorem retained_bounds (F : Barrier) (φ : ℝ → ℝ → ℝ) {u t : ℝ}
    (hu₀ : 0 ≤ u) (ht₀ : 0 ≤ t)
    (hu : UpperBands.rate F φ ≤ ENNReal.ofReal u)
    (ht : finiteBandRate F φ ≤ integrated (fun i z => φ z (occupation F i z)) ∧
      integrated (fun i z => φ z (occupation F i z)) ≤ finiteBandRate F φ + ENNReal.ofReal t) :
    retainedRate F φ ≤ integrated (fun i z => φ z (occupation F i z)) ∧
    integrated (fun i z => φ z (occupation F i z)) ≤ retainedRate F φ + ENNReal.ofReal (u + t) := by
  rw [finiteBandRate_eq_retained_add_upper] at ht
  refine ⟨?_, ht.2.trans ?_⟩
  · exact (le_self_add (b := UpperBands.rate F φ)).trans ht.1
  · rw [add_assoc, ENNReal.ofReal_add hu₀ ht₀]
    exact add_le_add le_rfl (add_le_add hu le_rfl)

/-- Discarding all but the twelve retained rows adds at most (71/10^{15}) to power. -/
theorem integrated_power_retained_bounds (F : Barrier) :
    retainedRate F (fun z r => z * r) ≤ integrated (fun i z => z * occupation F i z) ∧
    integrated (fun i z => z * occupation F i z) ≤
      retainedRate F (fun z r => z * r) + ENNReal.ofReal (71 / 10^15) := by
  have h := retained_bounds F (fun z r => z * r)
    (by norm_num : 0 ≤ (4 / 10^14 : ℝ)) (by norm_num : 0 ≤ (31 / 10^15 : ℝ))
    (UpperBands.power_lt F).le (integrated_power_finiteBand_bounds F)
  convert h using 2
  norm_num

/-- Discarding all but the twelve retained rows adds at most (106/10^{13}) to entropy. -/
theorem integrated_entropy_retained_bounds (F : Barrier) :
    retainedRate F (fun _ r => boson r) ≤ integrated (fun i z => boson (occupation F i z)) ∧
    integrated (fun i z => boson (occupation F i z)) ≤
      retainedRate F (fun _ r => boson r) + ENNReal.ofReal (106 / 10^13) := by
  have h := retained_bounds F (fun _ r => boson r)
    (by norm_num : 0 ≤ (4 / 10^12 : ℝ)) (by norm_num : 0 ≤ (66 / 10^13 : ℝ))
    (UpperBands.entropy_lt F).le (integrated_entropy_finiteBand_bounds F)
  convert h using 2
  norm_num

/-- The real normalized power in the twelve retained rows. -/
def retainedAlpha (F : Barrier) : ℝ := (retainedRate F (fun z r => z * r)).toReal

/-- The real normalized entropy in the twelve retained rows. -/
def retainedSigma (F : Barrier) : ℝ := (retainedRate F (fun _ r => boson r)).toReal

private theorem real_retained_bounds {b x : ℝ≥0∞} {e : ℝ} (he : 0 ≤ e) (hx : x < ⊤)
    (h : b ≤ x ∧ x ≤ b + ENNReal.ofReal e) :
    b.toReal ≤ x.toReal ∧ x.toReal ≤ b.toReal + e := by
  have hb : b ≠ ⊤ := (h.1.trans_lt hx).ne
  have hs : b + ENNReal.ofReal e ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hb, ENNReal.ofReal_ne_top⟩
  refine ⟨ENNReal.toReal_mono hx.ne h.1, ?_⟩
  simpa only [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he] using
    ENNReal.toReal_mono hs h.2

theorem alpha_retained_bounds (F : Barrier) :
    retainedAlpha F ≤ alpha F ∧ alpha F ≤ retainedAlpha F + 71 / 10^15 :=
  real_retained_bounds (by norm_num) (rates F).1.2 (integrated_power_retained_bounds F)

theorem sigma_retained_bounds (F : Barrier) :
    retainedSigma F ≤ sigmaRate F ∧ sigmaRate F ≤ retainedSigma F + 106 / 10^13 :=
  real_retained_bounds (by norm_num) (rates F).2.2 (integrated_entropy_retained_bounds F)

end QG.Scalar.Barriers
