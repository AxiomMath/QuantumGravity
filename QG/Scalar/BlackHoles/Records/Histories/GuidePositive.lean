import QG.Scalar.BlackHoles.Records.Histories.Smoothing

/-! A nonnegative unit guide and strict positivity of its window normalization. -/

noncomputable section

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven MeasureTheory

private def guideBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private theorem guideBump_at_zero : guideBump 0 = 1 :=
  guideBump.one_of_mem_closedBall (Metric.mem_closedBall_self guideBump.rIn_pos.le)

private theorem guideBump_square_integral_pos : 0 < ∫ u, guideBump u ^ 2 := by
  have hc : Continuous (fun u => guideBump u ^ 2) := guideBump.continuous.pow 2
  have hs : HasCompactSupport (fun u => guideBump u ^ 2) := by
    refine IsCompact.of_isClosed_subset guideBump.hasCompactSupport isClosed_closure
      (closure_mono ?_)
    intro u hu
    change guideBump u ≠ 0
    intro hz
    exact hu (by simp [hz])
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hs (fun u => sq_nonneg _) (x := 0)
    (by simp [guideBump_at_zero])

/-- Normalize a fixed even bump in L². -/
def nonnegativeGuide (u : ℝ) : ℝ :=
  guideBump u / Real.sqrt (∫ v, guideBump v ^ 2)

theorem nonnegativeGuide_spec :
    unitBump nonnegativeGuide ∧ (∀ u, 0 ≤ nonnegativeGuide u) ∧ 0 < nonnegativeGuide 0 := by
  refine ⟨⟨fun n => guideBump.contDiff.div_const _, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u
    simp only [nonnegativeGuide, guideBump.neg]
  · simp only [nonnegativeGuide, div_pow, integral_div,
      Real.sq_sqrt guideBump_square_integral_pos.le, div_self guideBump_square_integral_pos.ne']
  · have hsupport : tsupport nonnegativeGuide ⊆ tsupport guideBump := by
      apply closure_mono
      intro u hu
      by_contra h
      apply hu
      change guideBump u / Real.sqrt (∫ v, guideBump v ^ 2) = 0
      rw [show guideBump u = 0 from not_ne_iff.mp h, zero_div]
    intro u hu
    have hclosed := hsupport hu
    rw [guideBump.tsupport_eq] at hclosed
    have hu' : u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      simpa [guideBump, Real.closedBall_eq_Icc] using hclosed
    exact ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
  · exact fun u => div_nonneg guideBump.nonneg (Real.sqrt_nonneg _)
  · rw [nonnegativeGuide, guideBump_at_zero]
    exact div_pos zero_lt_one (Real.sqrt_pos.2 guideBump_square_integral_pos)

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀}
variable {L : Route t}

private theorem schedule_price_pos (l : t.Port) (hR : 0 < R) : 0 < price t l := by
  have hfreq : 1 ≤ t.freq l := (t.whole.1 (Set.mem_univ (t.index l))).2.1
  have hfreq' : (0 : ℝ) < (t.freq l : ℝ) := by exact_mod_cast (show 0 < t.freq l by omega)
  exact mul_pos hfreq' (div_pos d.positive.2.1 hR)

private theorem guideKernel_zero_pos (l : t.Port) (hR : 0 < R)
    (hg_nonneg : ∀ u, 0 ≤ L.g u) (hg_zero : 0 < L.g 0) : 0 < guideKernel L l 0 := by
  let W := guideWidth d R
  let f : ℝ → ℝ := fun p =>
    Real.sqrt (p / price t l) * Real.sqrt W * L.g (W * (p - price t l))
  have hW : 0 < W := Real.rpow_pos_of_pos hR _
  have hprice := schedule_price_pos l hR
  have hg : Continuous L.g := (L.guide.1 0).continuous
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hcompact : HasCompactSupport f :=
    guide_support (L := L) (q := price t l) hW (fun p hz => by simp [f,hz])
  have hf_nonneg (p : ℝ) : 0 ≤ f p :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (hg_nonneg _)
  have hf_price : 0 < f (price t l) := by
    simpa [f, hprice.ne'] using mul_pos (Real.sqrt_pos.2 hW) hg_zero
  have hmass : 0 < ∫ p, f p :=
    hf.integral_pos_of_hasCompactSupport_nonneg_nonzero hcompact hf_nonneg hf_price.ne'
  have hscale : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.2 (mul_pos (by norm_num) Real.pi_pos)
  let fc : Wave := fun p =>
    ((Real.sqrt (p / price t l) * Real.sqrt W * L.g (W * (p - price t l))) : ℂ)
  have hcast : fc = fun p => (f p : ℂ) := by
    funext p
    simp only [fc, f, Complex.ofReal_mul]
  change 0 < ‖Bplus fc (-(0 : ℝ))‖ ^ 2
  rw [hcast]
  have hvalue : Bplus (fun p => (f p : ℂ)) (-(0 : ℝ)) =
      ((∫ p, f p) : ℂ) / (Real.sqrt (2 * Real.pi) : ℂ) := by
    simp only [Bplus, neg_zero, zero_mul, cis, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, integral_complex_ofReal]
  rw [hvalue]
  exact pow_pos (norm_pos_iff.mpr (div_ne_zero (by exact_mod_cast hmass.ne')
    (by exact_mod_cast hscale.ne'))) 2

/-- A nonnegative guide that is positive at its center has positive window mass. -/
theorem windowedGuide_integral_pos (a : Smooth L) (l : t.Port) (hR : 0 < R)
    (hg_nonneg : ∀ u, 0 ≤ L.g u) (hg_zero : 0 < L.g 0) :
    0 < ∫ s, windowedGuide a l s := by
  have hnonneg (v : ℝ) : 0 ≤ windowedGuide a l v :=
    mul_nonneg (sq_nonneg _) (a.edges.2.2.1 _).1
  have hplateau : a.χ 0 = 1 :=
    a.edges.2.2.2.1 0 ⟨by norm_num, by norm_num⟩
  have hzero : 0 < windowedGuide a l 0 := by
    simpa only [windowedGuide, zero_div, hplateau, mul_one] using
      guideKernel_zero_pos l hR hg_nonneg hg_zero
  exact integral_pos_of_integrable_nonneg_nonzero (windowedGuide_continuous a l hR)
    (windowedGuide_integrable a l hR) hnonneg hzero.ne'

end QG.Scalar.Records
