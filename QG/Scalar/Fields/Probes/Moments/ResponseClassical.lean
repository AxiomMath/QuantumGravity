import QG.Scalar.Fields.Returns.Laws.ScaledHistory

/-! The classical small-signal response in the actual scaled histories. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow

private theorem label_toAmp_weight (c : Constants) (k : Space3) :
    (Real.sqrt (c.hbar * ‖k‖))⁻¹ ≤ (Real.sqrt c.hbar)⁻¹ * labelWeight 0 k := by
  rw [Real.sqrt_mul c.quantum.le, mul_inv, labelWeight, pow_zero, one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hk : k = 0
  · simp [hk, Real.zero_rpow (by norm_num : (-3 / 4 : ℝ) ≠ 0)]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (norm_nonneg k)]
  by_cases hk' : ‖k‖ ≤ 1
  · exact (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hk) hk' (by norm_num)).trans
      (le_add_of_nonneg_left zero_le_one)
  · exact (Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt (lt_of_not_ge hk')) (by norm_num)).trans
      (le_add_of_nonneg_right (by positivity))

private theorem label_toAmp_amplitude (c : Constants) (z : Label) :
    Amplitude (toAmp c (amplitude c.hbar z)) := by
  have hbase := amplitude_valid c.quantum z
  have hweighted := weighted_amplitude_valid 0 c.quantum z
  let w (k : Space3) := (Real.sqrt (c.hbar * ‖k‖))⁻¹
  have hw : Measurable w := by unfold w; fun_prop
  refine ⟨fun i => ((hweighted.1 i).norm.const_mul (Real.sqrt c.hbar)⁻¹).mono'
    (hw.aestronglyMeasurable.smul (hbase.1 i).aestronglyMeasurable) ?_, ?_⟩
  · filter_upwards with k
    simp only [toAmp, weightedAmp, weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (Real.sqrt (c.hbar * ‖k‖))⁻¹ by positivity),
      abs_of_nonneg (show 0 ≤ labelWeight 0 k by unfold labelWeight; positivity)]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (label_toAmp_weight c k) (norm_nonneg _)
  · filter_upwards [hbase.2] with k hk
    exact screen_smul (w k) hk

private theorem xWeight_order_zero (y : Amp) : xWeight 0 y = y := by
  funext k
  simp [xWeight, weightedAmp]

private theorem coordinates_order_zero_ae {y : Amp} (hy : X 0 y) (i : Component) :
    ⇑(coordinates 0 y i) =ᵐ[volume] fun k => y k i := by
  simpa only [coordinates, dite_eq_left (hy.1 i), xWeight_order_zero] using (hy.1 i).coeFn_toLp

private theorem coordinates_pair {y v : Amp} (hy : X 0 y) (hv : X 0 v) :
    (∑ i, ⟪coordinates 0 y i, coordinates 0 v i⟫_ℂ) = pairAmp y v := by
  let F (i : Component) (k : Space3) := ⟪coordinates 0 y i k, coordinates 0 v i k⟫_ℂ
  have hF (i : Component) : Integrable (F i) := L2.integrable_inner (coordinates 0 y i) (coordinates 0 v i)
  calc
    _ = ∑ i, ∫ k, F i k := Finset.sum_congr rfl fun i _ => L2.inner_def _ _
    _ = ∫ k, ∑ i, F i k := (integral_finsetSum Finset.univ fun i _ => hF i).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr (coordinates_order_zero_ae hy),
        ae_all_iff.mpr (coordinates_order_zero_ae hv)] with k hk hl
      exact Finset.sum_congr rfl fun i _ => by simp only [F, hk i, hl i, RCLike.inner_apply']

/-- The phase pairing for a fixed label, as a continuous real-linear functional on coordinates. -/
def ellPhase (c : Constants) (z : Label) : Phase →L[ℝ] ℝ :=
  let v := coordinates 0 (toAmp c (amplitude c.hbar z))
  (-2 : ℝ) • ∑ i : Component, Complex.imCLM ∘L
    ((innerSL ℂ (v i)).restrictScalars ℝ) ∘L ContinuousLinearMap.proj i

theorem ellPhase_coordinates (c : Constants) (z : Label) {y : Amp} (hy : X 0 y) :
    ellPhase c z (coordinates 0 y) = ell c (amplitude c.hbar z) y := by
  let v := toAmp c (amplitude c.hbar z)
  have hX : X 0 v := by simpa only [X, xWeight_order_zero, v] using label_toAmp_amplitude c z
  simp only [ellPhase, smul_apply, smul_eq_mul, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ell]
  change (-2 : ℝ) * (∑ i, Complex.imCLM ⟪coordinates 0 v i, coordinates 0 y i⟫_ℂ) =
    2 * (pairAmp y v).im
  rw [← map_sum Complex.imCLM, coordinates_pair hX hy, Complex.imCLM_apply, ← pair_conj v y, Complex.conj_im]
  ring

/-- A single label phase is smooth at scale zero for the exact scaled history. -/
theorem scaled_history_ell_contDiffAt {c : Constants} {C : Chart c}
    (e : Canonical.Evolution C) (d : History) (z : Label) :
    ContDiffAt ℝ ∞ (fun b => ell c (amplitude c.hbar z) (Canonical.follow e (scaled b d))) 0 := by
  obtain ⟨ε, hε, _, hfamily, _⟩ := scaled_history_smooth e d
  have hmem : Metric.ball (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ hε
  have h := (ellPhase c z).contDiff.contDiffAt.comp 0 ((hfamily.2 0).contDiffAt hmem)
  apply h.congr_of_eventuallyEq
  filter_upwards [hmem] with b hb
  exact (ellPhase_coordinates c z (hfamily.1 b hb 0)).symm

/-- The real phase summed by the canonical classical response. -/
def classicalResponsePhase {c : Constants} {x : Realized c} (e : Canonical.Background x)
    (s : TestsAtMarks) (b : ℝ) : ℝ :=
  (s.map fun a => ell c (amplitude c.hbar a.2) (Canonical.follow e (scaled b a.1))).sum

theorem classicalResponsePhase_contDiffAt {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (s : TestsAtMarks) : ContDiffAt ℝ ∞ (classicalResponsePhase e s) 0 := by
  induction s with
  | nil => exact contDiffAt_const
  | cons a s ih => exact (scaled_history_ell_contDiffAt e a.1 a.2).add ih

theorem classicalResponsePhase_zero {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (s : TestsAtMarks) : classicalResponsePhase e s 0 = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨_, _, _, _, hzero⟩ := scaled_history_smooth e a.1
    change ell c (amplitude c.hbar a.2) (Canonical.follow e (scaled 0 a.1)) + classicalResponsePhase e s 0 = _
    rw [ih, add_zero, ell, realFrame_pair_congr hzero EventuallyEq.rfl]
    simp [pairAmp]

/-- The classical response is twice differentiable at zero for every finite test list. -/
theorem classicalResponse_contDiffAt {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (s : TestsAtMarks) : ContDiffAt ℝ 2 (Canonical.classicalResponse e s) 0 := by
  have hcis : ContDiff ℝ 2 cis := (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  exact hcis.contDiffAt.comp 0 ((classicalResponsePhase_contDiffAt e s).of_le (by simp))

/-- Each derivative of the response phase is the sum of the single-history derivatives. -/
theorem classicalResponsePhase_iteratedDeriv {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (s : TestsAtMarks) (m : ℕ) :
    iteratedDeriv m (classicalResponsePhase e s) 0 =
      (s.map fun a => iteratedDeriv m
        (fun b => ell c (amplitude c.hbar a.2) (Canonical.follow e (scaled b a.1))) 0).sum := by
  induction s with
  | nil => exact iteratedDeriv_const_zero
  | cons a s ih =>
    let F (b : ℝ) := ell c (amplitude c.hbar a.2) (Canonical.follow e (scaled b a.1))
    change iteratedDeriv m (fun b => F b + classicalResponsePhase e s b) 0 = iteratedDeriv m F 0 + _
    rw [iteratedDeriv_fun_add ((scaled_history_ell_contDiffAt e a.1 a.2).of_le (by simp))
      ((classicalResponsePhase_contDiffAt e s).of_le (by simp)), ih]
    rfl

private theorem cis_comp_hasDerivAt {f : ℝ → ℝ} {a t : ℝ} (hf : HasDerivAt f a t) :
    HasDerivAt (fun b => cis (f b)) (cis (f t) * (Complex.I * (a : ℂ))) t :=
  (hf.ofReal_comp.const_mul Complex.I).cexp

private theorem cis_comp_second {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hzero : f 0 = 0) :
    deriv (deriv (fun b => cis (f b))) 0 =
      Complex.I * (↑(deriv (deriv f) 0) : ℂ) - (↑(deriv f 0) : ℂ) ^ 2 := by
  have hev : deriv (fun b => cis (f b)) =ᶠ[𝓝 (0 : ℝ)]
      fun b => cis (f b) * (Complex.I * (↑(deriv f b) : ℂ)) := by
    filter_upwards [hf.eventually (by simp)] with b hb
    exact (cis_comp_hasDerivAt (hb.differentiableAt (by norm_num)).hasDerivAt).deriv
  have h₁ : DifferentiableAt ℝ f 0 := hf.differentiableAt (by norm_num)
  have h₂ : DifferentiableAt ℝ (deriv f) 0 :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hp := ((cis_comp_hasDerivAt h₁.hasDerivAt).mul
    (h₂.hasDerivAt.ofReal_comp.const_mul Complex.I)).deriv
  change deriv (fun b => cis (f b) * (Complex.I * (↑(deriv f b) : ℂ))) 0 = _ at hp
  rw [hev.deriv_eq, hp, hzero, show cis 0 = 1 by simp [cis]]
  simp only [one_mul]
  linear_combination ((↑(deriv f 0) : ℂ) ^ 2) * Complex.I_mul_I

/-- The quadratic classical response coefficient is the second phase derivative minus the
    squared first phase derivative, with the corresponding complex factors. -/
theorem classicalResponse_quadratic_coefficient {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (s : TestsAtMarks) :
    iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2 =
      (Complex.I * (↑(iteratedDeriv 2 (classicalResponsePhase e s) 0) : ℂ) -
        (↑(deriv (classicalResponsePhase e s) 0) : ℂ) ^ 2) / 2 := by
  change iteratedDeriv 2 (fun b => cis (classicalResponsePhase e s b)) 0 / 2 = _
  simp only [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  rw [cis_comp_second ((classicalResponsePhase_contDiffAt e s).of_le (by simp)) (classicalResponsePhase_zero e s)]

end QG.Scalar.Fields
