import QG.Scalar.BlackHoles.Records.Histories.ThermalProduction
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Deterministic transport of the coupled mass and surprisal fluctuations. -/

noncomputable section

open Filter Set
open scoped Classical Matrix Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

private theorem nThermal_contDiffOn_one (d : Mesh) (F : Barrier) (i : ModeIndex) (j : ℕ) :
    ContDiffOn ℝ 1 (fun x => nThermal d F x i j) (Ioi 0) := by
  let k := ((j : ℝ) + 1) * d.δ
  have hδ := d.positive.2.1
  have hrate := d.positive.2.2.2.2.2.1
  have hk : 0 < k := by dsimp only [k]; positivity
  have hnum : ContDiffOn ℝ 1 (fun x => Γ F i.type i.degree (x * k)) (Ioi 0) :=
    (QG.Scalar.Barriers.gamma_smooth F i.high 1).comp (by fun_prop)
      (fun x hx => mul_pos hx hk)
  have hden : ContDiffOn ℝ 1 (fun x : ℝ => Real.exp (2 * d.rate * x * k) - 1) (Ioi 0) := by
    fun_prop
  exact hnum.div hden (fun x hx => (sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (mul_pos (mul_pos (mul_pos (by norm_num) hrate) hx) hk))).ne')

private theorem boson_contDiffOn_one : ContDiffOn ℝ 1 boson (Ioi 0) := by
  have hlog : ContDiffOn ℝ 1 Real.log (Ioi 0) :=
    contDiffOn_id.log fun x hx => (show 0 < x from hx).ne'
  have hplus : ContDiffOn ℝ 1 (fun x : ℝ => 1 + x) (Ioi 0) := by fun_prop
  have hlogplus := hlog.comp hplus (fun x hx => show 0 < 1 + x by positivity [show 0 < x from hx])
  exact (hplus.mul hlogplus).sub (contDiffOn_id.mul hlog)

private theorem thermalSeries_differentiable_continuous_deriv {ι : Type*} (modes : Finset ι)
    (g : ι → ℕ → ℝ → ℝ) (τ : ℝ) {a b : ℝ} (ha : 0 < a)
    (hsmooth : ∀ i ∈ modes, ∀ j, ContDiffOn ℝ 1 (g i j) (Ioi 0))
    (hsum : ∀ i ∈ modes, ∀ x ∈ Ioo a b, Summable (fun j => g i j x))
    {L : ℕ → ℝ} (hL : Summable L) (hL₀ : ∀ j, 0 ≤ L j)
    (hlip : ∀ i ∈ modes, ∀ j, ∀ (x y : ℝ), x ∈ Ioo a b → y ∈ Ioo a b → ‖g i j x - g i j y‖ ≤ L j * ‖x - y‖) :
    DifferentiableOn ℝ (fun x => (∑ i ∈ modes, ∑' j, g i j x) / τ) (Ioo a b) ∧
      ContinuousOn (deriv (fun x => (∑ i ∈ modes, ∑' j, g i j x) / τ)) (Ioo a b) := by
  let S := Ioo a b
  have hS : IsOpen S := isOpen_Ioo
  have hsub : S ⊆ Ioi 0 := fun _ hx => ha.trans hx.1
  have hder (i : ι) (hi : i ∈ modes) (j : ℕ) (x : ℝ) (hx : x ∈ S) :
      HasDerivAt (g i j) (deriv (g i j) x) x :=
    (((hsmooth i hi j).differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds (hsub hx))).hasDerivAt
  have hbound (i : ι) (hi : i ∈ modes) (j : ℕ) (x : ℝ) (hx : x ∈ S) :
      ‖deriv (g i j) x‖ ≤ L j :=
    norm_deriv_le_of_lip' (hL₀ j) ((show ∀ᶠ y in 𝓝 x, y ∈ S from hS.mem_nhds hx).mono
      fun y hy => hlip i hi j y x hy hx)
  have hseries (i : ι) (hi : i ∈ modes) (x : ℝ) (hx : x ∈ S) :
      HasDerivAt (fun y => ∑' j, g i j y) (∑' j, deriv (g i j) x) x :=
    hasDerivAt_tsum_of_isPreconnected hL hS (convex_Ioo _ _).isPreconnected
      (hder i hi) (hbound i hi) hx (hsum i hi x hx) hx
  have hsumder (x : ℝ) (hx : x ∈ S) :
      HasDerivAt (fun y => (∑ i ∈ modes, ∑' j, g i j y) / τ)
        ((∑ i ∈ modes, ∑' j, deriv (g i j) x) / τ) x :=
    (HasDerivAt.fun_sum (fun i hi => hseries i hi x hx)).div_const τ
  refine ⟨fun x hx => (hsumder x hx).differentiableAt.differentiableWithinAt, ?_⟩
  have hc (i : ι) (hi : i ∈ modes) : ContinuousOn (fun y => ∑' j, deriv (g i j) y) S :=
    continuousOn_tsum (fun j => ((hsmooth i hi j).continuousOn_deriv_of_isOpen
      isOpen_Ioi (by norm_num)).mono hsub) hL (hbound i hi)
  refine ((continuousOn_finsetSum modes hc).div_const τ).congr ?_
  exact fun x hx => (hsumder x hx).deriv

/-- The actual discrete thermal drift is continuously differentiable at every
positive normalized mass. Summable modal Lipschitz bounds justify termwise
differentiation of the full frequency series. -/
theorem thermalDrift_differentiableOn_continuousDeriv (d : Mesh) (F : Barrier) :
    DifferentiableOn ℝ (drift d F) (Ioi 0) ∧ ContinuousOn (deriv (drift d F)) (Ioi 0) := by
  have hlocal (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      DifferentiableAt ℝ (drift d F) x ∧ ContinuousAt (deriv (drift d F)) x := by
    let a := x / 2
    let b := x + 1
    have ha : 0 < a := half_pos hx
    have hxS : x ∈ Ioo a b := ⟨half_lt_self hx, lt_add_one x⟩
    let g (i : ModeIndex) (j : ℕ) (z : ℝ) := ((j : ℝ) + 1) * d.δ * nThermal d F z i j
    obtain ⟨L, hL, hL₀, hLip⟩ := thermalSummand_lipschitz_envelope d F ha
    have hG (i : ModeIndex) (_ : i ∈ d.list) (j : ℕ) : ContDiffOn ℝ 1 (g i j) (Ioi 0) :=
      contDiffOn_const.mul (nThermal_contDiffOn_one d F i j)
    have hlip (i : ModeIndex) (hi : i ∈ d.list) (j : ℕ) (y z : ℝ)
        (hy : y ∈ Ioo a b) (hz : z ∈ Ioo a b) : ‖g i j y - g i j z‖ ≤ L j * ‖y - z‖ := by
      have h := hLip i hi j hy.1.le hz.1.le
      have he (w : ℝ) : -(d.δ * ((j : ℝ) + 1)) * nThermal d F w i j = -g i j w := by
        dsimp only [g]
        ring
      rw [he y, he z, neg_sub_neg, abs_sub_comm] at h
      simpa only [Real.norm_eq_abs] using h
    obtain ⟨hd, hc⟩ := thermalSeries_differentiable_continuous_deriv d.list g (τ₀ d) ha
      hG (fun i _ y hy => drift_summable d F (ha.trans hy.1) i) hL hL₀ hlip
    exact ⟨hd.differentiableAt (isOpen_Ioo.mem_nhds hxS), hc.continuousAt (isOpen_Ioo.mem_nhds hxS)⟩
  exact ⟨fun x hx => (hlocal x hx).1.differentiableWithinAt, fun x hx => (hlocal x hx).2.continuousWithinAt⟩

/-- The actual discrete thermal production rate is continuously differentiable
at every positive normalized mass. -/
theorem thermalProduction_differentiableOn_continuousDeriv (d : Mesh) (F : Barrier) :
    DifferentiableOn ℝ (production d F) (Ioi 0) ∧ ContinuousOn (deriv (production d F)) (Ioi 0) := by
  have hlocal (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      DifferentiableAt ℝ (production d F) x ∧ ContinuousAt (deriv (production d F)) x := by
    let a := x / 2
    let b := x + 1
    have ha : 0 < a := half_pos hx
    have hxS : x ∈ Ioo a b := ⟨half_lt_self hx, lt_add_one x⟩
    have hab := hxS.1.trans hxS.2
    let g (i : ModeIndex) (j : ℕ) (z : ℝ) := boson (nThermal d F z i j)
    obtain ⟨L, hL, hL₀, hLip⟩ := thermalProduction_lipschitz_envelope d F ha hab.le
    have hG (i : ModeIndex) (_ : i ∈ d.list) (j : ℕ) : ContDiffOn ℝ 1 (g i j) (Ioi 0) :=
      boson_contDiffOn_one.comp (nThermal_contDiffOn_one d F i j) (fun z hz => nThermal_pos d F hz i j)
    have hlip (i : ModeIndex) (hi : i ∈ d.list) (j : ℕ) (y z : ℝ)
        (hy : y ∈ Ioo a b) (hz : z ∈ Ioo a b) : ‖g i j y - g i j z‖ ≤ L j * ‖y - z‖ := by
      simpa only [g, Real.norm_eq_abs] using hLip i hi j ⟨hy.1.le, hy.2.le⟩ ⟨hz.1.le, hz.2.le⟩
    obtain ⟨hd, hc⟩ := thermalSeries_differentiable_continuous_deriv d.list g (τ₀ d) ha
      hG (fun i _ y hy => production_summable d F (ha.trans hy.1) i) hL hL₀ hlip
    exact ⟨hd.differentiableAt (isOpen_Ioo.mem_nhds hxS), hc.continuousAt (isOpen_Ioo.mem_nhds hxS)⟩
  exact ⟨fun x hx => (hlocal x hx).1.differentiableWithinAt, fun x hx => (hlocal x hx).2.continuousWithinAt⟩


/-- The Jacobian of the thermal drift and production vector in the mass and
surprisal coordinates. -/
def thermalNoiseJacobian (d : Mesh) (F : Barrier) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-deriv (drift d F) x, 0; deriv (production d F) x, 0]

/-- The explicit fundamental solution along the actual schedule flow. -/
def thermalNoiseTransport {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ}
    (t : Schedule F d R s₀) (y v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![drift d F (t.flow y) / drift d F (t.flow v), 0;
     (production d F (t.flow v) - production d F (t.flow y)) / drift d F (t.flow v), 1]

/-- The linearized row for the produced surprisal minus the remaining capacity. -/
def thermalNoiseScoreRow {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ}
    (t : Schedule F d R s₀) (y : ℝ) : Fin 2 → ℝ :=
  ![-2 * d.rate * t.flow y, 1]

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

private theorem thermalFlow_pos {y : ℝ} (hy : y ∈ Icc 120 t.endDate) : 0 < t.flow y :=
  d.positive.2.2.2.1.1.trans_le (t.solution.2.2.2 y hy).1

/-- The fundamental solution is the identity at its initial time. -/
theorem thermalNoiseTransport_self {v : ℝ} (hv : v ∈ Icc 120 t.endDate) :
    thermalNoiseTransport t v v = 1 := by
  have h := (drift_pos d F (thermalFlow_pos t hv)).ne'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [thermalNoiseTransport, h]

/-- The exact transport composes at every intermediate live time. -/
theorem thermalNoiseTransport_mul {y z v : ℝ} (hz : z ∈ Icc 120 t.endDate)
    (hv : v ∈ Icc 120 t.endDate) :
    thermalNoiseTransport t y z * thermalNoiseTransport t z v = thermalNoiseTransport t y v := by
  have hz₀ := (drift_pos d F (thermalFlow_pos t hz)).ne'
  have hv₀ := (drift_pos d F (thermalFlow_pos t hv)).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [thermalNoiseTransport, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [hz₀, hv₀]
  ring

private theorem thermalFlow_drift_deriv {y : ℝ} (hy : y ∈ Icc 120 t.endDate) :
    HasDerivWithinAt (fun z => drift d F (t.flow z))
      (deriv (drift d F) (t.flow y) * -drift d F (t.flow y)) (Icc 120 t.endDate) y := by
  have hdiff := (thermalDrift_differentiableOn_continuousDeriv d F).1.differentiableAt
    (isOpen_Ioi.mem_nhds (thermalFlow_pos t hy))
  exact hdiff.hasDerivAt.comp_hasDerivWithinAt y (t.solution.2.2.2 y hy).2

private theorem thermalFlow_production_deriv {y : ℝ} (hy : y ∈ Icc 120 t.endDate) :
    HasDerivWithinAt (fun z => production d F (t.flow z))
      (deriv (production d F) (t.flow y) * -drift d F (t.flow y)) (Icc 120 t.endDate) y := by
  have hdiff := (thermalProduction_differentiableOn_continuousDeriv d F).1.differentiableAt
    (isOpen_Ioi.mem_nhds (thermalFlow_pos t hy))
  exact hdiff.hasDerivAt.comp_hasDerivWithinAt y (t.solution.2.2.2 y hy).2

/-- The explicit matrix solves the variational equation along the schedule,
including the one-sided derivatives at live interval endpoints. -/
theorem thermalNoiseTransport_hasDerivWithinAt {y v : ℝ}
    (hy : y ∈ Icc 120 t.endDate) (i j : Fin 2) :
    HasDerivWithinAt (fun z => thermalNoiseTransport t z v i j)
      ((thermalNoiseJacobian d F (t.flow y) * thermalNoiseTransport t y v) i j)
      (Icc 120 t.endDate) y := by
  have hF := (thermalFlow_drift_deriv t hy).div_const (drift d F (t.flow v))
  have hA := ((thermalFlow_production_deriv t hy).const_sub
    (production d F (t.flow v))).div_const (drift d F (t.flow v))
  fin_cases i <;> fin_cases j <;>
    simp [thermalNoiseTransport, thermalNoiseJacobian, Matrix.mul_apply, Fin.sum_univ_two]
  · exact hF.congr_deriv (by ring)
  · exact hasDerivWithinAt_const _ _ _
  · exact hA.congr_deriv (by ring)
  · exact hasDerivWithinAt_const _ _ _

/-- Variation of constants for a sequence of actual live sampling dates. An
arbitrary additive residual can be included with the innovation at each step. -/
theorem thermalNoiseTransport_recurrence (date : ℕ → ℝ) (z b : ℕ → Fin 2 → ℝ) (n : ℕ)
    (hlive : ∀ k ≤ n, date k ∈ Icc 120 t.endDate)
    (hstep : ∀ k < n, z (k + 1) =
      thermalNoiseTransport t (date (k + 1)) (date k) *ᵥ z k + b k) :
    z n = thermalNoiseTransport t (date n) (date 0) *ᵥ z 0 +
      ∑ k ∈ Finset.range n, thermalNoiseTransport t (date n) (date (k + 1)) *ᵥ b k := by
  induction n with
  | zero =>
      rw [thermalNoiseTransport_self t (hlive 0 le_rfl), Matrix.one_mulVec, Finset.range_zero,
        Finset.sum_empty, add_zero]
  | succ n ih =>
      have hn : date n ∈ Icc 120 t.endDate := hlive n (Nat.le_succ _)
      have hstart : date 0 ∈ Icc 120 t.endDate := hlive 0 (Nat.zero_le _)
      have hprev := ih (fun k hk => hlive k (hk.trans (Nat.le_succ _)))
        (fun k hk => hstep k (hk.trans (Nat.lt_succ_self _)))
      rw [hstep n (Nat.lt_succ_self _), hprev, Matrix.mulVec_add, Matrix.mulVec_sum,
        Matrix.mulVec_mulVec, thermalNoiseTransport_mul t hn hstart, Finset.sum_range_succ,
        thermalNoiseTransport_self t (hlive (n + 1) le_rfl), Matrix.one_mulVec, add_assoc]
      congr 2
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Matrix.mulVec_mulVec, thermalNoiseTransport_mul t hn
        (hlive (k + 1) (Nat.succ_le_succ (Finset.mem_range.mp hk).le))]


private theorem thermalNoise_rateBounds (d : Mesh) (F : Barrier) {a b : ℝ} (ha : 0 < a) :
    ∃ f₀ f₁ g₁ : ℝ, 0 < f₀ ∧ 0 ≤ f₁ ∧ 0 ≤ g₁ ∧
      ∀ x ∈ Icc a b, f₀ ≤ drift d F x ∧ ‖drift d F x‖ ≤ f₁ ∧ ‖production d F x‖ ≤ g₁ := by
  have hsub : Icc a b ⊆ Ioi 0 := fun _ hx => ha.trans_le hx.1
  have hF := (drift_continuousOn d F).mono hsub
  have hA := (production_continuousOn d F).mono hsub
  obtain ⟨f₀, hf₀, hl⟩ := isCompact_Icc.exists_forall_le' hF (fun x hx => drift_pos d F (hsub hx))
  obtain ⟨f₁, hf₁⟩ := isCompact_Icc.bddAbove_image hF.norm
  obtain ⟨g₁, hg₁⟩ := isCompact_Icc.bddAbove_image hA.norm
  refine ⟨f₀, max 0 f₁, max 0 g₁, hf₀, le_max_left _ _, le_max_left _ _, ?_⟩
  exact fun x hx => ⟨hl x hx, (hf₁ (mem_image_of_mem _ hx)).trans (le_max_right _ _),
    (hg₁ (mem_image_of_mem _ hx)).trans (le_max_right _ _)⟩

/-- On a compact positive mass band the fundamental solution has a uniform
operator bound for the coordinate supremum norm. The constant depends on the
mesh, the barrier, and the band. -/
theorem thermalNoiseTransport_mulVec_bound (d : Mesh) (F : Barrier) {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀) {y v : ℝ},
      t.flow y ∈ Icc a b → t.flow v ∈ Icc a b →
      ∀ z : Fin 2 → ℝ, ‖thermalNoiseTransport t y v *ᵥ z‖ ≤ C * ‖z‖ := by
  obtain ⟨f₀, f₁, g₁, hf₀, hf₁, hg₁, hbound⟩ := thermalNoise_rateBounds d F (b := b) ha
  let C := 1 + (f₁ + 2 * g₁) / f₀
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, hC, ?_⟩
  intro R s₀ t y v hy hv z
  obtain ⟨_, hyF, hyA⟩ := hbound (t.flow y) hy
  obtain ⟨hvF₀, _, hvA⟩ := hbound (t.flow v) hv
  have hvF : 0 < drift d F (t.flow v) := hf₀.trans_le hvF₀
  have hcoef₀ : ‖drift d F (t.flow y) / drift d F (t.flow v)‖ ≤ f₁ / f₀ := by
    rw [norm_div, Real.norm_of_nonneg hvF.le]
    exact div_le_div₀ hf₁ hyF hf₀ hvF₀
  have hcoef₁ : ‖(production d F (t.flow v) - production d F (t.flow y)) /
      drift d F (t.flow v)‖ ≤ (2 * g₁) / f₀ := by
    rw [norm_div, Real.norm_of_nonneg hvF.le]
    have hn := (norm_sub_le _ _).trans (add_le_add hvA hyA)
    exact div_le_div₀ (by positivity) (hn.trans_eq (by ring)) hf₀ hvF₀
  have hC₀ : f₁ / f₀ ≤ C := by
    dsimp only [C]
    rw [add_div]
    linarith [div_nonneg (show 0 ≤ 2 * g₁ by positivity) hf₀.le]
  have hC₁ : (2 * g₁) / f₀ + 1 ≤ C := by
    dsimp only [C]
    rw [add_div]
    linarith [div_nonneg hf₁ hf₀.le]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans hC) (norm_nonneg _))).mpr
  intro i
  fin_cases i <;> simp [thermalNoiseTransport, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simpa only [Real.norm_eq_abs, abs_div] using
      mul_le_mul (hcoef₀.trans hC₀) (norm_le_pi_norm z 0) (norm_nonneg _) (zero_le_one.trans hC)
  · change ‖(production d F (t.flow v) - production d F (t.flow y)) /
      drift d F (t.flow v) * z 0 + z 1‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    calc
      _ ≤ ((2 * g₁) / f₀) * ‖z‖ + ‖z‖ := add_le_add
        (mul_le_mul hcoef₁ (norm_le_pi_norm z 0) (norm_nonneg _) (by positivity))
        (norm_le_pi_norm z 1)
      _ = ((2 * g₁) / f₀ + 1) * ‖z‖ := by ring
      _ ≤ C * ‖z‖ := mul_le_mul_of_nonneg_right hC₁ (norm_nonneg _)

/-- A quantitative bound for the propagated effect of the initial error and
of all additive residuals along live sampling dates. -/
theorem thermalNoiseTransport_recurrence_bound (d : Mesh) (F : Barrier) {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)
      (date : ℕ → ℝ) (z e : ℕ → Fin 2 → ℝ) (n : ℕ),
      (∀ k ≤ n, date k ∈ Icc 120 t.endDate ∧ t.flow (date k) ∈ Icc a b) →
      (∀ k < n, z (k + 1) = thermalNoiseTransport t (date (k + 1)) (date k) *ᵥ z k + e k) →
      ‖z n‖ ≤ C * (‖z 0‖ + ∑ k ∈ Finset.range n, ‖e k‖) := by
  obtain ⟨C, hC, hbound⟩ := thermalNoiseTransport_mulVec_bound d F (b := b) ha
  refine ⟨C, hC, ?_⟩
  intro R s₀ t date z e n hlive hstep
  have hn : t.flow (date n) ∈ Icc a b := (hlive n le_rfl).2
  have hstart : t.flow (date 0) ∈ Icc a b := (hlive 0 (Nat.zero_le _)).2
  rw [thermalNoiseTransport_recurrence t date z e n (fun k hk => (hlive k hk).1) hstep]
  refine (norm_add_le _ _).trans ?_
  rw [mul_add, Finset.mul_sum]
  refine add_le_add (hbound t hn hstart _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_))
  exact hbound t hn (hlive (k + 1) (Finset.mem_range.mp hk)).2 _


/-- One linearized forward Euler step at mass x and scaled time step h. -/
def thermalNoiseEulerStep (d : Mesh) (F : Barrier) (x h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + h • thermalNoiseJacobian d F x

/-- The exact schedule transport agrees to first order with the linearized
Euler step uniformly across schedule segments in a compact positive mass band.
The error bound uses the coordinate supremum norm. -/
theorem thermalNoiseTransport_euler_consistency (d : Mesh) (F : Barrier) {a b : ℝ}
    (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ > 0, ∀ {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀) {v y : ℝ},
      v ≤ y → y - v < h₀ → Icc v y ⊆ Icc 120 t.endDate →
      MapsTo t.flow (Icc v y) (Icc a b) →
      ∀ z : Fin 2 → ℝ,
        ‖(thermalNoiseTransport t y v - thermalNoiseEulerStep d F (t.flow v) (y - v)) *ᵥ z‖ ≤
          ε * (y - v) * ‖z‖ := by
  obtain ⟨f₀, f₁, _, hf₀, hf₁, _, hbound⟩ := thermalNoise_rateBounds d F (b := b) ha
  let F₁ (x : ℝ) := deriv (drift d F) x * -drift d F x
  let P₁ (x : ℝ) := deriv (production d F) x * -drift d F x
  have hsub : Icc a b ⊆ Ioi 0 := fun _ hx => ha.trans_le hx.1
  have hF : ContinuousOn F₁ (Icc a b) :=
    (((thermalDrift_differentiableOn_continuousDeriv d F).2).mono hsub).mul
      (((drift_continuousOn d F).mono hsub).neg)
  have hP : ContinuousOn P₁ (Icc a b) :=
    (((thermalProduction_differentiableOn_continuousDeriv d F).2).mono hsub).mul
      (((drift_continuousOn d F).mono hsub).neg)
  obtain ⟨δF, hδF, hModF⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hF) (ε * f₀) (mul_pos hε hf₀)
  obtain ⟨δP, hδP, hModP⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hP) (ε * f₀) (mul_pos hε hf₀)
  let h₀ := min δF δP / (1 + f₁)
  have hden : 0 < 1 + f₁ := by positivity
  have hh₀ : 0 < h₀ := div_pos (lt_min hδF hδP) hden
  refine ⟨h₀, hh₀, ?_⟩
  intro R s₀ t v y hvy hstep ht hmass z
  have hv : v ∈ Icc v y := ⟨le_rfl, hvy⟩
  have hy : y ∈ Icc v y := ⟨hvy, le_rfl⟩
  have hflow (w : ℝ) (hw : w ∈ Icc v y) :
      ‖t.flow w - t.flow v‖ < min δF δP := by
    have hL : ‖t.flow w - t.flow v‖ ≤ f₁ * ‖w - v‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs => ((t.solution.2.2.2 s (ht hs)).2).mono ht)
        (fun s hs => by rw [norm_neg]; exact (hbound _ (hmass hs)).2.1) (convex_Icc _ _) hv hw
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hw.1)] at hL
    refine hL.trans_lt ?_
    calc
      _ ≤ (1 + f₁) * (y - v) := mul_le_mul (le_add_of_nonneg_left zero_le_one)
        (sub_le_sub_right hw.2 _) (sub_nonneg.mpr hw.1) hden.le
      _ < (1 + f₁) * h₀ := mul_lt_mul_of_pos_left hstep hden
      _ = _ := mul_div_cancel₀ _ hden.ne'
  have hTaylor (g g' : ℝ → ℝ)
      (hder : ∀ w ∈ Icc v y, HasDerivWithinAt (fun s => g (t.flow s)) (g' (t.flow w))
        (Icc v y) w)
      (hclose : ∀ w ∈ Icc v y, ‖g' (t.flow w) - g' (t.flow v)‖ ≤ ε * f₀) :
      ‖g (t.flow y) - g (t.flow v) - (y - v) * g' (t.flow v)‖ ≤ ε * f₀ * (y - v) := by
    let G (s : ℝ) := g (t.flow s) - (s - v) * g' (t.flow v)
    have hG (s : ℝ) (hs : s ∈ Icc v y) : HasDerivWithinAt G
        (g' (t.flow s) - g' (t.flow v)) (Icc v y) s := by
      simpa only [G, one_mul, id_eq, Pi.sub_def] using (hder s hs).sub
        (((hasDerivWithinAt_id s (Icc v y)).sub_const v).mul_const (g' (t.flow v)))
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hG hclose (convex_Icc _ _) hv hy
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hvy)] at h
    convert h using 1
    dsimp only [G]
    ring_nf
  have hRemF := hTaylor (drift d F) F₁ (fun w hw => (thermalFlow_drift_deriv t (ht hw)).mono ht)
    (fun w hw => (hModF _ (hmass hw) _ (hmass hv)
      ((show dist (t.flow w) (t.flow v) < min δF δP by
        rw [dist_eq_norm]; exact hflow w hw).trans_le (min_le_left _ _))).le)
  have hRemP := hTaylor (production d F) P₁
    (fun w hw => (thermalFlow_production_deriv t (ht hw)).mono ht)
    (fun w hw => (hModP _ (hmass hw) _ (hmass hv)
      ((show dist (t.flow w) (t.flow v) < min δF δP by
        rw [dist_eq_norm]; exact hflow w hw).trans_le (min_le_right _ _))).le)
  let fv := drift d F (t.flow v)
  have hfv₀ : f₀ ≤ fv := (hbound _ (hmass hv)).1
  have hfv : 0 < fv := hf₀.trans_le hfv₀
  have hratio (u : ℝ) (hu : ‖u‖ ≤ ε * f₀ * (y - v)) : ‖u / fv‖ ≤ ε * (y - v) := by
    rw [norm_div, Real.norm_of_nonneg hfv.le]
    apply (div_le_iff₀ hfv).mpr
    refine hu.trans ?_
    calc
      _ = (ε * (y - v)) * f₀ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfv₀ (mul_nonneg hε.le (sub_nonneg.mpr hvy))
  let e₀ := drift d F (t.flow y) / fv - (1 + (y - v) * -deriv (drift d F) (t.flow v))
  let e₁ := (production d F (t.flow v) - production d F (t.flow y)) / fv -
    (y - v) * deriv (production d F) (t.flow v)
  have he₀ : ‖e₀‖ ≤ ε * (y - v) := by
    rw [show e₀ = (drift d F (t.flow y) - fv - (y - v) * F₁ (t.flow v)) / fv by
      dsimp only [e₀, F₁]; field_simp [hfv.ne']; ring]
    exact hratio _ hRemF
  have he₁ : ‖e₁‖ ≤ ε * (y - v) := by
    rw [show e₁ = -((production d F (t.flow y) - production d F (t.flow v) -
      (y - v) * P₁ (t.flow v)) / fv) by
      dsimp only [e₁, P₁]; field_simp [hfv.ne']; ring, norm_neg]
    exact hratio _ hRemP
  have hnonneg : 0 ≤ ε * (y - v) := mul_nonneg hε.le (sub_nonneg.mpr hvy)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hnonneg (norm_nonneg _))).mpr
  intro i
  fin_cases i
  · have he : ((thermalNoiseTransport t y v -
        thermalNoiseEulerStep d F (t.flow v) (y - v)) *ᵥ z) 0 = e₀ * z 0 := by
        simp [thermalNoiseTransport, thermalNoiseEulerStep, thermalNoiseJacobian, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, e₀, fv]
    change ‖((thermalNoiseTransport t y v - thermalNoiseEulerStep d F (t.flow v) (y - v)) *ᵥ z) 0‖ ≤ _
    rw [he, norm_mul]
    exact mul_le_mul he₀ (norm_le_pi_norm z 0) (norm_nonneg _) hnonneg
  · have he : ((thermalNoiseTransport t y v -
        thermalNoiseEulerStep d F (t.flow v) (y - v)) *ᵥ z) 1 = e₁ * z 0 := by
        simp [thermalNoiseTransport, thermalNoiseEulerStep, thermalNoiseJacobian, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, e₁, fv]
    change ‖((thermalNoiseTransport t y v - thermalNoiseEulerStep d F (t.flow v) (y - v)) *ᵥ z) 1‖ ≤ _
    rw [he, norm_mul]
    exact mul_le_mul he₁ (norm_le_pi_norm z 0) (norm_nonneg _) hnonneg


/-- The linearized Euler product converges in coordinate-sup operator norm to
the explicit fundamental solution. The step threshold is uniform over all
schedules and sampling windows in the given compact mass band with bounded
scaled duration. -/
theorem thermalNoiseEuler_product_uniform (d : Mesh) (F : Barrier) {a b H : ℝ}
    (ha : 0 < a) (hH : 0 ≤ H) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ > 0, ∀ {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)
      (v h : ℝ) (n : ℕ), 0 ≤ h → h < h₀ → (n : ℝ) * h ≤ H →
      Icc v (v + (n : ℝ) * h) ⊆ Icc 120 t.endDate →
      MapsTo t.flow (Icc v (v + (n : ℝ) * h)) (Icc a b) →
      ∀ z : ℕ → Fin 2 → ℝ,
      (∀ k < n, z (k + 1) = thermalNoiseEulerStep d F (t.flow (v + (k : ℝ) * h)) h *ᵥ z k) →
      ‖z n - thermalNoiseTransport t (v + (n : ℝ) * h) v *ᵥ z 0‖ ≤ ε * ‖z 0‖ := by
  obtain ⟨C, hC, hrec⟩ := thermalNoiseTransport_recurrence_bound d F (b := b) ha
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  let η := min ε 1 / (2 * C * C * (1 + H))
  have hηden : 0 < 2 * C * C * (1 + H) := by positivity
  have hη : 0 < η := div_pos (lt_min hε zero_lt_one) hηden
  have hηeq : 2 * C * C * η * (1 + H) = min ε 1 := by
    calc
      _ = (2 * C * C * (1 + H)) * η := by ring
      _ = _ := mul_div_cancel₀ _ hηden.ne'
  have hηsmall : 2 * C * C * η * H ≤ min ε 1 := by
    rw [← hηeq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hstab : C * (η * H) ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right hC (show 0 ≤ C * η * H by positivity)
    nlinarith only [h, hηsmall.trans (min_le_right ε 1)]
  obtain ⟨h₀, hh₀, hlocal⟩ := thermalNoiseTransport_euler_consistency d F (b := b) ha hη
  refine ⟨h₀, hh₀, ?_⟩
  intro R s₀ t v h n hh hhsmall hnH hLive hMass z hz
  let date (k : ℕ) := v + (k : ℝ) * h
  have hdate (k : ℕ) (hk : k ≤ n) : date k ∈ Icc v (date n) :=
    ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh),
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh)⟩
  have hdate0 : date 0 = v := by simp [date]
  have hsdate (k : ℕ) : date (k + 1) = date k + h := by simp only [date, Nat.cast_add, Nat.cast_one]; ring
  let G (m k : ℕ) := thermalNoiseTransport t (date m) (date k)
  let E (k : ℕ) := thermalNoiseEulerStep d F (t.flow (date k)) h
  let e (k : ℕ) := (E k - G (k + 1) k) *ᵥ z k
  have hdiff (k : ℕ) (hk : k < n) : ‖e k‖ ≤ η * h * ‖z k‖ := by
    have hseg : Icc (date k) (date (k + 1)) ⊆ Icc v (date n) := by
      intro y hy
      exact ⟨(hdate k hk.le).1.trans hy.1, hy.2.trans (hdate (k + 1) hk).2⟩
    have hle : date k ≤ date (k + 1) := by rw [hsdate]; exact le_add_of_nonneg_right hh
    have hstep : date (k + 1) - date k = h := by rw [hsdate, add_sub_cancel_left]
    have hsmall : date (k + 1) - date k < h₀ := hstep ▸ hhsmall
    have hloc := hlocal t hle hsmall (hseg.trans hLive) (fun _ hw => hMass (hseg hw)) (z k)
    rw [hstep] at hloc
    simpa only [e, E, G, Matrix.sub_mulVec, norm_sub_rev] using hloc
  have hExact (k : ℕ) (hk : k < n) : z (k + 1) = G (k + 1) k *ᵥ z k + e k := by
    rw [hz k hk]
    change E k *ᵥ z k = _
    dsimp only [e]
    rw [Matrix.sub_mulVec]
    abel
  have hbound (m : ℕ) (hm : m ≤ n) :
      ‖z m‖ ≤ C * (‖z 0‖ + ∑ k ∈ Finset.range m, ‖e k‖) :=
    hrec t date z e m (fun k hk => ⟨hLive (hdate k (hk.trans hm)), hMass (hdate k (hk.trans hm))⟩)
      (fun k hk => hExact k (hk.trans_le hm))
  obtain ⟨m, hm, hmax⟩ := (Finset.range (n + 1)).exists_max_image
    (fun k => ‖z k‖) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  have hmN : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  let M := ‖z m‖
  have hM : 0 ≤ M := norm_nonneg _
  have hErrSum (k : ℕ) (hk : k ≤ n) : (∑ l ∈ Finset.range k, ‖e l‖) ≤ η * H * M := by
    have hkH : (k : ℝ) * h ≤ H := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh).trans hnH
    calc
      _ ≤ ∑ _ ∈ Finset.range k, η * h * M := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hlN := (Finset.mem_range.mp hl).trans_le hk
        exact (hdiff l hlN).trans (mul_le_mul_of_nonneg_left
          (hmax l (Finset.mem_range.mpr (hlN.trans (Nat.lt_succ_self _)))) (by positivity))
      _ = η * ((k : ℝ) * h) * M := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkH hη.le) hM
  have hMbound : M ≤ 2 * C * ‖z 0‖ := by
    have h := (hbound m hmN).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hErrSum m hmN)) hCpos.le)
    have hsmall := mul_le_mul_of_nonneg_right hstab hM
    change M ≤ _ at h
    linarith only [h, hsmall]
  let Δ (k : ℕ) := z k - G k 0 *ᵥ z 0
  have hΔ₀ : Δ 0 = 0 := by
    simp only [Δ, G, thermalNoiseTransport_self t (hLive (hdate 0 (Nat.zero_le _))),
      Matrix.one_mulVec, sub_self]
  have hΔstep (k : ℕ) (hk : k < n) : Δ (k + 1) = G (k + 1) k *ᵥ Δ k + e k := by
    dsimp only [Δ]
    rw [hExact k hk, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    have hs := thermalNoiseTransport_mul t (y := date (k + 1)) (z := date k) (v := date 0)
      (hLive (hdate k hk.le)) (hLive (hdate 0 (Nat.zero_le _)))
    change G (k + 1) k * G k 0 = G (k + 1) 0 at hs
    rw [hs]
    abel
  have hΔ := hrec t date Δ e n (fun k hk => ⟨hLive (hdate k hk), hMass (hdate k hk)⟩) hΔstep
  rw [hΔ₀, norm_zero, zero_add] at hΔ
  change ‖z n - thermalNoiseTransport t (date n) v *ᵥ z 0‖ ≤ _
  rw [← hdate0]
  change ‖Δ n‖ ≤ _
  calc
    _ ≤ C * (∑ k ∈ Finset.range n, ‖e k‖) := hΔ
    _ ≤ C * (η * H * M) := mul_le_mul_of_nonneg_left (hErrSum n le_rfl) hCpos.le
    _ ≤ C * (η * H * (2 * C * ‖z 0‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMbound (by positivity)) hCpos.le
    _ = (2 * C * C * η * H) * ‖z 0‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hηsmall.trans (min_le_left ε 1)) (norm_nonneg _)

end QG.Scalar.Records
