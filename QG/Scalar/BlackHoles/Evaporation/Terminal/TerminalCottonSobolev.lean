import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalShellDerivatives
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCompactLabels
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! The Sobolev budget of the omitted real pre-Cotton potentials, on the
same spatial shell and distance window as the compact canonical label. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace LineDeriv SchwartzMap Topology
open QG.ScalarModel (Angle Axis Space3 Test TensorTest axis)
open QG.Boson.Labels (transformSchwartz transformSchwartz_lineDeriv)

namespace QG.Scalar.Evaporation.TerminalCottonSobolev

open TerminalCompactLabels (CauchyTests RapidBound potentialSobolevSq)
open TerminalShellDerivatives (momentumSymbol momentumSymbol_regular momentumSymbol_cartesian
  realPositionWave_axis_apply RapidSquaredTails squaredTails cartesian_sq_tails_rapid)
open TerminalShellAmplitude (omittedTest omittedTest_apply transformSchwartz_integral_sq)
open TerminalShellCut (shellCut shellCut_one shellCut_smooth omittedWave)
open TerminalOuterLocalization (positionWave outerRegion cartesianSymbol transportedSymbol direction)
open TerminalInnerLocalization (innerBall radialSymbol)
open TerminalRadialPacketTail (detectorInterval derivativeL1)
open TerminalRadialWindow (Taper)

open private tailDensity tailDensity_integral sq_le_tailDensity tailDensity_nonneg
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalShellDerivatives
open private innerBump outerBump from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalShellCut
open private potentialMass from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCompactLabels

/-- The corresponding Schwartz derivative in each coordinate direction in the word. -/
def coordDeriv {n : ℕ} (w : Fin n → Axis) (f : Test) : Test :=
  ∂^{axis ∘ w} f

private theorem coordDeriv_succ {n : ℕ} (w : Fin (n + 1) → Axis) (f : Test) :
    coordDeriv w f = ∂_{axis (w 0)} (coordDeriv (Fin.tail w) f) := by
  rw [coordDeriv, LineDeriv.iteratedLineDerivOp_succ_left]
  rfl

theorem coordDeriv_apply {n : ℕ} (w : Fin n → Axis) (f : Test) (x : Space3) :
    coordDeriv w f x = iteratedFDeriv ℝ n f x (axis ∘ w) :=
  SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv

/-- The actual physical symbol after one momentum insertion for each coordinate
derivative in the word. -/
def momentumWord : (n : ℕ) → (Fin n → Axis) → (Space3 → ℂ) → Space3 → ℂ
  | 0, _, A => A
  | n + 1, w, A => momentumSymbol (axis (w 0)) (momentumWord n (Fin.tail w) A)

theorem momentumWord_support {n : ℕ} (w : Fin n → Axis) (A : Space3 → ℂ) :
    tsupport (momentumWord n w A) ⊆ tsupport A := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    exact (tsupport_mul_subset_right (f := fun k : Space3 => Complex.I * (⟪axis (w 0), k⟫_ℝ : ℂ))
      (g := momentumWord n (Fin.tail w) A)).trans (ih (Fin.tail w))

theorem momentumWord_continuous {n : ℕ} (w : Fin n → Axis) {A : Space3 → ℂ} (hA : Continuous A) :
    Continuous (momentumWord n w A) := by
  induction n with
  | zero => exact hA
  | succ n ih =>
    change Continuous (momentumSymbol (axis (w 0)) (momentumWord n (Fin.tail w) A))
    unfold momentumSymbol
    exact (show Continuous (fun k : Space3 => Complex.I * (⟪axis (w 0), k⟫_ℝ : ℂ)) by
      fun_prop).mul (ih (Fin.tail w))

theorem momentumWord_regular {n : ℕ} (w : Fin n → Axis) {A : Space3 → ℂ}
    (hA : ContDiff ℝ ∞ A) (hAc : HasCompactSupport A) (hzero : (0 : Space3) ∉ tsupport A) :
    ContDiff ℝ ∞ (momentumWord n w A) ∧ HasCompactSupport (momentumWord n w A) ∧
      (0 : Space3) ∉ tsupport (momentumWord n w A) := by
  induction n with
  | zero => exact ⟨hA, hAc, hzero⟩
  | succ n ih =>
    obtain ⟨hB, hBc, hB₀⟩ := ih (Fin.tail w)
    exact momentumSymbol_regular _ hB hBc hB₀

theorem momentumWord_cartesian {n : ℕ} (w : Fin n → Axis) (T : Taper) (physical cottonInv : Space3 → ℂ) :
    momentumWord n w (cartesianSymbol T physical cottonInv) =
      cartesianSymbol T (momentumWord n w physical) cottonInv := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [momentumWord, ih, momentumSymbol_cartesian]

theorem realPositionWave_coordDeriv {A : Space3 → ℂ} (hA : Continuous A) (hAc : HasCompactSupport A)
    (Λ : ℂ →L[ℝ] ℝ) (d : ℝ) (f : Test) (hf : ∀ x, f x = Λ (positionWave A d x))
    {n : ℕ} (w : Fin n → Axis) (x : Space3) :
    coordDeriv w f x = Λ (positionWave (momentumWord n w A) d x) := by
  induction n generalizing x with
  | zero => simpa [coordDeriv, momentumWord] using hf x
  | succ n ih =>
    rw [coordDeriv_succ]
    exact realPositionWave_axis_apply (momentumWord_continuous (Fin.tail w) hA)
      (hAc.of_isClosed_subset isClosed_closure (momentumWord_support (Fin.tail w) A)) Λ d
      (coordDeriv (Fin.tail w) f) (ih (Fin.tail w)) (w 0) x

private theorem sum_words_succ {n : ℕ} (f : (Fin (n + 1) → Axis) → ℝ) :
    ∑ w, f w = ∑ a : Axis, ∑ w : Fin n → Axis, f (Fin.cons a w) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Axis)
  rw [← Fintype.sum_equiv e (fun z => f (e z)) f (fun _ => rfl), Fintype.sum_prod_type]
  rfl

private theorem fourier_coordDeriv_succ {n : ℕ} (w : Fin (n + 1) → Axis) (f : Test) (k : Space3) :
    ‖transformSchwartz (coordDeriv w f) k‖ ^ 2 =
      (k (w 0)) ^ 2 * ‖transformSchwartz (coordDeriv (Fin.tail w) f) k‖ ^ 2 := by
  rw [coordDeriv_succ, transformSchwartz_lineDeriv, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem fourier_coordDeriv_sum (n : ℕ) (f : Test) (k : Space3) :
    ∑ w : Fin n → Axis, ‖transformSchwartz (coordDeriv w f) k‖ ^ 2 =
      ‖k‖ ^ (2 * n) * ‖transformSchwartz f k‖ ^ 2 := by
  induction n with
  | zero => simp [coordDeriv]
  | succ n ih =>
    rw [sum_words_succ]
    simp only [fourier_coordDeriv_succ, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum, ih,
      ← Finset.sum_mul]
    have hnorm : (∑ a : Axis, k a ^ 2) = ‖k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [hnorm, ← mul_assoc, ← pow_add, show 2 + 2 * n = 2 * (n + 1) by omega]

/-- Squared (L²) norms of the unweighted and top-order spatial terms in
the exact Fourier budget. The coordinate words retain multiplicities. -/
theorem scalarSobolevSq_eq (n : ℕ) (f : Test) :
    (∫ k, (1 + ‖k‖ ^ (2 * n)) * ‖transformSchwartz f k‖ ^ 2) =
      (∫ x, ‖f x‖ ^ 2) + ∑ w : Fin n → Axis, ∫ x, ‖coordDeriv w f x‖ ^ 2 := by
  have mass_integrable (g : 𝓢(Space3, ℂ)) : Integrable (fun x => ‖g x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).mp (g.memLp 2)
  simp_rw [add_mul, one_mul, ← fourier_coordDeriv_sum]
  rw [integral_add (mass_integrable _) (integrable_finsetSum _ fun _ _ => mass_integrable _),
    integral_finsetSum _ (fun _ _ => mass_integrable _)]
  simp_rw [transformSchwartz_integral_sq]


private theorem iterated_const_one_bound (n : ℕ) (x : Space3) :
    ‖iteratedFDeriv ℝ n (fun _ : Space3 => (1 : ℝ)) x‖ ≤ 1 := by
  cases n with
  | zero => simp
  | succ n => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]

private theorem bump_iterated_bounded (B : ContDiffBump (0 : Space3)) (n : ℕ) :
    ∃ M ≥ 0, ∀ a ∈ Icc (0 : ℝ) 1, ∀ x : Space3,
      ‖iteratedFDeriv ℝ n (fun y => B (a • y)) x‖ ≤ M := by
  have hB : ContDiff ℝ ∞ (B : Space3 → ℝ) := B.contDiff
  obtain ⟨M, hM⟩ := (B.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) n).exists_bound_of_continuous
    (hB.continuous_iteratedFDeriv (by simp))
  refine ⟨M, (norm_nonneg _).trans (hM 0), fun a ha x => ?_⟩
  rw [iteratedFDeriv_comp_const_smul a (hB.of_le (by simp)), norm_smul,
    Real.norm_of_nonneg (pow_nonneg ha.1 _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ha.1 ha.2)).trans (hM _)

/-- At every fixed order the true cutoff derivatives are bounded uniformly in
the physical scale. The two rescalings contribute nonincreasing powers. -/
theorem shellCut_iterated_bounded (C : ℝ) (hC : 0 ≤ C) (n : ℕ) :
    ∃ M ≥ 0, ∀ R, 1 ≤ R → ∀ x : Space3, ‖iteratedFDeriv ℝ n (shellCut C R) x‖ ≤ M := by
  choose I hI hi using bump_iterated_bounded innerBump
  choose O hO ho using bump_iterated_bounded outerBump
  let M := ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * (1 + I a) * O (n - a)
  have hM : 0 ≤ M := Finset.sum_nonneg fun a _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith [hI a])) (hO _)
  refine ⟨M, hM, fun R hR x => ?_⟩
  let ai := (R ^ 2)⁻¹
  let ao := ((C + 2) * R ^ 3)⁻¹
  let U (y : Space3) := innerBump (ai • y)
  let V (y : Space3) := outerBump (ao • y)
  have hai : ai ∈ Icc (0 : ℝ) 1 :=
    ⟨by dsimp [ai]; positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hR)⟩
  have hao : ao ∈ Icc (0 : ℝ) 1 :=
    ⟨by dsimp [ao]; positivity, inv_le_one_of_one_le₀
      (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hR))⟩
  have hU : ContDiff ℝ ∞ U := innerBump.contDiff.comp (by fun_prop)
  have hV : ContDiff ℝ ∞ V := outerBump.contDiff.comp (by fun_prop)
  have hsub (a : ℕ) :
      ‖iteratedFDeriv ℝ a (fun y => 1 - U y) x‖ ≤ 1 + I a := by
    change ‖iteratedFDeriv ℝ a ((fun _ : Space3 => (1 : ℝ)) - U) x‖ ≤ _
    rw [iteratedFDeriv_sub_apply (contDiffAt_const) (hU.of_le (by simp)).contDiffAt]
    exact (norm_sub_le _ _).trans (add_le_add (iterated_const_one_bound a x) (hi a ai hai x))
  change ‖iteratedFDeriv ℝ n (fun y => (1 - U y) * V y) x‖ ≤ M
  refine (norm_iteratedFDeriv_mul_le (contDiff_const.sub hU) hV x (by simp)).trans ?_
  refine Finset.sum_le_sum fun a _ => ?_
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (hsub a) (Nat.cast_nonneg _)
  · exact ho (n - a) ao hao x
  · exact norm_nonneg _
  · exact mul_nonneg (Nat.cast_nonneg _) (by linarith [hI a])

private theorem omissionFactor_iterated_bounded (C : ℝ) (hC : 0 ≤ C) (n : ℕ) :
    ∃ M ≥ 0, ∀ R, 1 ≤ R → ∀ x : Space3,
      ‖iteratedFDeriv ℝ n (fun y => 1 - shellCut C R y) x‖ ≤ M := by
  obtain ⟨M, hM, hbound⟩ := shellCut_iterated_bounded C hC n
  refine ⟨1 + M, by positivity, fun R hR x => ?_⟩
  change ‖iteratedFDeriv ℝ n ((fun _ : Space3 => (1 : ℝ)) - shellCut C R) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply contDiffAt_const ((shellCut_smooth C R).of_le (by simp)).contDiffAt]
  exact (norm_sub_le _ _).trans (add_le_add (iterated_const_one_bound n x) (hbound R hR x))

private theorem omitted_deriv_eq_zero_on_plateau {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (f : Test) (n : ℕ) {x : Space3} (hi : 2 * R ^ 2 < ‖x‖) (ho : ‖x‖ < (C + 2) * R ^ 3) :
    iteratedFDeriv ℝ n (omittedTest C R hC f) x = 0 := by
  have hS : IsOpen {y : Space3 | 2 * R ^ 2 < ‖y‖ ∧ ‖y‖ < (C + 2) * R ^ 3} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have he : (omittedTest C R hC f : Space3 → ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hS.mem_nhds ⟨hi, ho⟩] with y hy
    have hyi : y ∉ innerBall R := by
      simpa [innerBall, Metric.mem_closedBall, dist_zero_right] using not_le.mpr hy.1
    have hyo : y ∉ outerRegion C R := not_lt.mpr hy.2.le
    rw [omittedTest_apply hC hR, omittedWave, shellCut_one hC hR hyi hyo, sub_self, zero_smul]
  have hx := (he.iteratedFDeriv ℝ n).eq_of_nhds
  cases n with
  | zero => simpa using hx
  | succ n => simpa [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)] using hx

private theorem ae_outside_outer_sphere {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) :
    ∀ᵐ x : Space3 ∂volume, ‖x‖ ≠ (C + 2) * R ^ 3 := by
  have hrad : 0 < (C + 2) * R ^ 3 := by positivity
  have hzero := Measure.addHaar_sphere_of_ne_zero (volume : Measure Space3) 0 hrad.ne'
  have hae : ∀ᵐ x : Space3 ∂volume, x ∉ sphere 0 ((C + 2) * R ^ 3) :=
    compl_mem_ae_iff.2 hzero
  exact hae.mono fun x hx => by simpa [Metric.mem_sphere, dist_zero_right] using hx

private theorem axis_sum (x : Space3) : (∑ a : Axis, (x a) • axis a) = x := by
  ext i
  simp [axis, Pi.single_apply, smul_eq_mul, mul_ite]

private theorem multilinear_norm_le_coordinates {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => Space3) ℝ) :
    ‖M‖ ≤ ∑ w : Fin n → Axis, ‖M (axis ∘ w)‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro v
  have hdecomp : (fun i : Fin n => ∑ a : Axis, (v i a) • axis a) = v := funext fun _ => axis_sum _
  have he := M.toMultilinearMap.map_sum (fun i a => (v i a) • axis a)
  rw [hdecomp] at he
  change M v = ∑ w : Fin n → Axis, M (fun i => (v i (w i)) • axis (w i)) at he
  rw [he, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  change ‖M (fun i => (v i (w i)) • (axis ∘ w) i)‖ ≤ _
  rw [M.map_smul_univ, norm_smul, norm_prod, mul_comm]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => PiLp.norm_apply_le (v i) (w i))) (norm_nonneg _)


private abbrev CoordinateWords (n : ℕ) := (j : Fin (n + 1)) × (Fin j.val → Axis)

private def waveDensity (C R d : ℝ) (A : Space3 → ℂ) (n : ℕ) (x : Space3) : ℝ :=
  ∑ w : CoordinateWords n, tailDensity C R (positionWave (momentumWord w.1.val w.2 A) d) x

private theorem waveDensity_nonneg (C R d : ℝ) (A : Space3 → ℂ) (n : ℕ) (x : Space3) :
    0 ≤ waveDensity C R d A n x :=
  Finset.sum_nonneg fun _ _ => tailDensity_nonneg _ _ _ _

set_option maxHeartbeats 500000 in
private theorem iterated_deriv_le_waveDensity {C R d : ℝ} {A : Space3 → ℂ} {f : Test}
    (hA : Continuous A) (hAc : HasCompactSupport A) (Λ : ℂ →L[ℝ] ℝ) (hΛ : ‖Λ‖ ≤ 1)
    (hf : ∀ x, f x = Λ (positionWave A d x)) {j n : ℕ} (hj : j ≤ n)
    {x : Space3} (hx : x ∈ innerBall R ∨ x ∈ outerRegion C R) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ (Fintype.card (Fin j → Axis) : ℝ) *
      Real.sqrt (waveDensity C R d A n x) := by
  let J : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hw (w : Fin j → Axis) :
      ‖iteratedFDeriv ℝ j f x (axis ∘ w)‖ ≤ Real.sqrt (waveDensity C R d A n x) := by
    rw [← coordDeriv_apply, realPositionWave_coordDeriv hA hAc Λ d f hf]
    refine ((Λ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hΛ)).trans ?_
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (waveDensity_nonneg C R d A n x)]
    let v : Space3 → ℂ := positionWave (momentumWord j w A) d
    let entry : CoordinateWords n := ⟨J, w⟩
    let terms (w : CoordinateWords n) :=
      tailDensity C R (positionWave (momentumWord w.1.val w.2 A) d) x
    have hterms (w : CoordinateWords n) (_ : w ∈ Finset.univ) : 0 ≤ terms w :=
      tailDensity_nonneg _ _ _ _
    have hentry : entry ∈ (Finset.univ : Finset (CoordinateWords n)) := Finset.mem_univ _
    have hsingle : terms entry ≤ ∑ w : CoordinateWords n, terms w :=
      Finset.single_le_sum hterms hentry
    exact (sq_le_tailDensity v hx).trans hsingle
  calc
    _ ≤ ∑ w : Fin j → Axis, ‖iteratedFDeriv ℝ j f x (axis ∘ w)‖ :=
      multilinear_norm_le_coordinates _
    _ ≤ ∑ _ : Fin j → Axis, Real.sqrt (waveDensity C R d A n x) :=
      Finset.sum_le_sum fun w _ => hw w
    _ = _ := by simp

/-- Rapid derivative loss for the omitted quadrature, using the actual
momentum-inserted waves through order `n` and the same two tail regions. -/
theorem omittedTest_iterated_deriv_rapid_of_tails (C : ℝ) (hC : 0 ≤ C)
    (A : ℝ → Space3 → ℂ) (f : ℝ → ℝ → Test) (Λ : ℂ →L[ℝ] ℝ) (hΛ : ‖Λ‖ ≤ 1)
    (hA : ∀ R, 64 ≤ R → Continuous (A R) ∧ HasCompactSupport (A R))
    (hf : ∀ R, 64 ≤ R → ∀ d ∈ detectorInterval C R, ∀ x, f R d x = Λ (positionWave (A R) d x))
    (n : ℕ) (htails : ∀ j ≤ n, ∀ w : Fin j → Axis,
      RapidSquaredTails C (fun R d => positionWave (momentumWord j w (A R)) d)) :
    RapidBound C (fun R d => ∫ x, ‖iteratedFDeriv ℝ n (omittedTest C R hC (f R d)) x‖ ^ 2) := by
  intro L
  choose B hB hb using omissionFactor_iterated_bounded C hC
  choose S hS hs using fun w : CoordinateWords n =>
    htails w.1.val (Nat.le_of_lt_succ w.1.isLt) w.2 L
  let K := ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * B i * (Fintype.card (Fin (n - i) → Axis) : ℝ)
  refine ⟨K ^ 2 * ∑ w, S w,
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun w _ => hS w), fun R hR d hd => ?_⟩
  have hR₁ : 1 ≤ R := by linarith
  obtain ⟨hAc, hAs⟩ := hA R hR
  let e := omittedTest C R hC (f R d)
  let g := waveDensity C R d (A R) n
  have hi (w : CoordinateWords n) := (hs w R hR d hd).1
  have ho (w : CoordinateWords n) := (hs w R hR d hd).2.1
  have hg : Integrable g := integrable_finsetSum _ fun w _ => (tailDensity_integral (hi w) (ho w)).1
  have hgBound : (∫ x, g x) ≤ (∑ w, S w) * R ^ (-L) := by
    unfold g waveDensity
    rw [integral_finsetSum _ (fun w _ => (tailDensity_integral (hi w) (ho w)).1), Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [(tailDensity_integral (hi w) (ho w)).2]
    exact (hs w R hR d hd).2.2
  have hprodEq : (e : Space3 → ℝ) = fun x => (1 - shellCut C R x) * f R d x := by
    funext x
    exact omittedTest_apply hC hR₁ (f R d) x
  have hAe : ∀ᵐ x : Space3 ∂volume, ‖iteratedFDeriv ℝ n e x‖ ^ 2 ≤ K ^ 2 * g x := by
    filter_upwards [ae_outside_outer_sphere hC hR₁] with x hxs
    by_cases hx : x ∈ innerBall R ∨ x ∈ outerRegion C R
    · have hpoint : ‖iteratedFDeriv ℝ n e x‖ ≤ K * Real.sqrt (g x) := by
        rw [hprodEq]
        refine (norm_iteratedFDeriv_mul_le (contDiff_const.sub (shellCut_smooth C R))
          ((f R d).smooth ⊤) x (by simp)).trans ?_
        unfold K
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul (hb i R hR₁ x)
          (iterated_deriv_le_waveDensity hAc hAs Λ hΛ (hf R hR d hd) (Nat.sub_le _ _) hx)
          (norm_nonneg _) (hB i)
      exact (pow_le_pow_left₀ (norm_nonneg _) hpoint 2).trans_eq (by
        rw [mul_pow, Real.sq_sqrt (waveDensity_nonneg _ _ _ _ _ _)])
    · have hi' : 2 * R ^ 2 < ‖x‖ := by
        simpa [innerBall, Metric.mem_closedBall, dist_zero_right] using
          (show x ∉ innerBall R from fun h => hx (.inl h))
      have ho' : ‖x‖ < (C + 2) * R ^ 3 := lt_of_le_of_ne
        (le_of_not_gt (show x ∉ outerRegion C R from fun h => hx (.inr h))) hxs
      rw [show iteratedFDeriv ℝ n e x = 0 from omitted_deriv_eq_zero_on_plateau hC hR₁ (f R d) n hi' ho']
      simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact mul_nonneg (sq_nonneg _) (waveDensity_nonneg _ _ _ _ _ _)
  have hmajor := hg.const_mul (K ^ 2)
  have hei : Integrable (fun x => ‖iteratedFDeriv ℝ n e x‖ ^ 2) :=
    hmajor.mono' (((e.smooth ⊤).continuous_iteratedFDeriv (by simp)).norm.pow _).aestronglyMeasurable
      (hAe.mono fun x hx => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
  calc
    _ ≤ ∫ x, K ^ 2 * g x := integral_mono_ae hei hmajor hAe
    _ = K ^ 2 * ∫ x, g x := integral_const_mul _ _
    _ ≤ K ^ 2 * ((∑ w, S w) * R ^ (-L)) := mul_le_mul_of_nonneg_left hgBound (sq_nonneg _)
    _ = _ := by ring


private theorem schwartz_iteratedSq_integrable (n : ℕ) (f : Test) :
    Integrable (fun x => ‖iteratedFDeriv ℝ n f x‖ ^ 2) := by
  let B := SchwartzMap.seminorm ℝ 0 n f
  let g (x : Space3) := ‖iteratedFDeriv ℝ n f x‖
  have hg : Integrable g := by
    simpa only [pow_zero, one_mul] using f.integrable_pow_mul_iteratedFDeriv volume 0 n
  apply (hg.const_mul B).mono'
  · exact (((f.smooth ⊤).continuous_iteratedFDeriv (by simp)).norm.pow _).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      change |g x ^ 2| ≤ B * g x
      rw [abs_of_nonneg (sq_nonneg _), pow_two]
      exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f n x)
        (norm_nonneg _)

private theorem coordDeriv_integral_le_iterated (n : ℕ) (f : Test) (w : Fin n → Axis) :
    (∫ x, ‖coordDeriv w f x‖ ^ 2) ≤ ∫ x, ‖iteratedFDeriv ℝ n f x‖ ^ 2 := by
  have hmem := (coordDeriv w f).memLp 2
  refine integral_mono ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem)
    (schwartz_iteratedSq_integrable n f) fun x => ?_
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [coordDeriv_apply]
  refine ((iteratedFDeriv ℝ n f x).le_opNorm _).trans ?_
  rw [show (∏ i : Fin n, ‖(axis ∘ w) i‖) = 1 by simp [Function.comp_apply, axis, PiLp.norm_single],
    mul_one]

/-- The exact Fourier Sobolev mass of the omitted quadrature is rapidly small.
All inserted-wave tails of orders at most `n` use the original Lebesgue
measure and the common retained terminal window. -/
theorem omittedTest_fourierSobolev_rapid_of_tails (C : ℝ) (hC : 0 ≤ C)
    (A : ℝ → Space3 → ℂ) (f : ℝ → ℝ → Test) (Λ : ℂ →L[ℝ] ℝ) (hΛ : ‖Λ‖ ≤ 1)
    (hA : ∀ R, 64 ≤ R → Continuous (A R) ∧ HasCompactSupport (A R))
    (hf : ∀ R, 64 ≤ R → ∀ d ∈ detectorInterval C R, ∀ x, f R d x = Λ (positionWave (A R) d x))
    (n : ℕ) (htails : ∀ j ≤ n, ∀ w : Fin j → Axis,
      RapidSquaredTails C (fun R d => positionWave (momentumWord j w (A R)) d)) :
    RapidBound C (fun R d =>
      ∫ k, (1 + ‖k‖ ^ (2 * n)) * ‖transformSchwartz (omittedTest C R hC (f R d)) k‖ ^ 2) := by
  intro L
  obtain ⟨M₀, hM₀, hzero⟩ := omittedTest_iterated_deriv_rapid_of_tails C hC A f Λ hΛ hA hf 0
    (fun j hj => htails j (hj.trans (Nat.zero_le n))) L
  obtain ⟨M, hM, htop⟩ := omittedTest_iterated_deriv_rapid_of_tails C hC A f Λ hΛ hA hf n htails L
  let N := (Fintype.card (Fin n → Axis) : ℝ)
  refine ⟨M₀ + N * M, by positivity, fun R hR d hd => ?_⟩
  let e := omittedTest C R hC (f R d)
  change (∫ k, (1 + ‖k‖ ^ (2 * n)) * ‖transformSchwartz e k‖ ^ 2) ≤ _
  rw [scalarSobolevSq_eq]
  have hz : (∫ x, ‖e x‖ ^ 2) ≤ M₀ * R ^ (-L) := by
    simpa only [norm_iteratedFDeriv_zero] using hzero R hR d hd
  have hw (w : Fin n → Axis) : (∫ x, ‖coordDeriv w e x‖ ^ 2) ≤ M * R ^ (-L) :=
    (coordDeriv_integral_le_iterated n e w).trans (htop R hR d hd)
  calc
    _ ≤ M₀ * R ^ (-L) + ∑ _ : Fin n → Axis, M * R ^ (-L) :=
      add_le_add hz (Finset.sum_le_sum fun w _ => hw w)
    _ = _ := by simp [N]; ring

theorem potentialSobolevSq_eq_sum (n : ℕ) (S : TensorTest) :
    potentialSobolevSq n S =
      ∑ i : Axis, ∑ j : Axis, ∫ k, (1 + ‖k‖ ^ (2 * n)) * ‖transformSchwartz (S i j) k‖ ^ 2 := by
  have hInt (f : Test) : Integrable (fun k => (1 + ‖k‖ ^ (2 * n)) * ‖transformSchwartz f k‖ ^ 2) := by
    have mass_int (g : 𝓢(Space3, ℂ)) : Integrable (fun k => ‖g k‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).mp (g.memLp 2)
    simp_rw [add_mul, one_mul, ← fourier_coordDeriv_sum]
    exact (mass_int _).add (integrable_finsetSum _ fun _ _ => mass_int _)
  simp only [potentialSobolevSq, potentialMass, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hInt (S i j))]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hInt (S i j)

/-- Finite component assembly into the tensor Sobolev budget actually
consumed by the compact-label theorem. -/
theorem omittedPotential_sobolev_rapid_of_tails (C : ℝ) (hC : 0 ≤ C)
    (A : Axis → Axis → ℝ → Space3 → ℂ) (u : ℝ → ℝ → CauchyTests)
    (Λ : Axis → Axis → ℂ →L[ℝ] ℝ) (hΛ : ∀ i j, ‖Λ i j‖ ≤ 1)
    (hA : ∀ i j R, 64 ≤ R → Continuous (A i j R) ∧ HasCompactSupport (A i j R))
    (hu : ∀ i j R, 64 ≤ R → ∀ d ∈ detectorInterval C R, ∀ x,
      (u R d).potential i j x = Λ i j (positionWave (A i j R) d x))
    (n : ℕ) (htails : ∀ i j a, a ≤ n → ∀ w : Fin a → Axis,
      RapidSquaredTails C (fun R d => positionWave (momentumWord a w (A i j R)) d)) :
    RapidBound C (fun R d => potentialSobolevSq n ((u R d).omitted (R := R) hC).potential) := by
  intro L
  choose M hM hm using fun i j =>
    omittedTest_fourierSobolev_rapid_of_tails C hC (A i j) (fun R d => (u R d).potential i j)
      (Λ i j) (hΛ i j) (hA i j) (hu i j) n (htails i j) L
  refine ⟨∑ i, ∑ j, M i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hM i j,
    fun R hR d hd => ?_⟩
  change potentialSobolevSq n ((u R d).omitted (R := R) hC).potential ≤ _
  rw [potentialSobolevSq_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => hm i j R hR d hd


private theorem momentumWord_factor {n : ℕ} (w : Fin n → Axis) (A : Space3 → ℂ) (k : Space3) :
    momentumWord n w A k = momentumWord n w (fun _ => 1) k * A k := by
  induction n with
  | zero => simp [momentumWord]
  | succ n ih => simp only [momentumWord, momentumSymbol, ih, mul_assoc]

private theorem momentumWord_factor_smooth {n : ℕ} (w : Fin n → Axis) :
    ContDiff ℝ ∞ (momentumWord n w (fun _ => 1)) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih =>
    change ContDiff ℝ ∞ (momentumSymbol (axis (w 0)) (momentumWord n (Fin.tail w) (fun _ => 1)))
    unfold momentumSymbol
    exact (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (innerSL ℝ (axis (w 0))).contDiff)).mul (ih (Fin.tail w))

/-- The common physical data for one real pre-Cotton quadrature. Regularity
and positive radial support concern the same actual tapered Cartesian symbol. -/
structure CartesianPotentialData where
  taper : ℝ → Taper
  physical : ℝ → Space3 → ℂ
  cottonInv : ℝ → Space3 → ℂ
  positive : ∀ R, 64 ≤ R → tsupport (taper R).χ ⊆ Ioi 0
  regular : ∀ R, 1 ≤ R →
    ContDiff ℝ ∞ (cartesianSymbol (taper R) (physical R) (cottonInv R)) ∧
    HasCompactSupport (cartesianSymbol (taper R) (physical R) (cottonInv R)) ∧
    (0 : Space3) ∉ tsupport (cartesianSymbol (taper R) (physical R) (cottonInv R))
  taperSmooth : ∀ R, 64 ≤ R → ContDiff ℝ ∞ (taper R).χ
  physicalRadial : ∀ R, 64 ≤ R → ∀ n : Angle,
    ContDiff ℝ ∞ (fun r : ℝ => (r : ℂ)^2 * physical R (r • (n : Space3)))
  inverseRadial : ∀ R, 64 ≤ R → ∀ n : Angle,
    ContDiff ℝ ∞ (fun r : ℝ => cottonInv R (r • (n : Space3)))
  physicalMeasurable : ∀ R, 64 ≤ R → Measurable (Function.uncurry
    (fun (n : Angle) (r : ℝ) => (r : ℂ)^2 * physical R (r • (n : Space3))))
  inverseMeasurable : ∀ R, 64 ≤ R → Measurable (Function.uncurry
    (fun (n : Angle) (r : ℝ) => cottonInv R (r • (n : Space3))))

def CartesianPotentialData.symbol (P : CartesianPotentialData) (R : ℝ) : Space3 → ℂ :=
  cartesianSymbol (P.taper R) (P.physical R) (P.cottonInv R)

/-- Uniform angular and exterior derivative budgets after the fixed
Cartesian momentum insertions. The orders of integration by parts remain
arbitrary, and the powers may depend on the fixed word. -/
structure WeightedSymbolBounds (C : ℝ) (P : CartesianPotentialData)
    {n : ℕ} (w : Fin n → Axis) where
  Ki : ℝ
  Ko : ℝ
  rate : ℝ
  rate_lt : rate < 3
  inner : ∀ j : ℕ, 0 < j → ∃ D ≥ 0, ∀ R, 64 ≤ R → ∀ a : Angle,
    derivativeL1 (radialSymbol (P.taper R)
      (fun (a : Angle) (r : ℝ) => (r : ℂ)^2 * momentumWord n w (P.physical R) (r • (a : Space3)))
      (fun (a : Angle) (r : ℝ) => P.cottonInv R (r • (a : Space3))) a) j ≤
        D * R ^ (Ki + 3 * (j : ℝ) / 2)
  outer : ∀ j : ℕ, 2 ≤ j → ∃ D ≥ 0, ∀ R, 1 ≤ R → ∀ d ∈ detectorInterval C R,
    ∀ x ∈ outerRegion C R, (∫ k, ‖transportedSymbol (direction x) (d / ‖x‖)
      (momentumWord n w (P.symbol R)) j k‖) ≤ D * R ^ (Ko + rate * (j : ℝ))

theorem cartesian_momentumWord_sq_tails_rapid (C : ℝ) (hC : 0 ≤ C) (P : CartesianPotentialData)
    {n : ℕ} (w : Fin n → Axis) (B : WeightedSymbolBounds C P w) :
    RapidSquaredTails C (fun R d => positionWave (momentumWord n w (P.symbol R)) d) := by
  let phys (R : ℝ) := momentumWord n w (P.physical R)
  let coef := momentumWord n w (fun _ => 1)
  have hfactor (R : ℝ) (k : Space3) : phys R k = coef k * P.physical R k :=
    momentumWord_factor w (P.physical R) k
  have hsymbol (R : ℝ) : momentumWord n w (P.symbol R) =
      cartesianSymbol (P.taper R) (phys R) (P.cottonInv R) :=
    momentumWord_cartesian w _ _ _
  have hout := B.outer
  simp_rw [hsymbol] at hout ⊢
  refine cartesian_sq_tails_rapid P.taper phys P.cottonInv C B.Ki B.Ko B.rate hC B.rate_lt
    P.positive ?_ P.taperSmooth ?_ P.inverseRadial ?_ P.inverseMeasurable B.inner hout
  · intro R hR
    rw [← hsymbol]
    obtain ⟨hs, hc, hzero⟩ := P.regular R hR
    exact momentumWord_regular w hs hc hzero
  · intro R hR a
    have he (r : ℝ) :
        (r : ℂ)^2 * phys R (r • (a : Space3)) =
          coef (r • (a : Space3)) * ((r : ℂ)^2 * P.physical R (r • (a : Space3))) := by
      rw [hfactor]
      ring
    simp_rw [he]
    exact ((momentumWord_factor_smooth w).comp (by fun_prop)).mul (P.physicalRadial R hR a)
  · intro R hR
    have hcoef : Continuous (fun ar : Angle × ℝ => coef (ar.2 • (ar.1 : Space3))) :=
      (momentumWord_factor_smooth w).continuous.comp (by fun_prop)
    have he : Function.uncurry (fun (a : Angle) (r : ℝ) => (r : ℂ)^2 * phys R (r • (a : Space3))) =
        fun ar : Angle × ℝ => coef (ar.2 • (ar.1 : Space3)) *
          Function.uncurry (fun (a : Angle) (r : ℝ) => (r : ℂ)^2 * P.physical R (r • (a : Space3))) ar := by
      funext ar
      rcases ar with ⟨a, r⟩
      simp only [Function.uncurry_apply_pair, hfactor]
      ring
    rw [he]
    exact hcoef.measurable.mul (P.physicalMeasurable R hR)

/-- Supplies the compact-label tensor premise at order four for the position
slot and order three for the momentum slot, upon instantiating `n` with
those fixed orders. The quadrature identification and weighted symbol
budgets are explicit physical inputs. -/
theorem omittedPotential_sobolev_rapid_of_cartesian (C : ℝ) (hC : 0 ≤ C)
    (P : Axis → Axis → CartesianPotentialData) (u : ℝ → ℝ → CauchyTests)
    (Λ : Axis → Axis → ℂ →L[ℝ] ℝ) (hΛ : ∀ i j, ‖Λ i j‖ ≤ 1)
    (hu : ∀ i j R, 64 ≤ R → ∀ d ∈ detectorInterval C R, ∀ x,
      (u R d).potential i j x = Λ i j (positionWave ((P i j).symbol R) d x))
    (n : ℕ) (B : ∀ i j a, a ≤ n → ∀ w : Fin a → Axis, WeightedSymbolBounds C (P i j) w) :
    RapidBound C (fun R d => potentialSobolevSq n ((u R d).omitted (R := R) hC).potential) := by
  refine omittedPotential_sobolev_rapid_of_tails C hC (fun i j => (P i j).symbol) u Λ hΛ ?_ hu n ?_
  · intro i j R hR
    obtain ⟨hs, hc, _⟩ := (P i j).regular R (by linarith)
    exact ⟨hs.continuous, hc⟩
  · exact fun i j a ha w => cartesian_momentumWord_sq_tails_rapid C hC (P i j) w (B i j a ha w)

end QG.Scalar.Evaporation.TerminalCottonSobolev
