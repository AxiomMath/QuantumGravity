import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOutgoingScalarSymbolRates

/-! First-slot spatial omission of the literal outgoing scalar channel. The inner and outer
spatial margins are tracked separately. For the outer radius `ρ = (C + 2) * R^3`, the
squared L¹ and L² radial factors scale respectively as `R^(18 - 6*n)` and `R^(9 - 6*n)`. A
bound of order `R^(K + β*n)` on the unsquared mixed jet allowance therefore gives rapid
outer decay when `β < 3`. The raw distance moments on the full detector interval allow a
cost of order `R^(3*n)` from the phase alone, so a physical rapid estimate requires sharper
mixed rates or estimates that retain the phase during integration by parts. The inner
margin requires a nonstationary estimate on the actual signed and translated wave. Its
squared L² mass suffices, with the explicit ball-volume factor in
`innerScalarBudget_le_mass`. -/

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Classical ContDiff FourierTransform InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition

namespace QG.Scalar.Evaporation.TerminalOutgoingScalarOmission

open TerminalActualShearIntegratedJets TerminalActualShearSymbol TerminalCompactLabels
open TerminalContractedPotentials TerminalContractedShell TerminalCottonInverse
open TerminalInnerLocalization TerminalModePotentials TerminalOuterLocalization
open TerminalOuterSymbolBudget TerminalOutgoingScalarSymbolRates TerminalShellAmplitude
open TerminalShellCut TerminalCauchySymbolBounds
open TerminalRadialWindow (Taper)
open private angularUnit angularUnit_pos angularFactor from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedShell
open private directionalJet_eq_fderiv from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterSymbolBudget
open private axis_sum from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCottonSobolev
open private scalarOutgoingSpectrum_smooth scalarJet_zero_off_window outgoingCutWindow_bounds
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearIntegratedJets

private theorem partialPosition_slice_continuous {F : Plane → ℂ} (p : Space3)
    (hf : Integrable (fun k => F (k, p))) :
    Continuous (fun x : Space3 => partialPosition F (x, p)) := by
  simp only [partialPosition, Real.fourierInv_eq_fourier_neg]
  exact ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf).comp ((continuous_const : Continuous (fun _ : Space3 => angularUnit⁻¹)).smul continuous_id).neg).const_smul angularFactor

private theorem partialPosition_jet_bound {F : Plane → ℂ} (p u x : Space3)
    (hf : ContDiff ℝ ∞ (fun k => F (k,p)))
    (hc : HasCompactSupport (fun k => F (k,p))) (n : ℕ) :
    |⟪x, u⟫_ℝ| ^ n * ‖partialPosition F (x,p)‖ ≤
      angularFactor * ∫ k, ‖directionalJet u n (fun l => F (l,p)) k‖ := by
  let f : Space3 → ℂ := fun k => F (k,p)
  let w : Space3 := -(angularUnit⁻¹ • x)
  have hi (j : ℕ) : Integrable (iteratedFDeriv ℝ j f) :=
    (hf.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport
      (hc.iteratedFDeriv j)
  have hder := Real.fourier_iteratedFDeriv (hf.of_le (by simp : (⊤ : ℕ∞) ≤ ∞))
    (fun j _ => hi j) (n := n) (by simp)
  have h_eval : 𝓕 (directionalJet u n f) w =
      (-(2 * (Real.pi : ℂ) * Complex.I)) ^ n • (-⟪w, u⟫_ℝ) ^ n • 𝓕 f w := by
    rw [show directionalJet u n f = (fun k => iteratedFDeriv ℝ n f k (fun _ => u)) from
      funext fun k => directionalJet_eq_fderiv u k n hf.contDiffAt,
      ← Real.fourier_continuousMultilinearMap_apply (hi n)]
    have he := congrArg
      (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin n => Space3) ℂ => L (fun _ => u))
      (congrFun hder w)
    refine he.trans ?_
    rw [VectorFourier.fourierPowSMulRight_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rfl
  have hnorm := congrArg norm h_eval
  simp only [norm_smul, norm_pow, norm_neg, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have ha : 0 ≤ angularFactor := Real.rpow_nonneg angularUnit_pos.le _
  have hw : (2 * |Real.pi|) ^ n * |⟪w, u⟫_ℝ| ^ n = |⟪x, u⟫_ℝ| ^ n := by
    rw [← mul_pow, show 2 * |Real.pi| = angularUnit from by
      rw [abs_of_nonneg Real.pi_pos.le, angularUnit],
      show ⟪w, u⟫_ℝ = -(angularUnit⁻¹ * ⟪x, u⟫_ℝ) by simp [w, real_inner_smul_left],
      abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr angularUnit_pos.le), ← mul_assoc,
      mul_inv_cancel₀ angularUnit_pos.ne', one_mul]
  rw [← mul_assoc, hw] at hnorm
  rw [partialPosition, Real.fourierInv_eq_fourier_neg, norm_smul, Real.norm_of_nonneg ha]
  change _ * (angularFactor * ‖𝓕 f w‖) ≤ _
  rw [mul_left_comm, ← hnorm]
  apply mul_le_mul_of_nonneg_left _ ha
  exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

private theorem exists_axis_large (x : Space3) : ∃ i : Axis, ‖x‖ ≤ 3 * |x i| := by
  by_contra! h
  have hn (i : Axis) : ‖axis i‖ = 1 := by simp [axis, PiLp.norm_single]
  have hsum : ‖x‖ ≤ ∑ i : Axis, |x i| := by
    calc
      ‖x‖ = ‖∑ i : Axis, x i • axis i‖ := congrArg norm (axis_sum x).symm
      _ ≤ ∑ i : Axis, ‖x i • axis i‖ := norm_sum_le _ _
      _ = _ := by simp [norm_smul, hn]
  have hs := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset Axis))
    Finset.univ_nonempty (fun i _ => h i)
  rw [← Finset.mul_sum] at hs
  norm_num [Axis] at hs
  linarith

/-- The sum of the squared first-coordinate L¹ jets in three fixed directions. -/
def axisJetSq (F : Plane → ℂ) (n : ℕ) (p : Space3) : ℝ :=
  ∑ i : Axis, (∫ k, ‖directionalJet (axis i) n (fun l => F (l,p)) k‖) ^ 2

private theorem axisJetSq_nonneg (F : Plane → ℂ) (n : ℕ) (p : Space3) :
    0 ≤ axisJetSq F n p := Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem partialPosition_axis_bound {F : Plane → ℂ} (p x : Space3)
    (hf : ContDiff ℝ ∞ (fun k => F (k,p)))
    (hc : HasCompactSupport (fun k => F (k,p))) (n : ℕ) (hx : x ≠ 0) :
    ‖partialPosition F (x,p)‖ ≤
      (angularFactor * 3 ^ n * Real.sqrt (axisJetSq F n p)) * ‖x‖ ^ (-(n : ℝ)) := by
  have ha : 0 ≤ angularFactor := Real.rpow_nonneg angularUnit_pos.le _
  obtain ⟨i, hi⟩ := exists_axis_large x
  have haxis : ⟪x, axis i⟫_ℝ = x i := by
    simp [axis, EuclideanSpace.inner_single_right]
  have h := partialPosition_jet_bound p (axis i) x hf hc n
  rw [haxis] at h
  have hsqrt : (∫ k, ‖directionalJet (axis i) n (fun l => F (l,p)) k‖) ≤
      Real.sqrt (axisJetSq F n p) := by
    rw [Real.le_sqrt (integral_nonneg fun _ => norm_nonneg _) (axisJetSq_nonneg F n p)]
    exact Finset.single_le_sum (f := fun j : Axis =>
      (∫ k, ‖directionalJet (axis j) n (fun l => F (l,p)) k‖) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) _), mul_comm ‖partialPosition F (x,p)‖]
  calc
    ‖x‖ ^ n * ‖partialPosition F (x,p)‖ ≤
        (3 * |x i|) ^ n * ‖partialPosition F (x,p)‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hi _) (norm_nonneg _)
    _ = 3 ^ n * (|x i| ^ n * ‖partialPosition F (x,p)‖) := by rw [mul_pow, mul_assoc]
    _ ≤ 3 ^ n * (angularFactor * Real.sqrt (axisJetSq F n p)) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hsqrt ha)) (by positivity)
    _ = _ := by ring

/-- The squared spatial L¹ cost of a margin, with the spectator fixed. -/
def marginL1Sq (F : Plane → ℂ) (s : Set Space3) (p : Space3) : ℝ :=
  (∫ x in s, ‖partialPosition F (x,p)‖) ^ 2

/-- The spatial squared L² cost of a margin, with the spectator fixed. -/
def marginL2 (F : Plane → ℂ) (s : Set Space3) (p : Space3) : ℝ :=
  ∫ x in s, ‖partialPosition F (x,p)‖ ^ 2

private def exteriorL1Factor (ρ : ℝ) (n : ℕ) : ℝ :=
  (angularFactor * 3 ^ n * (4 * Real.pi * (ρ ^ (3 - (n : ℝ)) / ((n : ℝ) - 3)))) ^ 2

private def exteriorL2Factor (ρ : ℝ) (n : ℕ) : ℝ :=
  (angularFactor * 3 ^ n) ^ 2 *
    (4 * Real.pi * (ρ ^ (3 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 3)))

private theorem exterior_margin_bound {F : Plane → ℂ} (p : Space3)
    (hf : ContDiff ℝ ∞ (fun k => F (k,p)))
    (hc : HasCompactSupport (fun k => F (k,p))) {ρ : ℝ} (hρ : 0 < ρ)
    {n : ℕ} (hn : 3 < n) :
    let s := {x : Space3 | ρ < ‖x‖}
    IntegrableOn (fun x => ‖partialPosition F (x,p)‖) s ∧
    IntegrableOn (fun x => ‖partialPosition F (x,p)‖ ^ 2) s ∧
    marginL1Sq F s p ≤ exteriorL1Factor ρ n * axisJetSq F n p ∧
    marginL2 F s p ≤ exteriorL2Factor ρ n * axisJetSq F n p := by
  have hn₁ : (3 : ℝ) < n := by exact_mod_cast hn
  have hn₂ : (3 : ℝ) / 2 < n := by linarith
  have hw := partialPosition_slice_continuous p (hf.continuous.integrable_of_hasCompactSupport hc)
  let M := angularFactor * 3 ^ n * Real.sqrt (axisJetSq F n p)
  have hM : 0 ≤ M := by
    have : 0 ≤ angularFactor := Real.rpow_nonneg angularUnit_pos.le _
    dsimp [M]
    positivity
  have hpoint (x : Space3) (hx : ρ < ‖x‖) :
      ‖partialPosition F (x,p)‖ ≤ M * ‖x‖ ^ (-(n : ℝ)) :=
    partialPosition_axis_bound p x hf hc n (norm_pos_iff.mp (hρ.trans hx))
  obtain ⟨hI₁, hL₁⟩ := exterior_l1_le hw hρ hM hn₁ hpoint
  obtain ⟨hI₂, hL₂⟩ := exterior_sq_le hw hρ hn₂ hpoint
  refine ⟨hI₁, hI₂, ?_, ?_⟩
  · refine (pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) hL₁ 2).trans_eq ?_
    unfold M exteriorL1Factor
    calc
      _ = (angularFactor * 3 ^ n * (4 * Real.pi * (ρ ^ (3 - (n : ℝ)) / (↑n - 3)))) ^ 2 *
          (Real.sqrt (axisJetSq F n p)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (axisJetSq_nonneg F n p)]
  · refine hL₂.trans_eq ?_
    unfold M exteriorL2Factor
    rw [mul_pow, Real.sq_sqrt (axisJetSq_nonneg F n p)]
    ring

private theorem margin_measurable {F : Plane → ℂ} (hf : Measurable F) (s : Set Space3) :
    Measurable (marginL1Sq F s) ∧ Measurable (marginL2 F s) := by
  have hw := (partialPosition_measurable hf).norm.stronglyMeasurable
  exact ⟨(hw.integral_prod_left' (μ := volume.restrict s)).measurable.pow_const _,
    (hw.pow 2 |>.integral_prod_left' (μ := volume.restrict s)).measurable⟩

private theorem scalarOutgoingSpectrum_compact {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (T : Taper) {t : ℝ} (ht : 0 < t)
    (hBand : tsupport T.χ ⊆ Ici t) (s : Set ℝ) (H : Harmonics) (m : ModeIndex)
    (a : ℝ → ℂ) (imaginary : Bool) (j : Component) :
    let F := scalarOutgoingSpectrum A T s H m a imaginary j
    HasCompactSupport F ∧ ∀ p, HasCompactSupport (fun k => F (k,p)) := by
  let F := scalarOutgoingSpectrum A T s H m a imaginary j
  have hzero (k p : Space3) (h : 2 < ‖k‖ ∨ 2 < ‖p‖) : F (k,p) = 0 :=
    scalarJet_zero_off_window hK T ht hBand s H m a imaginary j 0 k p 0 (fun hw =>
      h.elim (not_lt_of_ge (outgoingCutWindow_bounds hw).1.2)
        (not_lt_of_ge (outgoingCutWindow_bounds hw).2.1))
  refine ⟨?_, fun p => ?_⟩
  · have hcompact := (isCompact_closedBall (0 : Space3) 2).prod (isCompact_closedBall (0 : Space3) 2)
    apply hcompact.of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isClosed_closedBall.prod isClosed_closedBall)
    rintro ⟨k,p⟩ hq
    by_contra hn
    apply Function.mem_support.mp hq
    apply hzero
    by_cases hk' : ‖k‖ ≤ 2
    · right
      by_contra! hp'
      exact hn ⟨by simpa [dist_zero_right] using hk', by simpa [dist_zero_right] using hp'⟩
    · exact Or.inl (lt_of_not_ge hk')
  · apply (isCompact_closedBall (0 : Space3) 2).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closedBall
    intro k hk
    by_contra hn
    exact Function.mem_support.mp hk (hzero k p (Or.inl (by simpa [dist_zero_right] using hn)))

private theorem exterior_margins_integrated {F : Plane → ℂ} (hf : Measurable F)
    (hS : ∀ p, ContDiff ℝ ∞ (fun k => F (k,p)))
    (hc : ∀ p, HasCompactSupport (fun k => F (k,p))) {ρ : ℝ} (hρ : 0 < ρ)
    {n : ℕ} (hn : 3 < n)
    (hJ : ∀ i : Axis, Integrable (fun p => (∫ k, ‖directionalJet (axis i) n
      (fun l => F (l,p)) k‖) ^ 2)) :
    let s := {x : Space3 | ρ < ‖x‖}
    Integrable (marginL1Sq F s) ∧ Integrable (marginL2 F s) ∧
    (∫ p, marginL1Sq F s p) ≤ exteriorL1Factor ρ n * ∑ i : Axis, mixedSpectatorJetSq F (axis i) n ∧
    (∫ p, marginL2 F s p) ≤ exteriorL2Factor ρ n * ∑ i : Axis, mixedSpectatorJetSq F (axis i) n := by
  let s := {x : Space3 | ρ < ‖x‖}
  have hPt p := exterior_margin_bound p (hS p) (hc p) hρ hn
  have hJi : Integrable (axisJetSq F n) := integrable_finsetSum _ (fun i _ => hJ i)
  have hJe : (∫ p, axisJetSq F n p) = ∑ i : Axis, mixedSpectatorJetSq F (axis i) n :=
    integral_finsetSum _ (fun i _ => hJ i)
  have hmeas := margin_measurable hf s
  have hI₁ := (hJi.const_mul (exteriorL1Factor ρ n)).mono' hmeas.1.aestronglyMeasurable
    (.of_forall fun p => by rw [marginL1Sq, Real.norm_of_nonneg (sq_nonneg _)]; exact (hPt p).2.2.1)
  have hI₂ := (hJi.const_mul (exteriorL2Factor ρ n)).mono' hmeas.2.aestronglyMeasurable
    (.of_forall fun p => by
      rw [marginL2, Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact (hPt p).2.2.2)
  refine ⟨hI₁, hI₂, ?_, ?_⟩
  · simpa only [integral_const_mul, hJe] using
      integral_mono hI₁ (hJi.const_mul (exteriorL1Factor ρ n)) (fun p => (hPt p).2.2.1)
  · simpa only [integral_const_mul, hJe] using
      integral_mono hI₂ (hJi.const_mul (exteriorL2Factor ρ n)) (fun p => (hPt p).2.2.2)

/-- The weighted contribution of one margin to the scalar omission estimate.
The factor two in the L¹ term accommodates squaring the sum of the two
spatial L¹ losses. -/
def scalarMarginBudget (F : Plane → ℂ) (s : Set Space3) (p : Space3) : ℝ :=
  (4 * Real.pi * angularFactor ^ 2) * marginL1Sq F s p + marginL2 F s p

/-- Finite-volume Cauchy–Schwarz reduces the inner budget to its local
squared L² mass. Joint L² alone makes the budget integrable. -/
theorem innerScalarBudget_le_mass {F : Plane → ℂ} (hF : Measurable F)
    (hW : MemLp (partialPosition F) 2 volume) (R : ℝ) :
    Integrable (scalarMarginBudget F (innerBall R)) ∧
    (∫ p, scalarMarginBudget F (innerBall R) p) ≤
      (4 * Real.pi * angularFactor ^ 2 * volume.real (innerBall R) + 1) *
        ∫ p, marginL2 F (innerBall R) p := by
  let s := innerBall R
  let μ := (volume : Measure Space3).restrict s
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall (0 : Space3) (2 * R ^ 2)).measure_lt_top⟩
  have hSq := (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW
  have hSq' : Integrable (fun q => ‖partialPosition F q‖ ^ 2) (μ.prod volume) :=
    hSq.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hPair := (integrable_prod_iff' hSq'.aestronglyMeasurable).mp hSq'
  have hI₂ : Integrable (marginL2 F s) := by
    change Integrable (fun p => ∫ x, ‖partialPosition F (x,p)‖ ^ 2 ∂μ)
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hPair.2
  have hPt : ∀ᵐ p : Space3 ∂volume, marginL1Sq F s p ≤ volume.real s * marginL2 F s p := by
    filter_upwards [hPair.1] with p hp
    have hm : Measurable (fun x : Space3 => ‖partialPosition F (x,p)‖) :=
      ((partialPosition_measurable hF).comp (measurable_id.prodMk measurable_const)).norm
    have hLp : MemLp (fun x => ‖partialPosition F (x,p)‖) 2 μ := by
      apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hp
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
      (f := fun _ => 1) (g := fun x => ‖partialPosition F (x,p)‖)
      (.of_forall fun _ => zero_le_one) (.of_forall fun _ => norm_nonneg _)
      (by simpa using (memLp_const (1 : ℝ) : MemLp _ 2 μ)) (by simpa using hLp)
    simp only [one_mul, Real.rpow_two, one_pow, integral_const, smul_eq_mul, mul_one,
      ← Real.sqrt_eq_rpow] at h
    have hvol : μ.real univ = volume.real s := measureReal_restrict_apply_univ s
    rw [hvol] at h
    refine (pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) h 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (measureReal_nonneg), Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    rfl
  have hMeas : AEStronglyMeasurable (marginL1Sq F s) volume :=
    (margin_measurable hF s).1.aestronglyMeasurable
  have hI₁ := (hI₂.const_mul (volume.real s)).mono' hMeas (hPt.mono fun p hp => by
    rw [marginL1Sq, Real.norm_of_nonneg (sq_nonneg _)]
    exact hp)
  have hc : 0 ≤ 4 * Real.pi * angularFactor ^ 2 := by positivity
  refine ⟨(hI₁.const_mul _).add hI₂, ?_⟩
  unfold scalarMarginBudget
  rw [integral_add (hI₁.const_mul _) hI₂, integral_const_mul, add_mul, one_mul]
  have hB := integral_mono_ae hI₁ (hI₂.const_mul (volume.real s)) hPt
  rw [integral_const_mul] at hB
  simpa only [mul_assoc] using add_le_add_left (mul_le_mul_of_nonneg_left hB hc)
    (∫ p, marginL2 F s p)

/-- Coefficient of the summed squared mixed jets for outer scalar omission. -/
def outerScalarFactor (ρ : ℝ) (n : ℕ) : ℝ :=
  (4 * Real.pi * angularFactor ^ 2) * exteriorL1Factor ρ n + exteriorL2Factor ρ n

private theorem outerScalarFactor_nonneg {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 3 < n) :
    0 ≤ outerScalarFactor ρ n := by
  have hn' : (3 : ℝ) < n := by exact_mod_cast hn
  have hd : (0 : ℝ) < 2 * (n : ℝ) - 3 := by linarith
  unfold outerScalarFactor exteriorL1Factor exteriorL2Factor
  positivity

private theorem scalarSpatialBudget_omitted_le {F : Plane → ℂ} {C R : ℝ}
    (hC : 0 ≤ C) (hR : 1 ≤ R) (p : Space3)
    (hw : Continuous (fun x => partialPosition F (x,p))) (b : Bool)
    (f : Test) (hf : ∀ x, f x = quadrature b (partialPosition F (x,p)))
    (h₁ : IntegrableOn (fun x => ‖partialPosition F (x,p)‖) (outerRegion C R))
    (h₂ : IntegrableOn (fun x => ‖partialPosition F (x,p)‖ ^ 2) (outerRegion C R)) :
    scalarSpatialBudget (omittedTest C R hC f) ≤
      scalarMarginBudget F (innerBall R) p + scalarMarginBudget F (outerRegion C R) p := by
  have hi : IntegrableOn (fun x => ‖partialPosition F (x,p)‖) (innerBall R) :=
    hw.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hi₂ : IntegrableOn (fun x => ‖partialPosition F (x,p)‖ ^ 2) (innerBall R) :=
    (hw.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hnorm (x : Space3) : ‖f x‖ ≤ ‖partialPosition F (x,p)‖ := by
    rw [hf]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (quadrature_norm_le b)
      (norm_nonneg (partialPosition F (x,p)))
  have ho (x : Space3) : ‖omittedTest C R hC f x‖ ≤
      ‖omittedWave C R (fun x => partialPosition F (x,p)) x‖ := by
    rw [omittedTest_apply hC hR, omittedWave, omittedWave, norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hnorm x) (norm_nonneg _)
  have hpow (k : ℕ) (hk : k ≠ 0)
      (hi : IntegrableOn (fun x => ‖partialPosition F (x,p)‖ ^ k) (innerBall R))
      (ho' : IntegrableOn (fun x => ‖partialPosition F (x,p)‖ ^ k) (outerRegion C R)) :
      (∫ x, ‖omittedTest C R hC f x‖ ^ k) ≤
        (∫ x in innerBall R, ‖partialPosition F (x,p)‖ ^ k) +
          (∫ x in outerRegion C R, ‖partialPosition F (x,p)‖ ^ k) := by
    obtain ⟨hI, hB⟩ := omittedWave_integral_pow_le hC hR hw.stronglyMeasurable hk hi ho'
    have hp (x : Space3) := pow_le_pow_left₀ (norm_nonneg _) (ho x) k
    have hF := hI.mono' (((omittedTest C R hC f).continuous.norm.pow k).aestronglyMeasurable)
      (.of_forall fun x => by
        change ‖‖omittedTest C R hC f x‖ ^ k‖ ≤ _
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact hp x)
    exact (integral_mono hF hI hp).trans hB
  have hL₁ := hpow 1 one_ne_zero (by simpa only [pow_one] using hi)
    (by simpa only [pow_one] using h₁)
  simp only [pow_one] at hL₁
  have hL₂ := hpow 2 (by decide) hi₂ h₂
  have ha : 0 ≤ angularFactor := Real.rpow_nonneg angularUnit_pos.le _
  have hSquare := pow_le_pow_left₀ (mul_nonneg ha (integral_nonneg fun _ => norm_nonneg _))
    (mul_le_mul_of_nonneg_left hL₁ ha) 2
  have hWeighted := mul_le_mul_of_nonneg_left hSquare (show 0 ≤ 2 * Real.pi by positivity)
  have hSum := add_le_add hWeighted hL₂
  unfold scalarSpatialBudget scalarMarginBudget marginL1Sq marginL2
  change (2 * Real.pi * (angularFactor * ∫ x, ‖omittedTest C R hC f x‖) ^ 2 +
    ∫ x, ‖omittedTest C R hC f x‖ ^ 2) ≤ _
  have hcross : 0 ≤ 2 * Real.pi * angularFactor ^ 2 *
      ((∫ x in innerBall R, ‖partialPosition F (x,p)‖) -
        (∫ x in outerRegion C R, ‖partialPosition F (x,p)‖)) ^ 2 := by positivity
  ring_nf at hSum hcross ⊢
  linarith only [hSum, hcross]

private theorem scalarSpatialBudget_omitted_measurable {F : Plane → ℂ} (hF : Measurable F)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (b : Bool)
    (f : Space3 → Test) (hf : ∀ p x, f p x = quadrature b (partialPosition F (x,p))) :
    Measurable (fun p => scalarSpatialBudget (omittedTest C R hC (f p))) := by
  have hcut : Measurable (fun q : Plane => 1 - shellCut C R q.1) :=
    measurable_const.sub ((shellCut_smooth C R).continuous.measurable.comp measurable_fst)
  have hquad := (quadrature b).continuous.measurable.comp (partialPosition_measurable hF)
  have he (q : Plane) : omittedTest C R hC (f q.2) q.1 =
      (1 - shellCut C R q.1) • quadrature b (partialPosition F q) := by
    rw [omittedTest_apply hC hR, omittedWave, hf]
  have hm : Measurable (fun q : Plane => omittedTest C R hC (f q.2) q.1) := by
    simp_rw [he]
    exact hcut.smul hquad
  have h₁ := hm.norm.stronglyMeasurable.integral_prod_left' (μ := (volume : Measure Space3))
  have h₂ := (hm.norm.pow_const 2).stronglyMeasurable.integral_prod_left'
    (μ := (volume : Measure Space3))
  exact (measurable_const.mul ((measurable_const.mul h₁.measurable).pow_const 2)).add h₂.measurable

/-- The exterior contribution in the normalization of the scalar
potential consumer. It uses the sum of the mixed norms of the fixed axes. -/
theorem outerScalarBudget_le_axisJets {F : Plane → ℂ} (hf : Measurable F)
    (hS : ∀ p, ContDiff ℝ ∞ (fun k => F (k,p)))
    (hc : ∀ p, HasCompactSupport (fun k => F (k,p))) {ρ : ℝ} (hρ : 0 < ρ)
    {n : ℕ} (hn : 3 < n)
    (hJ : ∀ i : Axis, Integrable (fun p => (∫ k, ‖directionalJet (axis i) n
      (fun l => F (l,p)) k‖) ^ 2)) :
    let s := {x : Space3 | ρ < ‖x‖}
    Integrable (scalarMarginBudget F s) ∧
      (∫ p, scalarMarginBudget F s p) ≤
        outerScalarFactor ρ n * ∑ i : Axis, mixedSpectatorJetSq F (axis i) n := by
  obtain ⟨hI₁, hI₂, hB₁, hB₂⟩ := exterior_margins_integrated hf hS hc hρ hn hJ
  have hpos : 0 ≤ 4 * Real.pi * angularFactor ^ 2 := by positivity
  refine ⟨(hI₁.const_mul _).add hI₂, ?_⟩
  unfold scalarMarginBudget outerScalarFactor
  rw [integral_add (hI₁.const_mul _) hI₂, integral_const_mul, add_mul]
  simpa only [mul_assoc] using add_le_add (mul_le_mul_of_nonneg_left hB₁ hpos) hB₂

private theorem scalarOmissionBudget_le {F : Plane → ℂ} (hF : Measurable F)
    (hS : ∀ p, ContDiff ℝ ∞ (fun k => F (k,p)))
    (hc : ∀ p, HasCompactSupport (fun k => F (k,p))) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 1 ≤ R) {n : ℕ} (hn : 3 < n)
    (hJ : ∀ i : Axis, Integrable (fun p => (∫ k, ‖directionalJet (axis i) n
      (fun l => F (l,p)) k‖) ^ 2))
    (hInner : Integrable (scalarMarginBudget F (innerBall R)))
    (b : Bool) (f : Space3 → Test) (hf : ∀ p x, f p x = quadrature b (partialPosition F (x,p))) :
    Integrable (fun p => scalarSpatialBudget (omittedTest C R hC (f p))) ∧
    (∫ p, scalarSpatialBudget (omittedTest C R hC (f p))) ≤
      (∫ p, scalarMarginBudget F (innerBall R) p) +
        outerScalarFactor ((C + 2) * R ^ 3) n * ∑ i : Axis, mixedSpectatorJetSq F (axis i) n := by
  let ρ := (C + 2) * R ^ 3
  have hr : 0 < R := by linarith
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨ho, hB⟩ := outerScalarBudget_le_axisJets hF hS hc hρ hn hJ
  have hpt p : scalarSpatialBudget (omittedTest C R hC (f p)) ≤
      scalarMarginBudget F (innerBall R) p + scalarMarginBudget F (outerRegion C R) p := by
    obtain ⟨h₁, h₂, _, _⟩ := exterior_margin_bound p (hS p) (hc p) hρ hn
    exact scalarSpatialBudget_omitted_le hC hR p
      (partialPosition_slice_continuous p ((hS p).continuous.integrable_of_hasCompactSupport (hc p)))
      b (f p) (hf p) h₁ h₂
  have hm := scalarSpatialBudget_omitted_measurable hF hC hR b f hf
  have ho' : Integrable (scalarMarginBudget F (outerRegion C R)) := ho
  have hi := (hInner.add ho').mono' hm.aestronglyMeasurable (.of_forall fun p => by
    rw [Real.norm_of_nonneg (by unfold scalarSpatialBudget; positivity)]
    exact hpt p)
  refine ⟨hi, (integral_mono hi (hInner.add ho') hpt).trans ?_⟩
  change (∫ p, scalarMarginBudget F (innerBall R) p + scalarMarginBudget F (outerRegion C R) p) ≤ _
  rw [integral_add hInner ho']
  exact add_le_add_right hB _

/-- The literal outgoing scalar quadratures obey the same integrated
omission estimate. The inner margin is the local spatial budget of the
actual wave. The outer margin retains the order, taper and distance data
from the literal mixed jet bound. -/
theorem scalarOutgoingSpectrum_omission_rates
    {c : Constants} {A : Shear c} (hK : A.K = actualSymbol c A.cut) (H : Harmonics) (m : ModeIndex) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧
      ∀ (T : Taper), ContDiff ℝ ∞ T.χ → ∀ {t : ℝ}, 0 < t → tsupport T.χ ⊆ Ici t →
      ∀ (P : ℕ → ℝ), ScalarTaperJetBudget T t P →
      ∀ {s : Set ℝ}, MeasurableSet s → ∀ {D : ℝ}, s ⊆ closedBall (0 : ℝ) D →
      ∀ {a : ℝ → ℂ}, IntegrableOn a s → ∀ (imaginary : Bool) (E : ℕ → ℝ),
      OutgoingDistanceJetBudget s m a imaginary t E →
      ∀ (j : Component) {C R : ℝ} (hC : 0 ≤ C), 1 ≤ R → ∀ {n : ℕ}, 3 < n →
      let F := scalarOutgoingSpectrum A T s H m a imaginary j
      let B := leibnizConstant (scalarAngularBudget K t) P
      ∀ (U V : Space3 → Component → CauchyTests),
      (∀ (b : Bool) p x,
        (if b then V p j else U p j).scalar x = quadrature b (partialPosition F (x,p))) →
      ∀ b : Bool,
      let f := fun p => ((if b then V p j else U p j).omitted (R := R) hC).scalar
      Integrable (fun p => scalarSpatialBudget (f p)) ∧
      (∫ p, scalarSpatialBudget (f p)) ≤
        (∫ p, scalarMarginBudget F (innerBall R) p) +
        outerScalarFactor ((C + 2) * R ^ 3) n *
          (3 * (leibnizConstant B E n) ^ 2 * volume.real (closedBall (0 : Space3) 2) ^ 3) := by
  obtain ⟨K, hK₀, hRates⟩ := scalarOutgoingSpectrum_mixedSpectatorJetSq_rates hK H m
  refine ⟨K, hK₀, ?_⟩
  intro T hT t ht hBand P hP s hs D hsD a ha imaginary E hE j C R hC hR n hn
  dsimp only
  intro U V hQuad b
  let F := scalarOutgoingSpectrum A T s H m a imaginary j
  let B := leibnizConstant (scalarAngularBudget K t) P
  have hF : ContDiff ℝ ∞ F :=
    scalarOutgoingSpectrum_smooth hK T hT ht hBand hs hsD H m ha imaginary j
  have hS (p : Space3) : ContDiff ℝ ∞ (fun k => F (k,p)) :=
    hF.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨hCompact, hc⟩ := scalarOutgoingSpectrum_compact hK T ht hBand s H m a imaginary j
  have hW := (partialPosition_mem_and_sq hF.continuous.measurable
    (hF.continuous.memLp_of_hasCompactSupport hCompact)
    (.of_forall fun p => (hS p).continuous.integrable_of_hasCompactSupport (hc p))).1
  have hInner := (innerScalarBudget_le_mass hF.continuous.measurable hW R).1
  have hJet (i : Axis) := hRates T hT ht hBand P hP hs hsD ha imaginary E hE j (axis i) n
  obtain ⟨hI, hBound⟩ := scalarOmissionBudget_le hF.continuous.measurable hS hc hC hR hn
    (fun i => (hJet i).2.1) hInner b (fun p => (if b then V p j else U p j).scalar) (hQuad b)
  refine ⟨hI, hBound.trans (add_le_add_right ?_ _)⟩
  have hr : 0 < R := by linarith
  have hρ : 0 < (C + 2) * R ^ 3 := by positivity
  apply mul_le_mul_of_nonneg_left _ (outerScalarFactor_nonneg hρ hn)
  calc
    (∑ i : Axis, mixedSpectatorJetSq F (axis i) n) ≤
        ∑ _ : Axis, (leibnizConstant B E n) ^ 2 * volume.real (closedBall (0 : Space3) 2) ^ 3 := by
      apply Finset.sum_le_sum
      intro i _
      have hUnit : ‖axis i‖ = 1 := by simp [axis, PiLp.norm_single]
      simpa only [hUnit, one_pow, mul_one] using (hJet i).2.2
    _ = _ := by simp [Finset.sum_const, Axis, Finset.card_univ, nsmul_eq_mul, mul_assoc, B]

end QG.Scalar.Evaporation.TerminalOutgoingScalarOmission
