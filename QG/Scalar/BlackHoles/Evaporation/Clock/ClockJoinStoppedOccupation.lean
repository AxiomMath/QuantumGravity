import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinStoppedTimeTail
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinIndexedOccupation

/-! The exact stopped-old optical diagonal tested on contractions of the
original coherent count sector. The old time tail retains its attained
Cartesian reference discrepancy and the literal frequency defect. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 700000

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.BH.Driven
open QG.Witness QG.Recognition QG.Scalar.Records QG.Scalar.Microscopic QG.Scalar.Scattering
open QG.Scalar.Binding.PressureHardExterior
open scoped ComplexOrder ContDiff InnerProductSpace ENNReal

namespace QG.Scalar.Evaporation.ClockJoinStoppedOccupation

open ClockJoinOneParticle ClockJoinCoherentCoordinates ClockJoinOpticalBandSupport
open ClockJoinOpticalBudget ClockJoinOpticalCountSupport ClockJoinOpticalRejection
open ClockJoinIndexedOccupation ClockJoinStoppedTimeTail ClockJoinOldFlightMargin
open ClockJoinOpticalModulation ClockJoinPhysicalModulation
open private opticalIntensity_le_margin from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalBudget
open private pull_left_nonneg sandwich_nonneg from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardExterior
open private tensorGenerator_nonneg from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinTensorComparison
open private old length_pos from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOneParticle
open private openingOptical_apply openingOptical_selfAdjoint from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalRejection
open private positive_of_re_inner lineTaper_norm_le from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinHalfThreshold
open private oldFrequencyDefect_integrable earlyTail_integrable oldTimeTail_shift_ae
  taperedTimeLine frequencyTaper norm_timeFibres_squared from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOldFlightMargin
open private norm_line_squared from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.WaveLineTransport
open private physicalTaper_measurable physicalTaper_bound from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalSpeedCut
open QG.Scalar.Evaporation.ClockJoinIndexedTimeTail (taperedEnvelope)
open QG.Scalar.Evaporation.TerminalRadialPacketTail (derivativeL1)

variable {H K L : Hilbert}

/-- A split effect retains every spectator through the sum over any
complete orthonormal spectator basis. -/
theorem hasSum_pull_diag {ι : Type} (S : Split H K L) (b : HilbertBasis ι ℂ K.E)
    (A : Op H) (w : L.E) :
    HasSum (fun i => (⟪(pairWith S (b i)).adjoint w, A ((pairWith S (b i)).adjoint w)⟫_ℂ).re)
      (⟪w, S.left.pull A w⟫_ℂ).re := by
  let : Countable ι := QG.Registration.countableBasisIndex b
  obtain ⟨U, hU⟩ := totalEquiv (pairTotal S) (tensorTotal H b) (Matrix.ext fun p q => by
    rw [Matrix.gram_apply, Matrix.gram_apply]
    exact (S.inner p.1 p.2 q.1 q.2).trans (tensorInner b p.1 q.1 p.2 q.2).symm)
  have hPair (x : H.E) (y : K.E) : U (S.pair x y) = tensorVector b x y := hU (x, y)
  have hCoord (i : ι) : (pairWith S (b i)).adjoint w = U w i := by
    let P := lp.evalCLM ℂ (E := fun _ : ι => H.E) (p := 2) i
    have he : (pairWith S (b i)).adjoint = P.comp U.toLinearIsometry.toContinuousLinearMap := by
      apply onTotal (pairTotal S)
      rintro ⟨x, y⟩
      rw [pairWith_adjoint]
      change ⟪b i, y⟫_ℂ • x = U (S.pair x y) i
      rw [hPair]
      rfl
    exact DFunLike.congr_fun he w
  have hMap : U (S.left.pull A w) = amplify ι A (U w) := by
    have he : U.toLinearIsometry.toContinuousLinearMap.comp (S.left.pull A) =
        (amplify ι A).comp U.toLinearIsometry.toContinuousLinearMap := by
      apply onTotal (pairTotal S)
      rintro ⟨x, y⟩
      change U (S.left.pull A (S.pair x y)) = amplify ι A (U (S.pair x y))
      rw [S.first, hPair, hPair]
      exact lp.ext (funext fun i => (map_smul A ⟪b i, y⟫_ℂ x).symm)
    exact DFunLike.congr_fun he w
  have hInner := U.inner_map_map w (S.left.pull A w)
  rw [hMap] at hInner
  rw [← hInner]
  exact (Complex.hasSum_re (lp.hasSum_inner (U w) (amplify ι A (U w)))).congr_fun
    fun i => by rw [hCoord]; rfl

/-- Index type for the contractions against complete orthonormal
spectators, with one family for each occupied tensor leg. -/
def SpectatorIndex (H : Hilbert) : Type := (exists_hilbertBasis ℂ H.E).choose

/-- The same spectator basis is used throughout a given count decomposition. -/
def spectatorBasis (H : Hilbert) : HilbertBasis (SpectatorIndex H) ℂ H.E :=
  (exists_hilbertBasis ℂ H.E).choose_spec.choose

/-- Indices for all original one-leg fibres in an ordered count sector. -/
def FibreIndex (T : TensorModel H) : ℕ → Type
  | 0 => Empty
  | n + 1 => SpectatorIndex (T.carrier n) ⊕ (SpectatorIndex H × FibreIndex T n)

/-- Each fibre is an actual iterated contraction in the original split. -/
def countFibre (T : TensorModel H) :
    (n : ℕ) → (T.carrier n).E → FibreIndex T n → H.E
  | 0, _, i => nomatch i
  | n + 1, w, Sum.inl z => (pairWith (T.split n) (spectatorBasis (T.carrier n) z)).adjoint w
  | n + 1, w, Sum.inr (a, j) => countFibre T n
      ((pairWith (swapLegs (T.split n)) (spectatorBasis H a)).adjoint w) j

/-- The diagonal of the full second-quantized positive effect is the
sum of the actual one-body diagonals over every leg and spectator. -/
theorem hasSum_tensorGenerator_diag (T : TensorModel H) {A : Op H} (hA : 0 ≤ A)
    (n : ℕ) (w : (T.carrier n).E) :
    HasSum (fun i => (⟪countFibre T n w i, A (countFibre T n w i)⟫_ℂ).re)
      (⟪w, tensorGenerator T A n w⟫_ℂ).re := by
  induction n with
  | zero => simp [tensorGenerator, FibreIndex]
  | succ n ih =>
    let S := T.split n
    let V (a : SpectatorIndex H) :=
      (pairWith (swapLegs S) (spectatorBasis H a)).adjoint w
    let f (p : SpectatorIndex H × FibreIndex T n) :=
      (⟪countFibre T n (V p.1) p.2, A (countFibre T n (V p.1) p.2)⟫_ℂ).re
    have hInner (a : SpectatorIndex H) := ih (V a)
    have hOuter := hasSum_pull_diag (swapLegs S) (spectatorBasis H) (tensorGenerator T A n) w
    rw [show (swapLegs S).left = S.right from rfl] at hOuter
    have hSum : Summable f := (summable_prod_of_nonneg
      (show 0 ≤ f from fun p =>
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).re_inner_nonneg_right _)).mpr
      ⟨fun a => (hInner a).summable, hOuter.summable.congr (fun a => (hInner a).tsum_eq.symm)⟩
    have hRight : HasSum f (⟪w, S.right.pull (tensorGenerator T A n) w⟫_ℂ).re := by
      have he := hSum.hasSum.prod_fiberwise hInner
      simpa only [he.unique hOuter] using hSum.hasSum
    have hLeft := hasSum_pull_diag S (spectatorBasis (T.carrier n)) A w
    change HasSum (fun i => (⟪countFibre T (n + 1) w i, A (countFibre T (n + 1) w i)⟫_ℂ).re)
      (⟪w, (S.left.pull A + S.right.pull (tensorGenerator T A n)) w⟫_ℂ).re
    rw [add_apply, inner_add_right, Complex.add_re]
    exact HasSum.sum hLeft hRight


/-- The actual threshold after undoing the physical phase in a direction. -/
def stoppedThreshold (c : Constants) (s : IdleLaw.Setting) (b d : ℝ)
    (X : Space3) (dir : Angle) : ℝ :=
  r s.1 ^ (9 / 4 : ℝ) + b - ClockJoinOpticalModulation.opticalShift c.length d X dir

def shiftedEarlyTail (c : Constants) (s : IdleLaw.Setting) (b d : ℝ)
    (X : Space3) (u : CartesianCoefficients) (dir : Angle) : ℝ :=
  ∫ t in Iic (stoppedThreshold c s b d X dir),
    ‖Bplus (fun k => (openingFrequency s k : ℂ) * physicalLineFibre c u dir k) t‖ ^ 2

private theorem shiftedEarlyTail_integrable (c : Constants) (s : IdleLaw.Setting)
    (b d : ℝ) (X : Space3) (u : CartesianCoefficients) :
    Integrable (shiftedEarlyTail c s b d X u) solid :=
  (earlyTail_integrable c s (cartesianModulation d X u) _).congr
    (oldTimeTail_shift_ae c s (r s.1 ^ (9 / 4 : ℝ) + b) d X u)

/-- The original Cartesian omitted effect separates the frequency
defect and the early tail after exactly undoing the physical phase. -/
theorem cartesian_old_diag_eq (c : Constants) (s : IdleLaw.Setting) (b d : ℝ)
    (X : Space3) (u : CartesianCoefficients) :
    let v := cartesianModulation d X u
    (⟪v, (1 - cartesianOpening c s b) v⟫_ℂ).re =
      oldFrequencyDefect c s u + ∫ dir, shiftedEarlyTail c s b d X u dir ∂solid := by
  dsimp only
  rw [cartesian_smooth_omitted_after_phase (length_pos c) (openingFrequency_taper s).1
    (openingFrequency_taper s).2 _ b d X u _ (cartesianModulation_ae d X u)]
  exact integral_add (oldFrequencyDefect_integrable c s u)
    (shiftedEarlyTail_integrable c s b d X u)

private theorem oldFrequencyDefect_nonneg (c : Constants) (s : IdleLaw.Setting)
    (u : CartesianCoefficients) : 0 ≤ oldFrequencyDefect c s u := by
  apply integral_nonneg
  intro dir
  apply integral_nonneg
  intro k
  obtain ⟨h₀, h₁⟩ := (openingFrequency_taper s).2 k
  exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ h₀ h₁)) (sq_nonneg _)

private theorem oldEffect_nonneg (c : Constants) (s : IdleLaw.Setting) (b : ℝ) :
    0 ≤ 1 - openingOptical c s b := by
  apply positive_of_re_inner ((IsSelfAdjoint.one (R := Op PhysicalModes)).sub
    (openingOptical_selfAdjoint c s b))
  intro u
  rw [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun p _ => ?_
  change 0 ≤ (⟪u p, u p - openingOptical c s b u p⟫_ℂ).re
  rw [openingOptical_apply]
  change 0 ≤ (⟪u p, (1 - cartesianOpening c s b) (u p)⟫_ℂ).re
  have he := cartesian_old_diag_eq c s b 0 0 (u p)
  rw [cartesianModulation_zero] at he
  change (⟪u p, (1 - cartesianOpening c s b) (u p)⟫_ℂ).re = _ at he
  rw [he]
  exact add_nonneg (oldFrequencyDefect_nonneg c s _) (integral_nonneg fun _ =>
    integral_nonneg fun _ => sq_nonneg _)

private theorem oldTaperedTime_sub_norm_le (c : Constants) (s : IdleLaw.Setting)
    (u v : CartesianCoefficients) :
    ‖oldTaperedTime c s u - oldTaperedTime c s v‖ ≤ ‖u - v‖ := by
  let D := (lineDilation (length_pos c)).symm.toLinearIsometry
  let A := (taperedTimeLine s).comp D.toContinuousLinearMap
  let T := A.compLpL 2 solid
  have hF : ‖frequencyTaper s‖ ≤ 1 := lineTaper_norm_le _ _
  have hA : ‖A‖ ≤ 1 := by
    dsimp only [A, taperedTimeLine]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans ?_
    calc
      _ ≤ 1 * 1 * 1 := mul_le_mul
        (mul_le_mul angularLineAnalysis.toLinearIsometry.norm_toContinuousLinearMap_le hF
          (norm_nonneg _) zero_le_one) D.norm_toContinuousLinearMap_le (norm_nonneg _) (by positivity)
      _ = 1 := by norm_num
  have hT : ‖T‖ ≤ 1 := (A.norm_compLpL_le).trans hA
  let R := radialFubini solid
  change ‖T (R (radialChart u)) - T (R (radialChart v))‖ ≤ ‖u - v‖
  rw [← map_sub, ← map_sub, ← map_sub]
  exact (T.le_opNorm _).trans (by
    rw [R.norm_map, radialChart.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) hT)

/-- A stopped reference on the original physical carrier. Its tapered
time fibres have the indicated finite stopped-row synthesis in each
polarization, with the coefficients allowed to depend on angle. -/
structure StoppedReference (c : Constants) (s : IdleLaw.Setting) (ι : Type*) [Fintype ι] where
  vector : PhysicalModes.E
  profile : Component → ι → Wave
  crossing : Component → ι → ℝ
  coeff : Component → Angle → ι → ℂ
  smooth : ∀ p i, ContDiff ℝ ∞ (profile p i)
  window : ∀ p i, crossing p i ∈ stoppedCrossingWindow s
  matchesRows : ∀ p, ∀ᵐ dir ∂solid, ∀ᵐ t ∂volume,
    oldTaperedTime c s (vector p) dir t =
      ∑ i, stoppedTimeRow s (profile p i) (crossing p i) t • coeff p dir i
  coeff_integrable : ∀ p, Integrable (fun dir => ∑ i, ‖coeff p dir i‖ ^ 2) solid

variable {c : Constants} {s : IdleLaw.Setting} {ι : Type*} [Fintype ι]

private def StoppedReference.rowBudget (R : StoppedReference c s ι) (p : Component)
    (order : ℕ) (margin : ℝ) : ℝ :=
  ∑ i, (derivativeL1 (taperedEnvelope s (R.profile p i)) order / Real.sqrt (2 * Real.pi)) ^ 2 *
    (margin ^ (1 - 2 * (order : ℝ)) / (2 * (order : ℝ) - 1))

/-- The reference's early-time allowance, integrated over solid angle. -/
def StoppedReference.tailBudget (R : StoppedReference c s ι) (order : ℕ) (margin : ℝ) : ℝ :=
  ∑ p, R.rowBudget p order margin * ∫ dir, (∑ i, ‖R.coeff p dir i‖ ^ 2) ∂solid

/-- The three separately visible terms of the old omission allowance. -/
def StoppedReference.oldBudget (R : StoppedReference c s ι)
    (u : PhysicalModes.E) (order : ℕ) (margin : ℝ) : ℝ :=
  (∑ p, oldFrequencyDefect c s (u p)) +
    2 * (∑ p, ‖u p - R.vector p‖ ^ 2) + 2 * R.tailBudget order margin

private theorem integrable_line_sq (g : LineL2) : Integrable (fun t => ‖g t‖ ^ 2) :=
  (Lp.memLp g).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)

private def referenceComponent (R : StoppedReference c s ι) (p : Component) :
    CartesianCoefficients := R.vector p

private theorem shiftedEarlyTail_le_stoppedReference (R : StoppedReference c s ι)
    (p : Component) (b d : ℝ) (X : Space3) (u : CartesianCoefficients)
    {order : ℕ} (ho : 0 < order) {margin : ℝ} (hm : 0 < margin)
    (hGap : ∀ dir i, stoppedThreshold c s b d X dir + margin ≤ stoppedCenter s (R.crossing p i)) :
    (∫ dir, shiftedEarlyTail c s b d X u dir ∂solid) ≤
      2 * ‖u - referenceComponent R p‖ ^ 2 +
        2 * (R.rowBudget p order margin * ∫ dir, (∑ i, ‖R.coeff p dir i‖ ^ 2) ∂solid) := by
  let g := oldTaperedTime c s u
  let f := oldTaperedTime c s (referenceComponent R p)
  let D := R.rowBudget p order margin
  let G (dir : Angle) := ∑ i, ‖R.coeff p dir i‖ ^ 2
  have hErr : Integrable (fun dir => ‖(g - f : TimeFibres) dir‖ ^ 2) solid :=
    (Lp.memLp (g - f)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hMajor : Integrable (fun dir => 2 * ‖(g - f : TimeFibres) dir‖ ^ 2 + 2 * (D * G dir)) solid :=
    (hErr.const_mul 2).add (((R.coeff_integrable p).const_mul D).const_mul 2)
  refine (integral_mono_ae (shiftedEarlyTail_integrable c s b d X u) hMajor ?_).trans ?_
  · filter_upwards [oldTaperedTime_fibre_ae c s u, R.matchesRows p, Lp.coeFn_sub g f]
      with dir hg hf hSub
    let q := stoppedThreshold c s b d X dir
    have hDiff : IntegrableOn (fun t => ‖g dir t - f dir t‖ ^ 2) (Iic q) := by
      apply (integrable_line_sq (g dir - f dir)).integrableOn.congr_fun_ae
      exact ae_restrict_of_ae ((Lp.coeFn_sub (g dir) (f dir)).mono fun t ht =>
        congrArg (fun z : ℂ => ‖z‖ ^ 2) ht)
    have hD : (∫ t in Iic q, ‖g dir t - f dir t‖ ^ 2) ≤ ‖(g - f : TimeFibres) dir‖ ^ 2 := by
      rw [hSub, norm_line_squared]
      calc
        _ = ∫ t in Iic q, ‖(g dir - f dir : LineL2) t‖ ^ 2 := by
          apply integral_congr_ae
          exact ae_restrict_of_ae ((Lp.coeFn_sub (g dir) (f dir)).mono fun t ht =>
            congrArg (fun z : ℂ => ‖z‖ ^ 2) ht.symm)
        _ ≤ _ := setIntegral_le_integral (integrable_line_sq _) (ae_of_all _ fun _ => sq_nonneg _)
    have hR : (∫ t in Iic q, ‖f dir t‖ ^ 2) ≤ D * G dir := by
      calc
        _ = ∫ t in Iic q, ‖∑ i, stoppedTimeRow s (R.profile p i) (R.crossing p i) t •
            R.coeff p dir i‖ ^ 2 := by
          exact integral_congr_ae (ae_restrict_of_ae (hf.mono fun t ht =>
            congrArg (fun z : ℂ => ‖z‖ ^ 2) ht))
        _ ≤ _ := (stoppedTimeRows_early_sq_le Finset.univ s (R.profile p) (R.crossing p)
          (R.coeff p dir) (fun i _ => R.smooth p i)
          (fun i => (derivativeL1 (taperedEnvelope s (R.profile p i)) order / Real.sqrt (2 * Real.pi)) ^ 2 *
            (margin ^ (1 - 2 * (order : ℝ)) / (2 * (order : ℝ) - 1)))
          (fun i _ => stoppedTimeRow_early_sq_le s (R.smooth p i) ho hm (hGap dir i))).2
    have hCompare := (stoppedEarly_sq_le_of_comparison (g dir) (f dir) q
      (integrable_line_sq (g dir)).integrableOn.aestronglyMeasurable hDiff
      (integrable_line_sq (f dir)).integrableOn).2
    have he : shiftedEarlyTail c s b d X u dir = ∫ t in Iic q, ‖g dir t‖ ^ 2 := by
      exact integral_congr_ae (ae_restrict_of_ae (hg.mono fun t ht =>
        congrArg (fun z : ℂ => ‖z‖ ^ 2) ht.symm))
    rw [he]
    exact hCompare.trans (add_le_add (mul_le_mul_of_nonneg_left hD (by norm_num))
      (mul_le_mul_of_nonneg_left hR (by norm_num)))
  · rw [integral_add (hErr.const_mul _) (((R.coeff_integrable p).const_mul D).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, ← norm_timeFibres_squared]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (oldTaperedTime_sub_norm_le c s u (referenceComponent R p)) 2)
      (by norm_num)) le_rfl

/-- Old optical omission for a physically phased row, with explicit
Cartesian discrepancy from the attained stopped reference. -/
theorem oldOptical_diag_le_of_stoppedReference (R : StoppedReference c s ι)
    (b d : ℝ) (X : Space3) (u : PhysicalModes.E)
    {order : ℕ} (ho : 0 < order) {margin : ℝ} (hm : 0 < margin)
    (hGap : ∀ p dir i, stoppedThreshold c s b d X dir + margin ≤ stoppedCenter s (R.crossing p i)) :
    let v := physicalModulation d X u
    (⟪v, (1 - openingOptical c s b) v⟫_ℂ).re ≤ R.oldBudget u order margin := by
  dsimp only
  rw [PiLp.inner_apply, Complex.re_sum, StoppedReference.oldBudget, StoppedReference.tailBudget,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  change (⟪physicalModulation d X u p,
    physicalModulation d X u p - openingOptical c s b (physicalModulation d X u) p⟫_ℂ).re ≤ _
  rw [openingOptical_apply, physicalModulation_apply]
  change (⟪cartesianModulation d X (u p),
    (1 - cartesianOpening c s b) (cartesianModulation d X (u p))⟫_ℂ).re ≤ _
  refine (cartesian_old_diag_eq c s b d X (u p)).le.trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (shiftedEarlyTail_le_stoppedReference R p b d X (u p) ho hm (hGap p))


/-- The working frequency support removes exactly the frequency
defect from the stopped reference allowance. -/
theorem StoppedReference.oldBudget_eq_of_working_band (R : StoppedReference c s ι)
    (u : PhysicalModes.E) (order : ℕ) (margin : ℝ)
    (hSupport : ∀ p, let f : CartesianCoefficients := u p
      ∀ᵐ q ∂volume, frequency c q ∉ QG.Canonical.Precut.oldFrequency s → f q = 0) :
    R.oldBudget u order margin =
      2 * (∑ p, ‖u p - R.vector p‖ ^ 2) + 2 * R.tailBudget order margin := by
  unfold StoppedReference.oldBudget
  have hFreq : (∑ p, oldFrequencyDefect c s (u p)) = 0 :=
    Finset.sum_eq_zero fun p _ => oldFrequencyDefect_eq_zero c s (u p) (hSupport p)
  rw [hFreq, zero_add]

/-- Including the common free date in the phase leaves only the packing
date and the residual angular displacement in the stopped margin. -/
theorem stoppedReference_gap_free_date_eventually (c : Constants) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ j in atTop, ∀ s : IdleLaw.Setting, s.1 = j →
      κ * r j ≤ M (tag s) →
      ∀ (b m d : ℝ) (X : Space3), |m| ≤ r j → |d| ≤ r j → ‖X‖ ≤ r j →
      ∀ dir v, v ∈ stoppedCrossingWindow s →
        stoppedThreshold c s (b + m) (c.length * b + d) X dir +
          (κ / 4) * r j ^ (5 / 2 : ℝ) ≤ stoppedCenter s v := by
  filter_upwards [stoppedCenter_directionwise_gap_eventually c hκ]
    with j hj s hs hMass b m d X hm hd hX dir v hv
  have h0 : |(0 : ℝ)| ≤ r j := by simp [r]
  have hShift : ClockJoinOpticalModulation.opticalShift c.length (c.length * b + d) X dir =
      b + ClockJoinOpticalModulation.opticalShift c.length d X dir := by
    unfold ClockJoinOpticalModulation.opticalShift
    rw [add_assoc, add_div, mul_div_cancel_left₀ _ (length_pos c).ne']
  unfold stoppedThreshold
  rw [hs, hShift]
  linarith only [hj s hs hMass 0 m d X h0 hm hd hX dir v hv]

/-- The old physical component of each contracted count fibre in its
original tensor chart. -/
abbrev oldCountFibre (n : ℕ) (w : (physicalModel.carrier n).E)
    (i : FibreIndex physicalModel n) : PhysicalModes.E :=
  old (countFibre physicalModel n w i)

/-- The exact native old generator is the sum of the original old
omission effects over all old contraction fibres. -/
theorem hasSum_oldMarginGenerator_diag (c : Constants) (s : IdleLaw.Setting) (b : ℝ)
    (n : ℕ) (w : (physicalModel.carrier n).E) :
    HasSum (fun i => (⟪oldCountFibre n w i,
      (1 - openingOptical c s b) (oldCountFibre n w i)⟫_ℂ).re)
      (⟪w, oldMarginGenerator c s b n w⟫_ℂ).re := by
  apply (hasSum_tensorGenerator_diag physicalModel (sandwich_nonneg old
    (oldEffect_nonneg c s b)) n w).congr_fun
  intro i
  exact (congrArg Complex.re (sandwichEntry _ _ _ _)).symm

variable (x : Realized c) (h : QG.ScalarModel.Null.Harmonics) (s : IdleLaw.Setting)

local notation "J" => openingWaveCombine x h s

/-- The native row in the frozen physical chart, before the free and
direction-dependent phase specified for this column. -/
abbrev frozenOldFibre (d : ℝ) (X : Space3) (v : (J).total.E) (n : ℕ)
    (i : FibreIndex physicalModel n) : PhysicalModes.E :=
  (physicalModulation d X).symm (oldCountFibre n (physicalInputCoordinates x h s v n) i)

/-- The summed stopped-old price at one count, retaining the full
spectator index and the physical reference on each contraction. -/
def stoppedCountBudget (d : ℝ) (X : Space3) (v : (J).total.E) (n : ℕ)
    (R : FibreIndex physicalModel n → StoppedReference c s ι)
    (order : ℕ) (margin : ℝ) : ℝ :=
  ∑' i, (R i).oldBudget (frozenOldFibre x h s d X v n i) order margin

/-- The stopped-old row certificates bound the exact old contribution
on the original count vector. -/
theorem oldMarginGenerator_diag_le_stoppedCountBudget (b d : ℝ) (X : Space3)
    (v : (J).total.E) (n : ℕ) (R : FibreIndex physicalModel n → StoppedReference c s ι)
    {order : ℕ} (ho : 0 < order) {margin : ℝ} (hm : 0 < margin)
    (hGap : ∀ i p dir k, stoppedThreshold c s b d X dir + margin ≤ stoppedCenter s ((R i).crossing p k))
    (hSum : Summable (fun i => (R i).oldBudget (frozenOldFibre x h s d X v n i) order margin)) :
    let w := physicalInputCoordinates x h s v n
    (⟪w, oldMarginGenerator c s b n w⟫_ℂ).re ≤ stoppedCountBudget x h s d X v n R order margin := by
  dsimp only
  have hDiag := hasSum_oldMarginGenerator_diag c s b n (physicalInputCoordinates x h s v n)
  rw [← hDiag.tsum_eq]
  apply hDiag.summable.tsum_le_tsum _ hSum
  intro i
  have hBound := oldOptical_diag_le_of_stoppedReference (R i) b d X
    (frozenOldFibre x h s d X v n i) ho hm (hGap i)
  simpa only [frozenOldFibre, LinearIsometryEquiv.apply_symm_apply] using hBound

/-- The shared native count window combines the stopped old price
with the indexed live or low price on the same original column. -/
theorem packed_opticalMarginIntensity_le_of_stopped_and_new {η : Type*} [Fintype η]
    (u : η → PhysicalModes.E) (hu : Orthonormal ℂ u)
    (b m d : ℝ) (X : Space3) (v : (J).total.E) (cap : ℕ)
    (R : (n : ℕ) → FibreIndex physicalModel n → StoppedReference c s ι)
    {order : ℕ} (ho : 0 < order) {margin : ℝ} (hm : 0 < margin)
    (hGap : ∀ n ≤ cap, ∀ i p dir k,
      stoppedThreshold c s (b + m) d X dir + margin ≤ stoppedCenter s ((R n i).crossing p k))
    (hSum : ∀ n ≤ cap, Summable
      (fun i => (R n i).oldBudget (frozenOldFibre x h s d X v n i) order margin))
    {B : ℝ} (hB : 0 ≤ B)
    (hModes : (∑ i, (⟪u i, openingOptical c s (b - m) (u i)⟫_ℂ).re) ≤ B)
    (hNew : ∀ n ≤ cap, NewOccupies u n (physicalInputCoordinates x h s v n)) :
    (∑ n ∈ Finset.range (cap + 1), (16 * (n : ℝ)) * opticalMarginIntensity x h s b m v n) ≤
      (∑ n ∈ Finset.range (cap + 1), (16 * (n : ℝ)) *
        stoppedCountBudget x h s d X v n (R n) order margin) + (16 * (cap : ℝ) ^ 2 * B) * ‖v‖ ^ 2 := by
  refine (packed_opticalMarginIntensity_le_of_newOccupies x h s u hu b m hB hModes v cap hNew).trans
    (add_le_add ?_ le_rfl)
  refine Finset.sum_le_sum fun n hn => ?_
  have hn' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  exact mul_le_mul_of_nonneg_left (oldMarginGenerator_diag_le_stoppedCountBudget x h s (b + m)
    d X v n (R n) ho hm (hGap n hn') (hSum n hn')) (by positivity)

/-- The literal shifted age pair and weight used by the packed read
are bounded by the combined price on the shifted native section. -/
theorem packed_read_shift_le_of_stopped_and_new {η : Type*} [Fintype η]
    (u : η → PhysicalModes.E) (hu : Orthonormal ℂ u)
    (t δ m d : ℝ) (X : Space3) (sectionAt : ℝ → (J).total.E) (cap : ℕ)
    (R : (n : ℕ) → FibreIndex physicalModel n → StoppedReference c s ι)
    {order : ℕ} (ho : 0 < order) {margin : ℝ} (hm : 0 < margin)
    (hδ : |δ| ≤ m)
    (hGap : ∀ n ≤ cap, ∀ i p dir k,
      stoppedThreshold c s (t - δ - opens s + m) d X dir + margin ≤
        stoppedCenter s ((R n i).crossing p k))
    (hSum : ∀ n ≤ cap, Summable
      (fun i => (R n i).oldBudget (frozenOldFibre x h s d X (sectionAt (t - δ)) n i) order margin))
    {B : ℝ} (hB : 0 ≤ B)
    (hModes : (∑ i, (⟪u i, openingOptical c s (t - δ - opens s - m) (u i)⟫_ℂ).re) ≤ B)
    (hNew : ∀ n ≤ cap, NewOccupies u n (physicalInputCoordinates x h s (sectionAt (t - δ)) n)) :
    (∑ n ∈ Finset.range (cap + 1), (8 * (n : ℝ)) *
      opticalIntensity x h s (t - opens s - δ) (t - opens s) (sectionAt (t - δ)) n) ≤
      (∑ n ∈ Finset.range (cap + 1), (16 * (n : ℝ)) *
        stoppedCountBudget x h s d X (sectionAt (t - δ)) n (R n) order margin) +
        (16 * (cap : ℝ) ^ 2 * B) * ‖sectionAt (t - δ)‖ ^ 2 := by
  let b := t - δ - opens s
  have hm0 : 0 ≤ m := (abs_nonneg δ).trans hδ
  have ha : t - opens s - δ ∈ Icc (b - m) (b + m) := by
    constructor <;> dsimp [b] <;> linarith only [hm0]
  have hb : t - opens s ∈ Icc (b - m) (b + m) := by
    obtain ⟨hLo, hHi⟩ := abs_le.mp hδ
    constructor <;> dsimp [b] <;> linarith only [hLo, hHi]
  refine le_trans ?_ (packed_opticalMarginIntensity_le_of_stopped_and_new x h s u hu b m d X
    (sectionAt (t - δ)) cap R ho hm hGap hSum hB hModes hNew)
  refine Finset.sum_le_sum fun n _ => ?_
  exact (mul_le_mul_of_nonneg_left (opticalIntensity_le_margin x h s ha hb (sectionAt (t - δ)) n)
    (by positivity : 0 ≤ 8 * (n : ℝ))).trans_eq (by ring)

end QG.Scalar.Evaporation.ClockJoinStoppedOccupation
