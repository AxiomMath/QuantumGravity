import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOutgoingScalarOmission
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterPolar

/-! The outgoing scalar inner margin with the two signed distances kept
under the spatial Fourier transform. For the Volume V detector interval
the distance gap on the inner ball is at least one quarter of the
five-halves power of the scale. The integrated scalar budget pays at
most twelve additional powers of the scale for the inner volume factors.
Rapid decay requires an order-dependent uniform bound on the displayed
angular-taper derivative allowance times the source L¹ mass, with a
per-derivative exponent strictly below five halves. -/

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Classical ComplexConjugate ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition
open QG.ScalarModel.BH.Driven (Bplus)

namespace QG.Scalar.Evaporation.TerminalOutgoingScalarInnerMargin

open TerminalActualShearIntegratedJets TerminalActualShearSymbol TerminalContractedPhase
open TerminalContractedShell TerminalInnerLocalization TerminalModePotentials
open TerminalOuterSymbolBudget TerminalOutgoingScalarOmission TerminalOutgoingScalarSymbolRates
open TerminalRadialPacketTail TerminalTaperDerivatives
open TerminalOuterLocalization (cartesianSymbol cartesianPhase)
open TerminalRadialWindow (Taper)

open private outgoingCutWindow outgoingCutWindow_closed outgoingCutWindow_bounds
  jet_add_const scalarOutgoingSpectrum_smooth from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearIntegratedJets
open private scalarAngularBudget_nonneg scalarOutgoingAngularSymbol_smoothAt
  scalarOutgoingAngularSymbol_jet_le from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOutgoingScalarSymbolRates
open private translatedTriple_apply contractedModeTerm_fubini signedRadialCoefficient_integrable
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedPhase
open private directionalJet_mul_le from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets
open private scalarOutgoingSpectrum_compact margin_measurable from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOutgoingScalarOmission
open private iteratedDeriv_ofReal_local from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTaperDerivatives
open private norm_signedRadialCoefficient from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOutgoingDistanceJets
open private smooth_of_smooth_on_tsupport from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterLocalization
open private iteratedDeriv_zero_off_tsupport iteratedDeriv_integrable from
  QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCauchySymbolBounds

private def translatedAngular {c : Constants} (A : Shear c) (H : Harmonics)
    (m : ModeIndex) (j : Component) (q : Plane) : ℂ :=
  scalarOutgoingAngularSymbol A H m j (q.1 - q.2,q.2)

private def scalarSymbol {c : Constants} (A : Shear c) (T : Taper) (H : Harmonics)
    (m : ModeIndex) (j : Component) (q : Plane) : ℂ :=
  cartesianSymbol T (fun y => translatedAngular A H m j (y,q.2)) (fun _ => 1) q.1

private theorem scalarSymbol_eq {c : Constants} (A : Shear c) (T : Taper) (H : Harmonics)
    (m : ModeIndex) (j : Component) (y p : Space3) :
    scalarSymbol A T H m j (y,p) =
      translatedAngular A H m j (y,p) * cartesianTaper T y := by
  simp [scalarSymbol, cartesianSymbol, cartesianTaper, mul_comm, mul_div_assoc]

private theorem scalarSymbol_mem_window {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (T : Taper) (H : Harmonics) (m : ModeIndex)
    {t : ℝ} (ht : 0 < t) (hBand : tsupport T.χ ⊆ Ici t)
    (j : Component) {y p : Space3} (h : scalarSymbol A T H m j (y,p) ≠ 0) :
    (y-p,p) ∈ outgoingCutWindow t := by
  have hχ : T.χ ‖y‖ ≠ 0 := by
    intro hz
    exact h (by simp [scalarSymbol, cartesianSymbol, hz])
  have hty : t ≤ ‖y‖ := hBand (subset_tsupport _ (Function.mem_support.mpr hχ))
  have hcut : A.cut.weight (translatedTriple (y,p)) ≠ 0 := by
    intro hz
    apply h
    rw [scalarSymbol_eq]
    simp [translatedAngular, scalarOutgoingAngularSymbol, hK, sub_add_cancel,
      actualSymbol_zero_of_cut_zero c A.cut hz]
  have hLeg : t ≤ ‖translatedTriple (y,p) 0‖ := by
    simpa [translatedTriple_apply] using hty
  refine ⟨by simpa only [sub_add_cancel] using hty, fun i => ?_⟩
  have hi := dyadicWeight_frequency_band ht hLeg hcut i
  simpa only [sub_add_cancel] using ⟨hi.1.le, hi.2.le⟩

private theorem scalarSymbol_slice {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (T : Taper) (hT : ContDiff ℝ ∞ T.χ)
    (H : Harmonics) (m : ModeIndex) {t : ℝ} (ht : 0 < t) (hBand : tsupport T.χ ⊆ Ici t)
    (j : Component) (p : Space3) :
    let B := fun y => scalarSymbol A T H m j (y,p)
    ContDiff ℝ ∞ B ∧ HasCompactSupport B := by
  let B := fun y => scalarSymbol A T H m j (y,p)
  have hW : tsupport B ⊆ (fun y : Space3 => (y-p,p)) ⁻¹' outgoingCutWindow t := by
    apply closure_minimal _ (outgoingCutWindow_closed t |>.preimage
      ((continuous_id.sub continuous_const).prodMk continuous_const))
    exact fun _ hy => scalarSymbol_mem_window hK T H m ht hBand j (Function.mem_support.mp hy)
  constructor
  · apply smooth_of_smooth_on_tsupport
    intro y hy
    have hWin := hW hy
    have hPos : t ≤ ‖y‖ := by
      have h := (outgoingCutWindow_bounds hWin).2.2.1
      simpa only [sub_add_cancel] using h
    have hY : y ≠ 0 := norm_pos_iff.mp (ht.trans_le hPos)
    change ContDiffAt ℝ ∞ B y
    rw [show B = fun y => translatedAngular A H m j (y,p) * cartesianTaper T y from
      funext fun y => scalarSymbol_eq A T H m j y p]
    refine (ContDiffAt.comp (g := fun k => scalarOutgoingAngularSymbol A H m j (k,p)) y
      (scalarOutgoingAngularSymbol_smoothAt hK H m ht hWin j)
      (contDiffAt_id.sub contDiffAt_const)).mul ?_
    exact ((Complex.ofRealCLM.contDiff.comp hT).contDiffAt.comp y (contDiffAt_norm ℝ hY)).div_const _
  · apply (isCompact_closedBall (0 : Space3) 2).of_isClosed_subset isClosed_closure
    intro y hy
    have h := (outgoingCutWindow_bounds (hW hy)).2.2.2
    simpa only [mem_closedBall, dist_zero_right, sub_add_cancel] using h

private theorem phaseGap_abs_lower (b : Bool) (d : ℝ) (x : Space3) (ang : Angle) :
    |d| - ‖x‖ ≤ |phaseGap (if b then d else -d) x ang| := by
  have hinner : |⟪x, (ang : Space3)⟫_ℝ| ≤ ‖x‖ := by
    simpa only [show ‖(ang : Space3)‖ = 1 by simp, mul_one] using abs_real_inner_le_norm x (ang : Space3)
  have h := abs_sub_abs_le_abs_sub (if b then d else -d) ⟪x, (ang : Space3)⟫_ℝ
  have he : |(if b then d else -d)| = |d| := by cases b <;> simp
  rw [he] at h
  exact (sub_le_sub_left hinner _).trans h

private def radialPhysical (G : Space3 → ℂ) (ang : Angle) (r : ℝ) : ℂ :=
  (r : ℂ) ^ 2 * G (r • (ang : Space3))

private theorem modeTerm_norm_eq_radial (T : Taper) (G : Plane → ℂ)
    (hBand : tsupport T.χ ⊆ Ioi 0) (p : Space3)
    (hB : Continuous (cartesianSymbol T (fun y => G (y,p)) (fun _ => 1)))
    (hc : HasCompactSupport (cartesianSymbol T (fun y => G (y,p)) (fun _ => 1)))
    (b : Bool) (d : ℝ) (x : Space3) :
    ‖partialPosition (contractedModeTerm
      (fun q => cartesianSymbol T (fun y => G (y,q.2)) (fun _ => 1) q.1) b d) (x,p)‖ =
      ‖positionWave T (radialPhysical (fun y => G (y,p))) (fun _ _ => 1)
        (if b then d else -d) x‖ := by
  unfold radialPhysical
  rw [← TerminalOuterLocalization.positionWave_eq_inner T _ _ hBand hB hc,
    partialPosition_contractedModeTerm, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  congr 1
  rw [TerminalOuterLocalization.positionWave, Complex.real_smul]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    simp only [cartesianPhase, cis, real_inner_comm x y, mul_comm Complex.I]

private theorem modeTerm_norm_le_gap (T : Taper) (G : Plane → ℂ)
    (hBand : tsupport T.χ ⊆ Ioi 0) (p : Space3)
    (hB : Continuous (cartesianSymbol T (fun y => G (y,p)) (fun _ => 1)))
    (hc : HasCompactSupport (cartesianSymbol T (fun y => G (y,p)) (fun _ => 1)))
    (b : Bool) (d : ℝ) (x : Space3) (n : ℕ)
    (hGap : 0 < |d| - ‖x‖) {L : ℝ}
    (hRad : ∀ ang, ContDiff ℝ ∞ (radialSymbol T (radialPhysical (fun y => G (y,p))) (fun _ _ => 1) ang))
    (hComp : ∀ ang, HasCompactSupport (radialSymbol T (radialPhysical (fun y => G (y,p))) (fun _ _ => 1) ang))
    (hDeriv : ∀ ang, derivativeL1 (radialSymbol T (radialPhysical (fun y => G (y,p))) (fun _ _ => 1) ang) n ≤
      Real.sqrt (2 * Real.pi) * L) :
    ‖partialPosition (contractedModeTerm
      (fun q => cartesianSymbol T (fun y => G (y,q.2)) (fun _ => 1) q.1) b d) (x,p)‖ ≤
      (2 * Real.pi) ^ (-3 / 2 : ℝ) * solid.real univ * L / (|d| - ‖x‖) ^ n := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let J := radialSymbol T (radialPhysical (fun y => G (y,p))) (fun _ _ => 1)
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hpoint (ang : Angle) :
      ‖Bplus (J ang) (-phaseGap (if b then d else -d) x ang)‖ ≤ L / (|d| - ‖x‖) ^ n := by
    have h := Bplus_weight_norm_le (hRad ang) (hComp ang) n (-phaseGap (if b then d else -d) x ang)
    rw [abs_neg] at h
    apply (le_div_iff₀ (pow_pos hGap n)).mpr
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hGap.le (phaseGap_abs_lower b d x ang) n)
      (norm_nonneg _)).trans (h.trans ?_)
    exact (div_le_iff₀ hs).mpr (by simpa only [mul_comm] using hDeriv ang)
  rw [modeTerm_norm_eq_radial T G hBand p hB hc, positionWave, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le_const (.of_forall hpoint)) (by positivity)).trans_eq ?_
  ring

/-- Derivative allowances for the radial Jacobian on the positive
Cartesian support, where the retained radius is at most two. -/
def radialJacobianBudget (n : ℕ) : ℝ := (Nat.descFactorial 2 n : ℝ) * 2 ^ (2 - n)

private theorem radialJacobianBudget_nonneg (n : ℕ) : 0 ≤ radialJacobianBudget n := by
  unfold radialJacobianBudget
  positivity

private theorem iteratedDeriv_affine (F : Space3 → ℂ) (ang p : Space3) (r : ℝ) (n : ℕ)
    (hf : ContDiffAt ℝ ∞ F (r • ang - p)) :
    iteratedDeriv n (fun z : ℝ => F (z • ang - p)) r =
      directionalJet ang n F (r • ang - p) := by
  rw [directionalJet_eq_iteratedDeriv ang _ n hf]
  have he : (fun t : ℝ => F (r • ang - p + t • ang)) =
      fun t : ℝ => (fun z : ℝ => F (z • ang - p)) (r + t) := by
    funext t
    change F (r • ang - p + t • ang) = F ((r + t) • ang - p)
    rw [add_smul, sub_add_eq_add_sub]
  rw [he]
  simpa only [add_zero] using
    (congrFun (iteratedDeriv_comp_const_add n (fun z : ℝ => F (z • ang - p)) r) 0).symm

private theorem scalarRadial_eq_locally {c : Constants} (A : Shear c) (T : Taper)
    (H : Harmonics) (m : ModeIndex) (j : Component) (p : Space3) (ang : Angle)
    {r : ℝ} (hr : 0 < r) :
    radialSymbol T (radialPhysical (fun y => translatedAngular A H m j (y,p))) (fun _ _ => 1) ang
    =ᶠ[𝓝 r] (fun z : ℝ => (Real.sqrt (2 * Real.pi) : ℂ) *
      ((z : ℂ) ^ 2 * scalarSymbol A T H m j (z • (ang : Space3),p))) := by
  filter_upwards [Ioi_mem_nhds hr] with z hz
  have hs : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hnorm : ‖z • (ang : Space3)‖ = z := by
    rw [norm_smul, show ‖(ang : Space3)‖ = 1 by simp, mul_one, Real.norm_of_nonneg hz.le]
  simp only [radialSymbol, radialPhysical, scalarSymbol, cartesianSymbol, hnorm, mul_one]
  field_simp

private theorem scalarRadial_support {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (T : Taper) (H : Harmonics) (m : ModeIndex)
    {t : ℝ} (ht : 0 < t) (hBand : tsupport T.χ ⊆ Ici t)
    (j : Component) (p : Space3) (ang : Angle) :
    let J := radialSymbol T (radialPhysical (fun y => translatedAngular A H m j (y,p))) (fun _ _ => 1) ang
    tsupport J ⊆ Icc t 2 ∩ (fun z : ℝ => (z • (ang : Space3) - p,p)) ⁻¹' outgoingCutWindow t := by
  let J := radialSymbol T (radialPhysical (fun y => translatedAngular A H m j (y,p))) (fun _ _ => 1) ang
  have hClosed := outgoingCutWindow_closed t |>.preimage
    (((continuous_id.smul continuous_const).sub continuous_const).prodMk continuous_const :
      Continuous (fun z : ℝ => (z • (ang : Space3) - p,p)))
  apply closure_minimal _ (isClosed_Icc.inter hClosed)
  intro r hr
  have hne := Function.mem_support.mp hr
  have hχ : T.χ r ≠ 0 := by
    intro hz
    exact hne (by simp [radialSymbol, hz])
  have htr : t ≤ r := hBand (subset_tsupport _ (Function.mem_support.mpr hχ))
  have hr₀ := ht.trans_le htr
  have hs : scalarSymbol A T H m j (r • (ang : Space3),p) ≠ 0 := by
    intro hz
    apply hne
    rw [(scalarRadial_eq_locally A T H m j p ang hr₀).eq_of_nhds, hz, mul_zero, mul_zero]
  have hw := scalarSymbol_mem_window hK T H m ht hBand j hs
  have hh := (outgoingCutWindow_bounds hw).2.2.2
  rw [sub_add_cancel, norm_smul, show ‖(ang : Space3)‖ = 1 by simp, mul_one,
    Real.norm_of_nonneg hr₀.le] at hh
  exact ⟨⟨htr, hh⟩, hw⟩

private theorem scalarRadial_smooth {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (T : Taper) (hT : ContDiff ℝ ∞ T.χ)
    (H : Harmonics) (m : ModeIndex) {t : ℝ} (ht : 0 < t) (hBand : tsupport T.χ ⊆ Ici t)
    (j : Component) (p : Space3) (ang : Angle) :
    ContDiff ℝ ∞ (radialSymbol T (radialPhysical (fun y => translatedAngular A H m j (y,p))) (fun _ _ => 1) ang) := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  by_cases hr : 0 < r
  · have hB := (scalarSymbol_slice hK T hT H m ht hBand j p).1
    have hR : ContDiff ℝ ∞ (fun r : ℝ => (r : ℂ) ^ 2) := Complex.ofRealCLM.contDiff.pow _
    have hC : ContDiff ℝ ∞ (fun r : ℝ => scalarSymbol A T H m j (r • (ang : Space3),p)) :=
      hB.comp (contDiff_id.smul contDiff_const)
    exact (contDiff_const.mul (hR.mul hC)).contDiffAt.congr_of_eventuallyEq
      (scalarRadial_eq_locally A T H m j p ang hr)
  · have he : radialSymbol T (radialPhysical (fun y => translatedAngular A H m j (y,p))) (fun _ _ => 1) ang
        =ᶠ[𝓝 r] (fun _ => (0 : ℂ)) := by
      filter_upwards [Iio_mem_nhds (show r < t from (le_of_not_gt hr).trans_lt ht)] with z hz
      have hχ := image_eq_zero_of_notMem_tsupport (f := T.χ) (fun hs => (not_le_of_gt (show z < t from hz)) (hBand hs))
      simp [radialSymbol, hχ]
    exact contDiffAt_const.congr_of_eventuallyEq he

private theorem scalarRadial_budget {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (T : Taper) (hT : ContDiff ℝ ∞ T.χ)
    (H : Harmonics) (m : ModeIndex) {t : ℝ} (ht : 0 < t) (hBand : tsupport T.χ ⊆ Ici t)
    (P : ℕ → ℝ) (hP : ScalarTaperJetBudget T t P)
    (K : ℕ → ℝ) (hK₀ : ∀ n, 0 ≤ K n)
    (hAngular : ∀ (k p u : Space3) (j : Component) (n : ℕ),
      (k,p) ∈ outgoingCutWindow t → ‖u‖ = 1 →
        ‖directionalJet u n (fun l => scalarOutgoingAngularSymbol A H m j (l,p)) k‖ ≤
          scalarAngularBudget K t n)
    (j : Component) (p : Space3) (ang : Angle) (n : ℕ) :
    let J := radialSymbol T (radialPhysical (fun y => translatedAngular A H m j (y,p))) (fun _ _ => 1) ang
    let B := leibnizConstant (scalarAngularBudget K t) P
    derivativeL1 J n ≤ Real.sqrt (2 * Real.pi) * (2 * leibnizConstant radialJacobianBudget B n) := by
  let J := radialSymbol T (radialPhysical (fun y => translatedAngular A H m j (y,p))) (fun _ _ => 1) ang
  let B := leibnizConstant (scalarAngularBudget K t) P
  let L := fun z : ℝ => scalarSymbol A T H m j (z • (ang : Space3),p)
  have hJ : ContDiff ℝ ∞ J := scalarRadial_smooth hK T hT H m ht hBand j p ang
  have hSupp := scalarRadial_support hK T H m ht hBand j p ang
  have hComp : HasCompactSupport J := isCompact_Icc.of_isClosed_subset isClosed_closure
    (fun r hr => (hSupp hr).1)
  have hCartesian := (scalarSymbol_slice hK T hT H m ht hBand j p).1
  have hL : ContDiff ℝ ∞ L := hCartesian.comp (contDiff_id.smul contDiff_const)
  have hKp := scalarAngularBudget_nonneg hK₀ ht
  have hB := leibnizConstant_nonneg hKp hP.1
  have hJu (r : ℝ) (hr : r ∈ tsupport J) (i : ℕ) : ‖iteratedDeriv i L r‖ ≤ B i := by
    let f := fun k : Space3 => scalarOutgoingAngularSymbol A H m j (k,p)
    let g := fun k : Space3 => cartesianTaper T (k+p)
    let u := (ang : Space3)
    let k := r • u - p
    have hWin : (k,p) ∈ outgoingCutWindow t := (hSupp hr).2
    have hY : ‖k+p‖ ∈ Icc t 2 := (outgoingCutWindow_bounds hWin).2.2
    have hk₀ := norm_pos_iff.mp (ht.trans_le hY.1)
    have hF := scalarOutgoingAngularSymbol_smoothAt hK H m ht hWin j
    have hG₀ : ContDiffAt ℝ ∞ (cartesianTaper T) (k+p) :=
      ((Complex.ofRealCLM.contDiff.comp hT).contDiffAt.comp (k+p) (contDiffAt_norm ℝ hk₀)).div_const _
    have hG : ContDiffAt ℝ ∞ g k := ContDiffAt.comp (g := cartesianTaper T) k hG₀
      (contDiffAt_id.add contDiffAt_const)
    have hU : ‖u‖ = 1 := by simp [u]
    have he : L = fun z => f (z • u - p) * g (z • u - p) := by
      funext z
      simp only [L, f, g, u, scalarSymbol_eq, translatedAngular, sub_add_cancel]
    rw [he, iteratedDeriv_affine (fun k => f k * g k) u p r i (hF.mul hG)]
    simpa only [B, one_pow, mul_one] using directionalJet_mul_le u k i hF hG
      zero_le_one hKp (fun l => by simpa only [one_pow, mul_one] using hAngular k p u j l hWin hU)
      (fun l => by
        rw [one_pow, mul_one, show directionalJet u l g k =
          directionalJet u l (cartesianTaper T) (k+p) from jet_add_const u k p l hG₀]
        exact hP.2 (k+p) u l hY hU)
  have hpoint (r : ℝ) : ‖iteratedDeriv n J r‖ ≤
      Real.sqrt (2 * Real.pi) * leibnizConstant radialJacobianBudget B n := by
    by_cases hr : r ∈ tsupport J
    · have hR := ht.trans_le (hSupp hr).1.1
      have hR₂ := (hSupp hr).1.2
      have hL' : ContDiffAt ℝ (n : ℕ∞ω) L r := hL.contDiffAt.of_le (by simp)
      have hQ : ContDiff ℝ ∞ (fun r : ℝ => (r : ℂ) ^ 2) := Complex.ofRealCLM.contDiff.pow _
      have hQ' : ContDiffAt ℝ (n : ℕ∞ω) (fun r : ℝ => (r : ℂ) ^ 2) r :=
        hQ.contDiffAt.of_le (by simp)
      rw [(scalarRadial_eq_locally A T H m j p ang hR).iteratedDeriv_eq (n := n),
        iteratedDeriv_const_mul _ (hQ'.mul hL'), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), iteratedDeriv_fun_mul hQ' hL']
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      have hQbound : ‖iteratedDeriv i (fun r : ℝ => (r : ℂ) ^ 2) r‖ ≤ radialJacobianBudget i := by
        rw [show (fun r : ℝ => (r : ℂ) ^ 2) = (fun r : ℝ => ((r ^ 2 : ℝ) : ℂ)) by
          funext r
          push_cast
          rfl, iteratedDeriv_ofReal_local (f := fun r : ℝ => r ^ 2) (contDiffAt_id.pow 2) i, Complex.norm_real,
          iteratedDeriv_pow, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), norm_pow,
          Real.norm_of_nonneg hR.le]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hR₂ _) (Nat.cast_nonneg _)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hQbound (Nat.cast_nonneg _)) (hJu r hr _)
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (radialJacobianBudget_nonneg _))
    · rw [iteratedDeriv_zero_off_tsupport hr, norm_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (leibnizConstant_nonneg radialJacobianBudget_nonneg hB _)
  have hZero (r : ℝ) (hr : r ∉ Icc (0 : ℝ) 2) : ‖iteratedDeriv n J r‖ = 0 := by
    rw [iteratedDeriv_zero_off_tsupport (fun h => hr ⟨ht.le.trans (hSupp h).1.1, (hSupp h).1.2⟩), norm_zero]
  change (∫ r, ‖iteratedDeriv n J r‖) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hZero]
  have hFin : (volume : Measure ℝ) (Icc 0 2) < ⊤ := isCompact_Icc.measure_lt_top
  have hI : IntegrableOn (fun r => ‖iteratedDeriv n J r‖) (Icc (0 : ℝ) 2) :=
    (iteratedDeriv_integrable hJ hComp n).integrableOn
  refine (setIntegral_mono_on hI (integrableOn_const hFin.ne) measurableSet_Icc (fun r _ => hpoint r)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem scalarPartialPosition_eq_signed_integrals {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (T : Taper) (hT : ContDiff ℝ ∞ T.χ)
    (H : Harmonics) (m : ModeIndex) {t : ℝ} (ht : 0 < t) (hBand : tsupport T.χ ⊆ Ici t)
    {s : Set ℝ} {a : ℝ → ℂ} (ha : IntegrableOn a s) (imaginary : Bool)
    (j : Component) (x p : Space3) :
    let B := scalarSymbol A T H m j
    let F := scalarOutgoingSpectrum A T s H m a imaginary j
    partialPosition F (x,p) =
      (∫ d in s, conj (signedRadialCoefficient m imaginary false (a d)) *
        partialPosition (contractedModeTerm B false d) (x,p)) +
      (∫ d in s, conj (signedRadialCoefficient m imaginary true (a d)) *
        partialPosition (contractedModeTerm B true d) (x,p)) := by
  let B := scalarSymbol A T H m j
  let F := scalarOutgoingSpectrum A T s H m a imaginary j
  let z := fun b d => conj (signedRadialCoefficient m imaginary b (a d))
  have hz (b : Bool) : IntegrableOn (z b) s :=
    signedRadialCoefficient_integrable m imaginary b ha
  obtain ⟨hB, hc⟩ := scalarSymbol_slice hK T hT H m ht hBand j p
  have hm := measurePreserving_add_right (volume : Measure Space3) p
  have hMap : Integrable (fun y => B (y,p)) (Measure.map (fun k => k + p) volume) := by
    rw [hm.map_eq]
    exact hB.continuous.integrable_of_hasCompactSupport hc
  have hInt : Integrable (fun k => B (k+p,p)) := hMap.comp_measurable hm.measurable
  have hf (b : Bool) := contractedModeTerm_fubini B b (hz b) x p hInt
  have hF (k : Space3) : F (k,p) =
      (∫ d in s, z false d * contractedModeTerm B false d (k,p)) +
      (∫ d in s, z true d * contractedModeTerm B true d (k,p)) := by
    change scalarOutgoingSpectrum A T s H m a imaginary j (k,p) = _
    rw [scalarOutgoingSpectrum_factor, mul_add]
    have hB' : scalarOutgoingAngularSymbol A H m j (k,p) * cartesianTaper T (k+p) = B (k+p,p) := by
      change _ = scalarSymbol A T H m j (k+p,p)
      rw [scalarSymbol_eq]
      simp only [translatedAngular, add_sub_cancel_right]
    rw [hB']
    have hTerm (b : Bool) : B (k+p,p) * distanceSpectrum s m imaginary b a ‖k+p‖ =
        ∫ d in s, z b d * contractedModeTerm B b d (k,p) := by
      rw [distanceSpectrum, ← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun d => by simp only [z, contractedModeTerm]; ring
    rw [hTerm false, hTerm true]
  change partialPosition F (x,p) = _
  rw [partialPosition_integral]
  simp_rw [hF, mul_add]
  rw [integral_add (hf false).1 (hf true).1, smul_add, (hf false).2, (hf true).2]

/-- The source-dependent inverse gap against the signed phases on a
single inner spatial point. -/
def distanceGapWeight (s : Set ℝ) (a : ℝ → ℂ) (x : Space3) (n : ℕ) : ℝ :=
  ∫ d in s, ‖a d‖ / (|d| - ‖x‖) ^ n

private theorem distanceGapWeight_bound {s : Set ℝ} (hs : MeasurableSet s)
    {a : ℝ → ℂ} (ha : IntegrableOn a s) (x : Space3) (n : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hGap : ∀ d ∈ s, δ ≤ |d| - ‖x‖) :
    IntegrableOn (fun d => ‖a d‖ / (|d| - ‖x‖) ^ n) s ∧
      distanceGapWeight s a x n ≤ (∫ d in s, ‖a d‖) / δ ^ n := by
  have hPoint : ∀ᵐ d ∂volume.restrict s, ‖a d‖ / (|d| - ‖x‖) ^ n ≤ ‖a d‖ / δ ^ n := by
    filter_upwards [ae_restrict_mem hs] with d hd
    exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hδ n)
      (pow_le_pow_left₀ hδ.le (hGap d hd) n)
  have hNonneg : ∀ᵐ d ∂volume.restrict s, 0 ≤ ‖a d‖ / (|d| - ‖x‖) ^ n := by
    filter_upwards [ae_restrict_mem hs] with d hd
    exact div_nonneg (norm_nonneg _) (pow_nonneg (hδ.le.trans (hGap d hd)) _)
  have hm : AEStronglyMeasurable (fun d => ‖a d‖ / (|d| - ‖x‖) ^ n) (volume.restrict s) :=
    (ha.aestronglyMeasurable.norm.aemeasurable.div
      ((continuous_abs.sub continuous_const).pow n).measurable.aemeasurable).aestronglyMeasurable
  have hMaj := ha.norm.div_const (δ ^ n)
  have hI := hMaj.mono' hm (hPoint.mp (hNonneg.mono fun d hd he => by rwa [Real.norm_of_nonneg hd]))
  exact ⟨hI, (integral_mono_ae hI hMaj hPoint).trans_eq (integral_div _ _)⟩

/-- The scalar spectral symbol with both signed distance integrals left in
the inner spatial estimate. Each divisor is the actual lower phase gap. -/
theorem scalarOutgoingSpectrum_inner_pointwise_of_angular_budget
    {c : Constants} {A : Shear c} (hK : A.K = actualSymbol c A.cut) (H : Harmonics) (m : ModeIndex)
    (K : ℕ → ℝ) (hK₀ : ∀ n, 0 ≤ K n)
    (hAng : ∀ {t : ℝ}, 0 < t → ∀ (k p u : Space3) (j : Component) (n : ℕ),
      (k,p) ∈ outgoingCutWindow t → ‖u‖ = 1 →
      ‖directionalJet u n (fun l => scalarOutgoingAngularSymbol A H m j (l,p)) k‖ ≤
        scalarAngularBudget K t n) :
      ∀ (T : Taper), ContDiff ℝ ∞ T.χ → ∀ {t : ℝ}, 0 < t → tsupport T.χ ⊆ Ici t →
      ∀ (P : ℕ → ℝ), ScalarTaperJetBudget T t P →
      ∀ {s : Set ℝ}, MeasurableSet s → ∀ {a : ℝ → ℂ}, IntegrableOn a s →
      ∀ (imaginary : Bool) (j : Component) (x p : Space3) (n : ℕ) {δ : ℝ},
      0 < δ → (∀ d ∈ s, δ ≤ |d| - ‖x‖) →
      let F := scalarOutgoingSpectrum A T s H m a imaginary j
      let B := leibnizConstant (scalarAngularBudget K t) P
      ‖partialPosition F (x,p)‖ ≤ (2 * Real.pi) ^ (-3 / 2 : ℝ) * solid.real univ *
        (2 * leibnizConstant radialJacobianBudget B n) * distanceGapWeight s a x n := by
  intro T hT t ht hBand P hP s hs a ha imaginary j x p n δ hδ hGap
  let B := leibnizConstant (scalarAngularBudget K t) P
  let L := (2 * Real.pi) ^ (-3 / 2 : ℝ) * solid.real univ * (2 * leibnizConstant radialJacobianBudget B n)
  let F := scalarOutgoingSpectrum A T s H m a imaginary j
  let G := scalarSymbol A T H m j
  let z := fun b d => conj (signedRadialCoefficient m imaginary b (a d))
  obtain ⟨hB, hComp⟩ := scalarSymbol_slice hK T hT H m ht hBand j p
  have hTerm (b : Bool) (d : ℝ) (hd : d ∈ s) :
      ‖partialPosition (contractedModeTerm G b d) (x,p)‖ ≤ L / (|d| - ‖x‖) ^ n :=
    modeTerm_norm_le_gap T (translatedAngular A H m j)
      (fun y hy => ht.trans_le (hBand hy)) p hB.continuous hComp b d x n (hδ.trans_le (hGap d hd))
      (fun ang => scalarRadial_smooth hK T hT H m ht hBand j p ang)
      (fun ang => isCompact_Icc.of_isClosed_subset isClosed_closure
        (fun r hr => (scalarRadial_support hK T H m ht hBand j p ang hr).1))
      (fun ang => scalarRadial_budget hK T hT H m ht hBand P hP K hK₀ (hAng ht) j p ang n)
  have hW := (distanceGapWeight_bound hs ha x n hδ hGap).1
  have hhalf (b : Bool) :
      ‖∫ d in s, z b d * partialPosition (contractedModeTerm G b d) (x,p)‖ ≤
        L / 2 * distanceGapWeight s a x n := by
    have hPt : ∀ᵐ d ∂volume.restrict s, ‖z b d * partialPosition (contractedModeTerm G b d) (x,p)‖ ≤
        L / 2 * (‖a d‖ / (|d| - ‖x‖) ^ n) := by
      filter_upwards [ae_restrict_mem hs] with d hd
      dsimp only [z]
      rw [norm_mul, norm_signedRadialCoefficient]
      exact (mul_le_mul_of_nonneg_left (hTerm b d hd) (div_nonneg (norm_nonneg _) (by norm_num))).trans_eq
        (by ring)
    simpa only [distanceGapWeight, integral_const_mul] using norm_integral_le_of_norm_le
      (hW.const_mul (L / 2)) hPt
  change ‖partialPosition F (x,p)‖ ≤ L * distanceGapWeight s a x n
  rw [scalarPartialPosition_eq_signed_integrals hK T hT H m ht hBand ha imaginary j x p]
  exact (norm_add_le _ _).trans ((add_le_add (hhalf false) (hhalf true)).trans_eq (by ring))

/-- The corresponding fixed-mode estimate with its angular budget chosen from smoothness. -/
theorem scalarOutgoingSpectrum_inner_pointwise
    {c : Constants} {A : Shear c} (hK : A.K = actualSymbol c A.cut) (H : Harmonics) (m : ModeIndex) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧
      ∀ (T : Taper), ContDiff ℝ ∞ T.χ → ∀ {t : ℝ}, 0 < t → tsupport T.χ ⊆ Ici t →
      ∀ (P : ℕ → ℝ), ScalarTaperJetBudget T t P →
      ∀ {s : Set ℝ}, MeasurableSet s → ∀ {a : ℝ → ℂ}, IntegrableOn a s →
      ∀ (imaginary : Bool) (j : Component) (x p : Space3) (n : ℕ) {δ : ℝ},
      0 < δ → (∀ d ∈ s, δ ≤ |d| - ‖x‖) →
      let F := scalarOutgoingSpectrum A T s H m a imaginary j
      let B := leibnizConstant (scalarAngularBudget K t) P
      ‖partialPosition F (x,p)‖ ≤ (2 * Real.pi) ^ (-3 / 2 : ℝ) * solid.real univ *
        (2 * leibnizConstant radialJacobianBudget B n) * distanceGapWeight s a x n := by
  obtain ⟨K, hK₀, hAng⟩ := scalarOutgoingAngularSymbol_jet_le hK H m
  exact ⟨K, hK₀, scalarOutgoingSpectrum_inner_pointwise_of_angular_budget hK H m K hK₀ hAng⟩

/-- The detector's lower source distance allows this uniform gap for the
larger inner ball, including the reflected phase. -/
theorem sourceGap_detectorInterval {C R d : ℝ} (hR : 64 ≤ R) (hd : d ∈ detectorInterval C R) :
    R ^ (5 / 2 : ℝ) / 4 + 2 * R ^ 2 ≤ |d| := by
  have hR₀ : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 64).trans hR
  have hroot : 8 ≤ Real.sqrt R := (Real.le_sqrt (by norm_num) hR₀).mpr (by norm_num; exact hR)
  have hscale : 8 * R ^ 2 ≤ R ^ (5 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg hR₀
      (by norm_num) (by norm_num), Real.rpow_two, ← Real.sqrt_eq_rpow, mul_comm (8 : ℝ)]
    exact mul_le_mul_of_nonneg_left hroot (sq_nonneg R)
  have hLo : R ^ (5 / 2 : ℝ) / 2 ≤ d := hd.1
  linarith [le_abs_self d]

/-- The inner budget consumed by both real scalar omission estimates. The
distance support must lie at least delta beyond the larger inner ball.
The spectator integral is over the unchanged Cartesian measure and uses
only the physical support bound on the spectator slot. -/
theorem scalarOutgoingSpectrum_inner_margin_of_angular_budget
    {c : Constants} {A : Shear c} (hK : A.K = actualSymbol c A.cut) (H : Harmonics) (m : ModeIndex)
    (K : ℕ → ℝ) (hK₀ : ∀ n, 0 ≤ K n)
    (hAng : ∀ {t : ℝ}, 0 < t → ∀ (k p u : Space3) (j : Component) (n : ℕ),
      (k,p) ∈ outgoingCutWindow t → ‖u‖ = 1 →
      ‖directionalJet u n (fun l => scalarOutgoingAngularSymbol A H m j (l,p)) k‖ ≤
        scalarAngularBudget K t n) :
      ∀ (T : Taper), ContDiff ℝ ∞ T.χ → ∀ {t : ℝ}, 0 < t → tsupport T.χ ⊆ Ici t →
      ∀ (P : ℕ → ℝ), ScalarTaperJetBudget T t P →
      ∀ {s : Set ℝ}, MeasurableSet s → ∀ {D : ℝ}, s ⊆ closedBall (0 : ℝ) D →
      ∀ {a : ℝ → ℂ}, IntegrableOn a s →
      ∀ (imaginary : Bool) (j : Component) (R : ℝ) (n : ℕ) {δ : ℝ},
      0 < δ → (∀ d ∈ s, δ + 2 * R ^ 2 ≤ |d|) →
      let F := scalarOutgoingSpectrum A T s H m a imaginary j
      let B := leibnizConstant (scalarAngularBudget K t) P
      let M := (2 * Real.pi) ^ (-3 / 2 : ℝ) * solid.real univ *
        (2 * leibnizConstant radialJacobianBudget B n) * ((∫ d in s, ‖a d‖) / δ ^ n)
      let V := (volume : Measure Space3).real (innerBall R)
      Integrable (scalarMarginBudget F (innerBall R)) ∧
      (∫ p, scalarMarginBudget F (innerBall R) p) ≤
        (4 * Real.pi * ((2 * Real.pi) ^ (-3 / 2 : ℝ)) ^ 2 * V + 1) *
          (M ^ 2 * V * volume.real (closedBall (0 : Space3) 2)) := by
  have hPoint := scalarOutgoingSpectrum_inner_pointwise_of_angular_budget hK H m K hK₀ hAng
  intro T hT t ht hBand P hP s hs D hsD a ha imaginary j R n δ hδ hGap
  let F := scalarOutgoingSpectrum A T s H m a imaginary j
  let B := leibnizConstant (scalarAngularBudget K t) P
  let L := (2 * Real.pi) ^ (-3 / 2 : ℝ) * solid.real univ *
    (2 * leibnizConstant radialJacobianBudget B n)
  let M := L * ((∫ d in s, ‖a d‖) / δ ^ n)
  let V := (volume : Measure Space3).real (innerBall R)
  let S := closedBall (0 : Space3) 2
  have hL : 0 ≤ L := by
    have hJac := leibnizConstant_nonneg radialJacobianBudget_nonneg
      (leibnizConstant_nonneg (scalarAngularBudget_nonneg hK₀ ht) hP.1) n
    have hvol : 0 ≤ solid.real univ := measureReal_nonneg
    dsimp only [L, B]
    positivity
  have hF : ContDiff ℝ ∞ F := scalarOutgoingSpectrum_smooth hK T hT ht hBand hs hsD H m ha imaginary j
  obtain ⟨hFcomp, hSlice⟩ := scalarOutgoingSpectrum_compact hK T ht hBand s H m a imaginary j
  have hFi (p : Space3) : Integrable (fun k => F (k,p)) :=
    (hF.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport (hSlice p)
  have hW := (partialPosition_mem_and_sq hF.continuous.measurable
    (hF.continuous.memLp_of_hasCompactSupport hFcomp) (.of_forall hFi)).1
  obtain ⟨hI, hInner⟩ := innerScalarBudget_le_mass hF.continuous.measurable hW R
  have hUniform (p x : Space3) (hx : x ∈ innerBall R) : ‖partialPosition F (x,p)‖ ≤ M := by
    have hx' : ‖x‖ ≤ 2 * R ^ 2 := by simpa [innerBall, dist_zero_right] using hx
    have hδx (d : ℝ) (hd : d ∈ s) : δ ≤ |d| - ‖x‖ := by linarith [hGap d hd]
    exact (hPoint T hT ht hBand P hP hs ha imaginary j x p n hδ hδx).trans
      (mul_le_mul_of_nonneg_left (distanceGapWeight_bound hs ha x n hδ hδx).2 hL)
  have hZero (p : Space3) (hp : p ∉ S) : marginL2 F (innerBall R) p = 0 := by
    have hZ (k : Space3) : scalarSymbol A T H m j (k+p,p) = 0 := by
      by_contra h
      have hw := scalarSymbol_mem_window hK T H m ht hBand j h
      exact hp (by simpa only [S, mem_closedBall, dist_zero_right] using (outgoingCutWindow_bounds hw).2.1)
    have hFz (k : Space3) : F (k,p) = 0 := by
      change scalarOutgoingSpectrum A T s H m a imaginary j (k,p) = 0
      rw [scalarOutgoingSpectrum_factor, ← show scalarSymbol A T H m j (k+p,p) =
        scalarOutgoingAngularSymbol A H m j (k,p) * cartesianTaper T (k+p) by
          rw [scalarSymbol_eq]; simp only [translatedAngular, add_sub_cancel_right]]
      rw [hZ, zero_mul]
    have he (x : Space3) : partialPosition F (x,p) = 0 := by
      rw [partialPosition_integral]
      simp only [hFz, mul_zero, integral_zero, smul_zero]
    simp [marginL2, he]
  have hFin : (volume : Measure Space3) S < ⊤ := (isCompact_closedBall (0 : Space3) 2).measure_lt_top
  have hMaj : Integrable (S.indicator (fun _ => M ^ 2 * V)) :=
    (integrableOn_const hFin.ne).integrable_indicator measurableSet_closedBall
  have hBound p : marginL2 F (innerBall R) p ≤ S.indicator (fun _ => M ^ 2 * V) p := by
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]
      obtain ⟨_, h⟩ := innerBall_sq_le
        ((partialPosition_measurable hF.continuous.measurable).comp
          (measurable_id.prodMk measurable_const)).stronglyMeasurable (hUniform p)
      change (∫ x in innerBall R, ‖partialPosition F (x,p)‖ ^ 2) ≤ _ at h
      simpa only [marginL2, V, innerBall_volume_real] using h
    · rw [hZero p hp, indicator_of_notMem hp]
  have hMeas := (margin_measurable hF.continuous.measurable (innerBall R)).2
  have hI₂ := hMaj.mono' hMeas.aestronglyMeasurable (.of_forall fun p => by
    rw [marginL2, Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact hBound p)
  have hM := integral_mono hI₂ hMaj hBound
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm] at hM
  refine ⟨hI, hInner.trans (mul_le_mul_of_nonneg_left hM ?_)⟩
  have hV : 0 ≤ V := measureReal_nonneg
  change 0 ≤ 4 * Real.pi * ((2 * Real.pi) ^ (-3 / 2 : ℝ)) ^ 2 * V + 1
  positivity

/-- The corresponding fixed-mode estimate with its angular budget chosen from smoothness. -/
theorem scalarOutgoingSpectrum_inner_margin
    {c : Constants} {A : Shear c} (hK : A.K = actualSymbol c A.cut) (H : Harmonics) (m : ModeIndex) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧
      ∀ (T : Taper), ContDiff ℝ ∞ T.χ → ∀ {t : ℝ}, 0 < t → tsupport T.χ ⊆ Ici t →
      ∀ (P : ℕ → ℝ), ScalarTaperJetBudget T t P →
      ∀ {s : Set ℝ}, MeasurableSet s → ∀ {D : ℝ}, s ⊆ closedBall (0 : ℝ) D →
      ∀ {a : ℝ → ℂ}, IntegrableOn a s →
      ∀ (imaginary : Bool) (j : Component) (R : ℝ) (n : ℕ) {δ : ℝ},
      0 < δ → (∀ d ∈ s, δ + 2 * R ^ 2 ≤ |d|) →
      let F := scalarOutgoingSpectrum A T s H m a imaginary j
      let B := leibnizConstant (scalarAngularBudget K t) P
      let M := (2 * Real.pi) ^ (-3 / 2 : ℝ) * solid.real univ *
        (2 * leibnizConstant radialJacobianBudget B n) * ((∫ d in s, ‖a d‖) / δ ^ n)
      let V := (volume : Measure Space3).real (innerBall R)
      Integrable (scalarMarginBudget F (innerBall R)) ∧
      (∫ p, scalarMarginBudget F (innerBall R) p) ≤
        (4 * Real.pi * ((2 * Real.pi) ^ (-3 / 2 : ℝ)) ^ 2 * V + 1) *
          (M ^ 2 * V * volume.real (closedBall (0 : Space3) 2)) := by
  obtain ⟨K, hK₀, hAng⟩ := scalarOutgoingAngularSymbol_jet_le hK H m
  exact ⟨K, hK₀, scalarOutgoingSpectrum_inner_margin_of_angular_budget hK H m K hK₀ hAng⟩

end QG.Scalar.Evaporation.TerminalOutgoingScalarInnerMargin
