import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOutgoingScalarInnerMargin

/-! Exterior localization of the actual outgoing scalar channel.
The source distances stay in the signed Fourier phases during the
directional integration by parts. The fixed detector constant bounds the
distance divided by observation radius strictly below one. The source
therefore costs only its Lebesgue L¹ mass. At derivative order n the
squared L¹ and L² exterior terms lose respectively eighteen and nine
powers from radial volume and gain six powers per derivative before
the transported derivative costs. A uniform common scale of order
R^β with β < 3 suffices for rapid exterior decay when the amplitude
factor and source L¹ mass have fixed polynomial growth. -/

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Classical ComplexConjugate ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition

namespace QG.Scalar.Evaporation.TerminalOutgoingScalarOuterMargin

open TerminalActualShearIntegratedJets TerminalActualShearSymbol TerminalContractedPhase
open TerminalShellAmplitude (omittedTest)
open TerminalContractedShell TerminalContractedPotentials TerminalCottonInverse
open TerminalInnerLocalization (innerBall)
open TerminalOuterLocalization TerminalOuterSymbolBudget TerminalOutgoingScalarOmission
open TerminalOutgoingScalarSymbolRates TerminalRadialPacketTail TerminalShellCut
open TerminalRadialWindow (Taper)

open private scalarSymbol scalarSymbol_eq scalarSymbol_mem_window scalarSymbol_slice translatedAngular
  scalarPartialPosition_eq_signed_integrals from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOutgoingScalarInnerMargin
open private outgoingCutWindow outgoingCutWindow_closed outgoingCutWindow_bounds
  jet_add_const jet_conj scalarOutgoingSpectrum_smooth from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearIntegratedJets
open private scalarAngularBudget_nonneg scalarOutgoingAngularSymbol_smoothAt
  scalarOutgoingAngularSymbol_jet_le from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOutgoingScalarSymbolRates
open private directionalJet_mul_le from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets
open private outer_parameters from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterLocalization
open private norm_signedRadialCoefficient from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOutgoingDistanceJets
open private margin_measurable partialPosition_slice_continuous scalarOutgoingSpectrum_compact
  scalarSpatialBudget_omitted_le scalarSpatialBudget_omitted_measurable
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOutgoingScalarOmission

private def phaseSymbol (B : Plane → ℂ) (b : Bool) (q : Plane) : ℂ :=
  if b then B q else conj (B q)

private theorem phaseSymbol_tsupport (B : Plane → ℂ) (b : Bool) (p : Space3) :
    tsupport (fun k => phaseSymbol B b (k,p)) = tsupport (fun k => B (k,p)) := by
  unfold tsupport
  congr 1
  ext k
  cases b <;> simp [phaseSymbol, Function.mem_support]

private theorem phaseSymbol_slice_smooth {B : Plane → ℂ} (b : Bool) (p : Space3)
    (hB : ContDiff ℝ ∞ (fun k => B (k,p))) :
    ContDiff ℝ ∞ (fun k => phaseSymbol B b (k,p)) := by
  cases b
  · exact RCLike.conjCLE.toContinuousLinearMap.contDiff.comp hB
  · exact hB

private theorem phaseSymbol_jet_norm {B : Plane → ℂ} (b : Bool) (p k u : Space3)
    (hB : ContDiffAt ℝ ∞ (fun k => B (k,p)) k) (n : ℕ) :
    ‖directionalJet u n (fun l => phaseSymbol B b (l,p)) k‖ =
      ‖directionalJet u n (fun l => B (l,p)) k‖ := by
  cases b
  · change ‖directionalJet u n (fun l => conj (B (l,p))) k‖ = _
    rw [jet_conj u k n hB, Complex.norm_conj]
  · rfl

private theorem scalarSymbol_window {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (T : Taper) (H : Harmonics) (m : ModeIndex)
    {t : ℝ} (ht : 0 < t) (hBand : tsupport T.χ ⊆ Ici t) (j : Component) (p : Space3) :
    tsupport (fun k => scalarSymbol A T H m j (k,p)) ⊆
      (fun k : Space3 => (k-p,p)) ⁻¹' outgoingCutWindow t := by
  apply closure_minimal _ (outgoingCutWindow_closed t |>.preimage
    ((continuous_id.sub continuous_const).prodMk continuous_const))
  exact fun _ hk => scalarSymbol_mem_window hK T H m ht hBand j (Function.mem_support.mp hk)

private theorem translatedScalar_jet_le {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (T : Taper) (hT : ContDiff ℝ ∞ T.χ)
    (H : Harmonics) (m : ModeIndex) {t : ℝ} (ht : 0 < t)
    (K : ℕ → ℝ) (hK₀ : ∀ n, 0 ≤ K n)
    (hAng : ∀ (k p u : Space3) (j : Component) (n : ℕ),
      (k,p) ∈ outgoingCutWindow t → ‖u‖ = 1 →
        ‖directionalJet u n (fun l => scalarOutgoingAngularSymbol A H m j (l,p)) k‖ ≤
        scalarAngularBudget K t n)
    (P : ℕ → ℝ) (hP : ScalarTaperJetBudget T t P)
    (j : Component) (y p u : Space3) (hy : (y-p,p) ∈ outgoingCutWindow t)
    (hu : ‖u‖ = 1) (n : ℕ) :
    ‖directionalJet u n (fun k => scalarSymbol A T H m j (k,p)) y‖ ≤
      leibnizConstant (scalarAngularBudget K t) P n := by
  have hyRad : ‖y‖ ∈ Icc t 2 := by
    simpa only [sub_add_cancel] using (outgoingCutWindow_bounds hy).2.2
  have hy₀ : y ≠ 0 := norm_pos_iff.mp (ht.trans_le hyRad.1)
  let f := fun k : Space3 => scalarOutgoingAngularSymbol A H m j (k,p)
  let g := fun k : Space3 => f (k-p)
  let h := cartesianTaper T
  have hf := scalarOutgoingAngularSymbol_smoothAt hK H m ht hy j
  have hg : ContDiffAt ℝ ∞ g y :=
    ContDiffAt.comp (g := f) y hf (contDiffAt_id.sub contDiffAt_const)
  have hh : ContDiffAt ℝ ∞ h y :=
    ((Complex.ofRealCLM.contDiff.comp hT).contDiffAt.comp y (contDiffAt_norm ℝ hy₀)).div_const _
  have hShift (i : ℕ) : directionalJet u i g y = directionalJet u i f (y-p) := by
    simpa only [g, sub_eq_add_neg] using jet_add_const u y (-p) i (by
      simpa only [← sub_eq_add_neg] using hf)
  rw [show (fun k => scalarSymbol A T H m j (k,p)) = fun k => g k * h k from
    funext fun k => scalarSymbol_eq A T H m j k p]
  simpa only [one_pow, mul_one] using directionalJet_mul_le u y n hg hh zero_le_one
    (scalarAngularBudget_nonneg hK₀ ht)
    (fun i => by simpa only [hShift i, one_pow, mul_one] using hAng (y-p) p u j i hy hu)
    (fun i => by simpa only [one_pow, mul_one] using hP.2 y u i hyRad hu)

/-- The unsquared first-position tail envelope uses the transported
derivative allowance for one sign, the source L¹ mass and the physical
three-dimensional Fourier normalization. -/
def outerEnvelope (H : ℕ → ℕ → ℝ) (n : ℕ) (M : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-3 / 2 : ℝ) * H n 0 * M

private theorem phaseTerm_norm_eq_exterior (B : Plane → ℂ) (b : Bool) (d : ℝ) (x p : Space3) :
    ‖partialPosition (contractedModeTerm B b d) (x,p)‖ =
      ‖positionWave (fun k => phaseSymbol B b (k,p)) d (if b then x else -x)‖ := by
  have h (B' : Plane → ℂ) (x' : Space3) :
      ‖partialPosition (contractedModeTerm B' true d) (x',p)‖ =
        ‖positionWave (fun k => B' (k,p)) d x'‖ := by
    rw [partialPosition_contractedModeTerm, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    simp only [ite_true]
    congr 1
    rw [positionWave, Complex.real_smul]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun k => by
      simp only [cartesianPhase, cis, real_inner_comm x' k, mul_comm Complex.I]
  cases b
  · rw [partialPosition_contractedModeTerm_reflect, Complex.norm_conj]
    exact h (fun q => conj (B q)) (-x)
  · exact h B x

/-- The transported derivative bound at order n and residual order m.
The inverse retained radius only enters the normalized reciprocal slope.
The Cartesian amplitude's own derivatives use its tapered angular budget. -/
def scalarTransportBudget (G K P : ℕ → ℝ) (t : ℝ) (n m : ℕ) : ℝ :=
  transportConstant (fun i => G i * t⁻¹ ^ i)
    (fun i => volume.real (closedBall (0 : Space3) 2) *
      leibnizConstant (scalarAngularBudget K t) P i) n m

private theorem scalarTransportBudget_nonneg {G K P : ℕ → ℝ} {t : ℝ} (ht : 0 < t)
    (hG : ∀ n, 0 ≤ G n) (hK : ∀ n, 0 ≤ K n) (hP : ∀ n, 0 ≤ P n) (n m : ℕ) :
    0 ≤ scalarTransportBudget G K P t n m := by
  unfold scalarTransportBudget
  exact transportConstant_nonneg (fun i => mul_nonneg (hG i) (pow_nonneg (inv_nonneg.mpr ht.le) _))
    (fun i => mul_nonneg measureReal_nonneg
      (leibnizConstant_nonneg (scalarAngularBudget_nonneg hK ht) hP i)) n m

/-- A common derivative scale for the reciprocal retained radius and the
tapered Cartesian amplitude propagates to exactly one power per
integration by parts, plus the residual derivative order. The constants
can be required uniformly over a physical retained family. -/
theorem scalarTransportBudget_le_commonScale {G K P D : ℕ → ℝ} {t S M : ℝ}
    (ht : 0 < t) (hFreq : t⁻¹ ≤ S) (hM : 0 ≤ M)
    (hG : ∀ i, 0 ≤ G i) (hD : ∀ i, 0 ≤ D i)
    (hAmp : ∀ i, volume.real (closedBall (0 : Space3) 2) *
      leibnizConstant (scalarAngularBudget K t) P i ≤ D i * M * S ^ i)
    (n m : ℕ) :
    scalarTransportBudget G K P t n m ≤ transportConstant G D n m * M * S ^ (n + m) := by
  have hS := (inv_nonneg.mpr ht.le).trans hFreq
  induction n generalizing m with
  | zero => simpa only [scalarTransportBudget, transportConstant, zero_add] using hAmp m
  | succ n ih =>
    change (∑ i ∈ Finset.range (m + 2), ((m + 1).choose i : ℝ) * (G i * t⁻¹ ^ i) *
      scalarTransportBudget G K P t n (m + 1 - i)) ≤
      (∑ i ∈ Finset.range (m + 2), ((m + 1).choose i : ℝ) * G i *
        transportConstant G D n (m + 1 - i)) * M * S ^ (n + 1 + m)
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hCast : (0 : ℝ) ≤ ((m + 1).choose i : ℝ) := Nat.cast_nonneg _
    have hInv : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.le
    have hRec := transportConstant_nonneg hG hD n (m + 1 - i)
    calc
      _ ≤ ((m + 1).choose i : ℝ) * (G i * t⁻¹ ^ i) *
          (transportConstant G D n (m + 1 - i) * M * S ^ (n + (m + 1 - i))) :=
        mul_le_mul_of_nonneg_left (ih _) (mul_nonneg hCast (mul_nonneg (hG i) (pow_nonneg hInv _)))
      _ ≤ ((m + 1).choose i : ℝ) * (G i * S ^ i) *
          (transportConstant G D n (m + 1 - i) * M * S ^ (n + (m + 1 - i))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hInv hFreq _) (hG i)) hCast)
          (mul_nonneg (mul_nonneg hRec hM) (pow_nonneg hS _))
      _ = _ := by
        have hi' : i + (n + (m + 1 - i)) = n + 1 + m := by
          have := Finset.mem_range.mp hi
          omega
        rw [← hi', pow_add]
        ring

/-- The literal taper jets have scale `t⁻¹`. On a floor with
`t⁻¹ ≤ R^(7/6)`, the full exterior transport costs at
most `R^(7/4)` per derivative and `R^(7/3)` in initial amplitude.
The sequences in this bound can be fixed with the symbol and taper. -/
theorem scalarTransportBudget_le_of_inverse_floor {G K P : ℕ → ℝ} {R t : ℝ}
    (hR : 1 ≤ R) (ht : 0 < t) (htR : t⁻¹ ≤ R ^ (7 / 6 : ℝ))
    (hG : ∀ i, 0 ≤ G i) (hK : ∀ i, 0 ≤ K i) (hP : ∀ i, 0 ≤ P i) (n m : ℕ) :
    scalarTransportBudget G K (fun i => P i * t⁻¹ ^ i) t n m ≤
      transportConstant G (fun i => volume.real (closedBall (0 : Space3) 2) *
        leibnizConstant K P i) n m * (4 * R ^ (7 / 3 : ℝ)) *
        (4 * R ^ (7 / 4 : ℝ)) ^ (n + m) := by
  let X := R ^ (7 / 6 : ℝ)
  let L := Real.log (2 + 2 / t)
  let S := 4 * R ^ (7 / 4 : ℝ)
  let M := 4 * R ^ (7 / 3 : ℝ)
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have ht₀ := inv_nonneg.mpr ht.le
  have hX₀ : 0 ≤ X := Real.rpow_nonneg hR₀ _
  have hX₁ : 1 ≤ X := Real.one_le_rpow hR (by norm_num)
  have hL₀ : 0 ≤ L := Real.log_nonneg (by
    linarith [show 0 ≤ 2 / t from div_nonneg (by norm_num) ht.le])
  have hL : L ≤ 4 * X := calc
    _ ≤ (2 + 2 / t) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ ≤ _ := by rw [div_eq_mul_inv]; linarith
  have hTS : t⁻¹ ≤ S := by
    have hx : X ≤ R ^ (7 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
    dsimp [S]
    linarith [htR.trans hx, Real.rpow_nonneg hR₀ (7 / 4 : ℝ)]
  have hS₀ := ht₀.trans hTS
  have hM₀ : 0 ≤ M := by dsimp [M]; positivity
  have hA : t⁻¹ * L ≤ M := calc
    _ ≤ X * (4 * X) := mul_le_mul htR hL hL₀ hX₀
    _ = M := by
      rw [show X * (4 * X) = 4 * (X ^ (2 : ℕ)) by ring]
      dsimp [X, M]
      rw [← Real.rpow_mul_natCast hR₀]
      congr 1
      norm_num
  have hB₀ : 0 ≤ scalarSymbolScale t := by unfold scalarSymbolScale; positivity
  have hB : scalarSymbolScale t ≤ S := calc
    _ ≤ (2 * X) * Real.sqrt (4 * X) := by
      unfold scalarSymbolScale
      rw [div_eq_mul_inv]
      exact mul_le_mul (mul_le_mul_of_nonneg_left htR (by norm_num))
        (Real.sqrt_le_sqrt hL) (Real.sqrt_nonneg _) (by positivity)
    _ = S := by
      rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), Real.sqrt_eq_rpow X]
      have hFour : Real.sqrt 4 = 2 :=
        (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
      rw [hFour]
      dsimp [X, S]
      rw [← Real.rpow_mul hR₀]
      rw [show (7 / 6 : ℝ) * (1 / 2) = 7 / 12 by norm_num]
      rw [show (2 * R ^ (7 / 6 : ℝ)) * (2 * R ^ (7 / 12 : ℝ)) =
        4 * (R ^ (7 / 6 : ℝ) * R ^ (7 / 12 : ℝ)) by ring]
      rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hR)]
      norm_num
  apply scalarTransportBudget_le_commonScale ht hTS hM₀ hG
    (fun i => mul_nonneg measureReal_nonneg (leibnizConstant_nonneg hK hP i)) _ n m
  intro j
  let V := volume.real (closedBall (0 : Space3) 2)
  change V * leibnizConstant (scalarAngularBudget K t) (fun i => P i * t⁻¹ ^ i) j ≤
    V * leibnizConstant K P j * M * S ^ j
  rw [mul_assoc V (leibnizConstant K P j) M, mul_assoc V _ (S ^ j)]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  unfold leibnizConstant
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hidx : i + (j - i) = j := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hK' := mul_le_mul_of_nonneg_left hA (hK i)
  have hAng : scalarAngularBudget K t i ≤ K i * M * S ^ i := by
    unfold scalarAngularBudget
    rw [mul_assoc (K i) t⁻¹ L]
    exact mul_le_mul hK' (pow_le_pow_left₀ hB₀ hB _) (pow_nonneg hB₀ _)
      (mul_nonneg (hK _) hM₀)
  have hTaper := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀ hTS (j - i)) (hP (j - i))
  have hchoose : 0 ≤ (j.choose i : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ (j.choose i : ℝ) * (K i * M * S ^ i) * (P (j - i) * S ^ (j - i)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hAng hchoose) hTaper
        (mul_nonneg (hP _) (pow_nonneg ht₀ _))
        (mul_nonneg hchoose (mul_nonneg (mul_nonneg (hK _) hM₀) (pow_nonneg hS₀ _)))
    _ = _ := by
      rw [show S ^ j = S ^ i * S ^ (j - i) from
        (congrArg (fun e : ℕ => S ^ e) hidx).symm.trans (pow_add S i (j - i))]
      ring

private theorem scalarTransport_jetL1 {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (T : Taper) (hT : ContDiff ℝ ∞ T.χ)
    (H : Harmonics) (m : ModeIndex) {t : ℝ} (ht : 0 < t) (hBand : tsupport T.χ ⊆ Ici t)
    (K : ℕ → ℝ) (hK₀ : ∀ n, 0 ≤ K n)
    (hAng : ∀ (k p u : Space3) (j : Component) (n : ℕ),
      (k,p) ∈ outgoingCutWindow t → ‖u‖ = 1 →
      ‖directionalJet u n (fun l => scalarOutgoingAngularSymbol A H m j (l,p)) k‖ ≤ scalarAngularBudget K t n)
    (P : ℕ → ℝ) (hP : ScalarTaperJetBudget T t P)
    (G : ℕ → ℝ) (hG₀ : ∀ i, 0 ≤ G i) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (u : Space3) (hu : ‖u‖ = 1)
    (hG : ∀ i k, k ≠ 0 → ‖directionalJet u i (reciprocalSlope u q) k‖ ≤ G i * ‖k‖⁻¹ ^ i)
    (j : Component) (b : Bool) (p : Space3) (n : ℕ) :
    let Z := fun k => phaseSymbol (scalarSymbol A T H m j) b (k,p)
    (∫ k, ‖transportedSymbol u q Z n k‖) ≤ scalarTransportBudget G K P t n 0 := by
  let F := scalarSymbol A T H m j
  let Z := fun k => phaseSymbol F b (k,p)
  let S := closedBall (0 : Space3) 2
  let B := leibnizConstant (scalarAngularBudget K t) P
  obtain ⟨hF, hFc⟩ := scalarSymbol_slice hK T hT H m ht hBand j p
  have hZ := phaseSymbol_slice_smooth b p hF
  have hZc : HasCompactSupport Z := by
    change IsCompact (tsupport Z)
    rwa [show tsupport Z = tsupport (fun k => F (k,p)) from phaseSymbol_tsupport F b p]
  have hW : tsupport Z ⊆ (fun k : Space3 => (k-p,p)) ⁻¹' outgoingCutWindow t :=
    (phaseSymbol_tsupport F b p).subset.trans (scalarSymbol_window hK T H m ht hBand j p)
  have hRad (k : Space3) (hk : k ∈ tsupport Z) : ‖k‖ ∈ Icc t 2 := by
    simpa only [sub_add_cancel] using (outgoingCutWindow_bounds (hW hk)).2.2
  have hz : (0 : Space3) ∉ tsupport Z := by
    intro h
    exact (not_le_of_gt ht) (by simpa only [norm_zero] using (hRad 0 h).1)
  have hSlope (i : ℕ) (k : Space3) (hk : k ∈ tsupport Z) :
      ‖directionalJet u i (reciprocalSlope u q) k‖ ≤ (G i * t⁻¹ ^ i) * (1 : ℝ) ^ i := by
    have hr : 0 < ‖k‖ := ht.trans_le (hRad k hk).1
    rw [one_pow, mul_one]
    exact (hG i k (norm_pos_iff.mp hr)).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_nonneg.mpr hr.le) (inv_anti₀ ht (hRad k hk).1) i) (hG₀ i))
  have hB₀ := leibnizConstant_nonneg (scalarAngularBudget_nonneg hK₀ ht) hP.1
  have hAmp (i : ℕ) : jetL1 u i Z ≤ volume.real S * B i * (1 : ℝ) * 1 ^ i := by
    simp only [one_pow, mul_one]
    have hMaj : Integrable (S.indicator (fun _ => B i)) :=
      (integrableOn_const ((isCompact_closedBall (0 : Space3) 2).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    have hp (k : Space3) : ‖directionalJet u i Z k‖ ≤ S.indicator (fun _ => B i) k := by
      by_cases hk : k ∈ tsupport Z
      · have hkS : k ∈ S := by simpa [S, dist_zero_right] using (hRad k hk).2
        rw [indicator_of_mem hkS, phaseSymbol_jet_norm b p k u hF.contDiffAt i]
        exact translatedScalar_jet_le hK T hT H m ht K hK₀ hAng P hP j k p u (hW hk) hu i
      · have hzero := image_eq_zero_of_notMem_tsupport (f := directionalJet u i Z)
          (fun h => hk (directionalJet_support u i Z h))
        rw [hzero, norm_zero]
        exact indicator_nonneg (fun _ _ => hB₀ i) k
    exact (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hMaj (.of_forall hp)).trans_eq
      (by rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul])
  have h := transportedSymbol_jetL1_le (M := 1) hu hq₀ hq₁ (by norm_num : (0 : ℝ) ≤ 1)
    hZ hZc hz (fun i => G i * t⁻¹ ^ i) (fun i => volume.real S * B i)
    (fun i => mul_nonneg (hG₀ i) (pow_nonneg (inv_nonneg.mpr ht.le) _)) hSlope hAmp n 0
  simpa only [jetL1, directionalJet, id_eq, scalarTransportBudget, one_pow, mul_one] using h

/-- A single normalized slope budget for the detector's two signed
branches, independent of the taper and angular row. -/
def ExteriorSlopeBudget (C : ℝ) (G : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ G i) ∧ ∀ (i : ℕ) (u k : Space3), ‖u‖ = 1 → k ≠ 0 →
    ∀ q ∈ Icc (0 : ℝ) ((C+1)/(C+2)),
      ‖directionalJet u i (reciprocalSlope u q) k‖ ≤ G i * ‖k‖⁻¹ ^ i

theorem exists_exteriorSlopeBudget (C : ℝ) (hC : 0 ≤ C) : ∃ G, ExteriorSlopeBudget C G := by
  have hQ : (C+1)/(C+2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  choose G hG₀ hG using fun i : ℕ => reciprocalSlope_jet_le hQ i
  exact ⟨G,hG₀,hG⟩

/-- Exterior pointwise decay for both signed distance terms combined.
The source appears only through its original L¹ distance mass. -/
theorem scalarOutgoingSpectrum_outer_pointwise_of_budgets
    {c : Constants} {A : Shear c} (hK : A.K = actualSymbol c A.cut) (H : Harmonics) (m : ModeIndex)
    (C : ℝ) (hC : 0 ≤ C)
    (K : ℕ → ℝ) (hK₀ : ∀ n, 0 ≤ K n)
    (hAng : ∀ {t : ℝ}, 0 < t → ∀ (k p u : Space3) (j : Component) (n : ℕ),
      (k,p) ∈ outgoingCutWindow t → ‖u‖ = 1 →
      ‖directionalJet u n (fun l => scalarOutgoingAngularSymbol A H m j (l,p)) k‖ ≤
        scalarAngularBudget K t n)
    (G : ℕ → ℝ) (hSlope : ExteriorSlopeBudget C G) :
      ∀ (T : Taper), ContDiff ℝ ∞ T.χ → ∀ {t : ℝ}, 0 < t → tsupport T.χ ⊆ Ici t →
      ∀ (P : ℕ → ℝ), ScalarTaperJetBudget T t P →
      ∀ {R : ℝ}, 1 ≤ R → ∀ {s : Set ℝ}, MeasurableSet s → s ⊆ detectorInterval C R →
      ∀ {a : ℝ → ℂ}, IntegrableOn a s →
      ∀ (imaginary : Bool) (j : Component) (x p : Space3) (n : ℕ), x ∈ outerRegion C R →
      let F := scalarOutgoingSpectrum A T s H m a imaginary j
      ‖partialPosition F (x,p)‖ ≤ outerEnvelope (scalarTransportBudget G K P t) n
        (∫ d in s, ‖a d‖) / ‖x‖ ^ n := by
  let Q := (C + 1) / (C + 2)
  have hQ : Q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨hG₀,hG⟩ := hSlope
  intro T hT t ht hBand P hP R hR s hs hDetector a ha imaginary j x p n hx
  let F := scalarOutgoingSpectrum A T s H m a imaginary j
  let B := scalarSymbol A T H m j
  let W := (2 * Real.pi) ^ (-3 / 2 : ℝ) * scalarTransportBudget G K P t n 0 / ‖x‖ ^ n
  let z := fun b d => conj (signedRadialCoefficient m imaginary b (a d))
  obtain ⟨hB,hComp⟩ := scalarSymbol_slice hK T hT H m ht hBand j p
  have hTerm (b : Bool) (d : ℝ) (hd : d ∈ s) :
      ‖partialPosition (contractedModeTerm B b d) (x,p)‖ ≤ W := by
    let y := if b then x else -x
    let Z := fun k => phaseSymbol B b (k,p)
    have hyx : ‖y‖ = ‖x‖ := by cases b <;> simp [y]
    have hy : y ∈ outerRegion C R := by
      change (C+2) * R ^ 3 < ‖y‖
      rwa [hyx]
    obtain ⟨hy₀,hq₀,hq₁⟩ := outer_parameters hC hR (hDetector hd) hy
    have hqq := hq₁.trans_lt hQ
    let u := direction y
    let q := d / ‖y‖
    have hu : ‖u‖ = 1 := direction_norm hy₀
    have hZ := phaseSymbol_slice_smooth b p hB
    have hZc : HasCompactSupport Z := by
      change IsCompact (tsupport Z)
      rw [show tsupport Z = tsupport (fun k => B (k,p)) from phaseSymbol_tsupport B b p]
      exact hComp
    have hZ₀ : (0 : Space3) ∉ tsupport Z := by
      rw [show tsupport Z = tsupport (fun k => B (k,p)) from phaseSymbol_tsupport B b p]
      intro h
      have hw := scalarSymbol_window hK T H m ht hBand j p h
      have hp := (outgoingCutWindow_bounds hw).2.2.1
      exact (not_le_of_gt ht) (by simpa only [sub_add_cancel, norm_zero] using hp)
    rw [phaseTerm_norm_eq_exterior]
    change ‖positionWave Z d y‖ ≤ W
    refine (exterior_position_le hZ hZc hZ₀ n hC hR (hDetector hd) hy).trans ?_
    have hTransport := scalarTransport_jetL1 hK T hT H m ht hBand K hK₀ (hAng ht)
      P hP G hG₀ hq₀ hqq u hu (fun i k hk => hG i u k hu hk q ⟨hq₀,hq₁⟩) j b p n
    rw [hyx] at hTransport ⊢
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTransport (by positivity))
      (pow_nonneg (norm_nonneg _) _)
  have hHalf (b : Bool) :
      ‖∫ d in s, z b d * partialPosition (contractedModeTerm B b d) (x,p)‖ ≤
        W / 2 * ∫ d in s, ‖a d‖ := by
    have hPt : ∀ᵐ d ∂volume.restrict s, ‖z b d * partialPosition (contractedModeTerm B b d) (x,p)‖ ≤
        W / 2 * ‖a d‖ := by
      filter_upwards [ae_restrict_mem hs] with d hd
      dsimp only [z]
      rw [norm_mul, norm_signedRadialCoefficient]
      exact (mul_le_mul_of_nonneg_left (hTerm b d hd) (div_nonneg (norm_nonneg _) (by norm_num))).trans_eq
        (by ring)
    simpa only [integral_const_mul] using norm_integral_le_of_norm_le (ha.norm.const_mul (W / 2)) hPt
  change ‖partialPosition F (x,p)‖ ≤ _
  rw [scalarPartialPosition_eq_signed_integrals hK T hT H m ht hBand ha imaginary j x p]
  exact (norm_add_le _ _).trans ((add_le_add (hHalf false) (hHalf true)).trans_eq
    (by unfold W outerEnvelope; ring))

/-- The corresponding fixed-mode estimate with its angular budget chosen from smoothness. -/
theorem scalarOutgoingSpectrum_outer_pointwise
    {c : Constants} {A : Shear c} (hK : A.K = actualSymbol c A.cut) (H : Harmonics) (m : ModeIndex)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ G K : ℕ → ℝ, (∀ n, 0 ≤ G n) ∧ (∀ n, 0 ≤ K n) ∧
      ∀ (T : Taper), ContDiff ℝ ∞ T.χ → ∀ {t : ℝ}, 0 < t → tsupport T.χ ⊆ Ici t →
      ∀ (P : ℕ → ℝ), ScalarTaperJetBudget T t P →
      ∀ {R : ℝ}, 1 ≤ R → ∀ {s : Set ℝ}, MeasurableSet s → s ⊆ detectorInterval C R →
      ∀ {a : ℝ → ℂ}, IntegrableOn a s →
      ∀ (imaginary : Bool) (j : Component) (x p : Space3) (n : ℕ), x ∈ outerRegion C R →
      let F := scalarOutgoingSpectrum A T s H m a imaginary j
      ‖partialPosition F (x,p)‖ ≤ outerEnvelope (scalarTransportBudget G K P t) n
        (∫ d in s, ‖a d‖) / ‖x‖ ^ n := by
  obtain ⟨K, hK₀, hAng⟩ := scalarOutgoingAngularSymbol_jet_le hK H m
  obtain ⟨G, hSlope⟩ := exists_exteriorSlopeBudget C hC
  exact ⟨G, K, hSlope.1, hK₀, scalarOutgoingSpectrum_outer_pointwise_of_budgets hK H m C hC K hK₀ hAng G hSlope⟩

private def radialL1 (ρ : ℝ) (n : ℕ) : ℝ :=
  4 * Real.pi * (ρ ^ (3 - (n : ℝ)) / ((n : ℝ) - 3))

private def radialL2 (ρ : ℝ) (n : ℕ) : ℝ :=
  4 * Real.pi * (ρ ^ (3 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 3))

/-- Exact radial integrals for the squared L¹ and L² parts of the outer
scalar consumer, after factoring out the squared coefficient of decay. -/
def exteriorEnvelopeFactor (ρ : ℝ) (n : ℕ) : ℝ :=
  (4 * Real.pi * ((2 * Real.pi) ^ (-3 / 2 : ℝ)) ^ 2) * radialL1 ρ n ^ 2 + radialL2 ρ n

private theorem scalarEnvelope_margins {F : Plane → ℂ} (hF : Measurable F)
    (hSlice : ∀ p, Integrable (fun k => F (k,p)))
    (hZero : ∀ p ∉ closedBall (0 : Space3) 2, ∀ k, F (k,p) = 0)
    {ρ W : ℝ} (hρ : 0 < ρ) (hW : 0 ≤ W) {n : ℕ} (hn : 3 < n)
    (hBound : ∀ x p, ρ < ‖x‖ → ‖partialPosition F (x,p)‖ ≤ W / ‖x‖ ^ n) :
    let O := {x : Space3 | ρ < ‖x‖}
    (∀ p, IntegrableOn (fun x => ‖partialPosition F (x,p)‖) O ∧
      IntegrableOn (fun x => ‖partialPosition F (x,p)‖ ^ 2) O) ∧
    Integrable (scalarMarginBudget F O) ∧
    (∫ p, scalarMarginBudget F O p) ≤
      exteriorEnvelopeFactor ρ n * W ^ 2 * volume.real (closedBall (0 : Space3) 2) := by
  let O := {x : Space3 | ρ < ‖x‖}
  let S := closedBall (0 : Space3) 2
  let M := exteriorEnvelopeFactor ρ n * W ^ 2
  have hn₁ : (3 : ℝ) < n := by exact_mod_cast hn
  have hn₂ : (3 : ℝ) / 2 < n := by linarith
  have hpoint (p x : Space3) (hx : ρ < ‖x‖) :
      ‖partialPosition F (x,p)‖ ≤ W * ‖x‖ ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv]
    exact hBound x p hx
  have h₁ (p : Space3) := exterior_l1_le (partialPosition_slice_continuous p (hSlice p)) hρ hW hn₁ (hpoint p)
  have h₂ (p : Space3) := exterior_sq_le (partialPosition_slice_continuous p (hSlice p)) hρ hn₂ (hpoint p)
  have hBudget (p : Space3) : scalarMarginBudget F O p ≤ M := by
    have hSq := pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) (h₁ p).2 2
    have hA : 0 ≤ 4 * Real.pi * ((2 * Real.pi) ^ (-3 / 2 : ℝ)) ^ 2 := by positivity
    have hL : marginL1Sq F O p ≤ (W * radialL1 ρ n) ^ 2 := hSq
    have hQ : marginL2 F O p ≤ W ^ 2 * radialL2 ρ n := (h₂ p).2
    exact (add_le_add (mul_le_mul_of_nonneg_left hL hA) hQ).trans_eq (by
      unfold M exteriorEnvelopeFactor
      ring)
  have hz (p : Space3) (hp : p ∉ S) (x : Space3) : partialPosition F (x,p) = 0 := by
    rw [partialPosition_integral]
    simp only [hZero p hp, mul_zero, integral_zero, smul_zero]
  have hP (p : Space3) : scalarMarginBudget F O p ≤ S.indicator (fun _ => M) p := by
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]; exact hBudget p
    · rw [indicator_of_notMem hp]
      simp [scalarMarginBudget, marginL1Sq, marginL2, hz p hp]
  have hFin : (volume : Measure Space3) S < ⊤ := (isCompact_closedBall (0 : Space3) 2).measure_lt_top
  have hMaj : Integrable (S.indicator (fun _ => M)) :=
    (integrableOn_const hFin.ne).integrable_indicator measurableSet_closedBall
  have hMeas := margin_measurable hF O
  have hI := hMaj.mono' ((hMeas.1.const_mul
    (4 * Real.pi * ((2 * Real.pi) ^ (-3 / 2 : ℝ)) ^ 2)).add hMeas.2).aestronglyMeasurable
    (.of_forall fun p => by
      change ‖scalarMarginBudget F O p‖ ≤ _
      rw [Real.norm_of_nonneg (by unfold scalarMarginBudget marginL1Sq marginL2; positivity)]
      exact hP p)
  refine ⟨fun p => ⟨(h₁ p).1, (h₂ p).1⟩, hI, (integral_mono hI hMaj hP).trans_eq ?_⟩
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm]

/-- The outer contribution to the original scalar omission consumer on
both real quadratures, with the unaltered detector interval for the
positive source distances. -/
theorem scalarOutgoingSpectrum_outer_margin_of_budgets
    {c : Constants} {A : Shear c} (hK : A.K = actualSymbol c A.cut) (H : Harmonics) (m : ModeIndex)
    (C : ℝ) (hC : 0 ≤ C)
    (K : ℕ → ℝ) (hK₀ : ∀ n, 0 ≤ K n)
    (hAng : ∀ {t : ℝ}, 0 < t → ∀ (k p u : Space3) (j : Component) (n : ℕ),
      (k,p) ∈ outgoingCutWindow t → ‖u‖ = 1 →
      ‖directionalJet u n (fun l => scalarOutgoingAngularSymbol A H m j (l,p)) k‖ ≤
        scalarAngularBudget K t n)
    (G : ℕ → ℝ) (hSlope : ExteriorSlopeBudget C G) :
      ∀ (T : Taper), ContDiff ℝ ∞ T.χ → ∀ {t : ℝ}, 0 < t → tsupport T.χ ⊆ Ici t →
      ∀ (P : ℕ → ℝ), ScalarTaperJetBudget T t P →
      ∀ {R : ℝ}, 1 ≤ R → ∀ {s : Set ℝ}, MeasurableSet s → s ⊆ detectorInterval C R →
      ∀ {a : ℝ → ℂ}, IntegrableOn a s → ∀ (imaginary : Bool) (j : Component) {n : ℕ}, 3 < n →
      let F := scalarOutgoingSpectrum A T s H m a imaginary j
      let W := outerEnvelope (scalarTransportBudget G K P t) n (∫ d in s, ‖a d‖)
      (∀ p, IntegrableOn (fun x => ‖partialPosition F (x,p)‖) (outerRegion C R) ∧
        IntegrableOn (fun x => ‖partialPosition F (x,p)‖ ^ 2) (outerRegion C R)) ∧
      Integrable (scalarMarginBudget F (outerRegion C R)) ∧
      (∫ p, scalarMarginBudget F (outerRegion C R) p) ≤
        exteriorEnvelopeFactor ((C + 2) * R ^ 3) n * W ^ 2 * volume.real (closedBall (0 : Space3) 2) := by
  have hG₀ := hSlope.1
  have hPoint := scalarOutgoingSpectrum_outer_pointwise_of_budgets hK H m C hC K hK₀ hAng G hSlope
  intro T hT t ht hBand P hP R hR s hs hDetector a ha imaginary j n hn
  let F := scalarOutgoingSpectrum A T s H m a imaginary j
  let W := outerEnvelope (scalarTransportBudget G K P t) n (∫ d in s, ‖a d‖)
  have hD : s ⊆ closedBall (0 : ℝ) ((C + 1) * R ^ 3) := by
    intro d hd
    have hLower : 0 ≤ R ^ (5 / 2 : ℝ) / 2 := by positivity
    obtain ⟨hLo,hHi⟩ := hDetector hd
    rwa [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (hLower.trans hLo)]
  have hF : ContDiff ℝ ∞ F := scalarOutgoingSpectrum_smooth hK T hT ht hBand hs hD H m ha imaginary j
  have hComp := (scalarOutgoingSpectrum_compact hK T ht hBand s H m a imaginary j).2
  have hSlice (p : Space3) : Integrable (fun k => F (k,p)) :=
    (hF.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport (hComp p)
  have hz (p : Space3) (hp : p ∉ closedBall (0 : Space3) 2) (k : Space3) : F (k,p) = 0 := by
    have hZ : scalarSymbol A T H m j (k+p,p) = 0 := by
      by_contra h
      have hw := scalarSymbol_mem_window hK T H m ht hBand j h
      exact hp (by simpa only [mem_closedBall, dist_zero_right] using (outgoingCutWindow_bounds hw).2.1)
    change scalarOutgoingSpectrum A T s H m a imaginary j (k,p) = 0
    rw [scalarOutgoingSpectrum_factor, ← show scalarSymbol A T H m j (k+p,p) =
      scalarOutgoingAngularSymbol A H m j (k,p) * cartesianTaper T (k+p) by
        rw [scalarSymbol_eq]; simp only [translatedAngular, add_sub_cancel_right]]
    rw [hZ, zero_mul]
  have hW : 0 ≤ W := by
    have hBudget := scalarTransportBudget_nonneg ht hG₀ hK₀ hP.1 n 0
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) hBudget)
      (integral_nonneg fun _ => norm_nonneg _)
  have hr : 0 < R := by linarith
  have hρ : 0 < (C+2) * R ^ 3 := by positivity
  exact scalarEnvelope_margins hF.continuous.measurable hSlice hz hρ hW hn
    (fun x p hx => hPoint T hT ht hBand P hP hR hs hDetector ha imaginary j x p n hx)

/-- The corresponding fixed-mode estimate with its angular budget chosen from smoothness. -/
theorem scalarOutgoingSpectrum_outer_margin
    {c : Constants} {A : Shear c} (hK : A.K = actualSymbol c A.cut) (H : Harmonics) (m : ModeIndex)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ G K : ℕ → ℝ, (∀ n, 0 ≤ G n) ∧ (∀ n, 0 ≤ K n) ∧
      ∀ (T : Taper), ContDiff ℝ ∞ T.χ → ∀ {t : ℝ}, 0 < t → tsupport T.χ ⊆ Ici t →
      ∀ (P : ℕ → ℝ), ScalarTaperJetBudget T t P →
      ∀ {R : ℝ}, 1 ≤ R → ∀ {s : Set ℝ}, MeasurableSet s → s ⊆ detectorInterval C R →
      ∀ {a : ℝ → ℂ}, IntegrableOn a s → ∀ (imaginary : Bool) (j : Component) {n : ℕ}, 3 < n →
      let F := scalarOutgoingSpectrum A T s H m a imaginary j
      let W := outerEnvelope (scalarTransportBudget G K P t) n (∫ d in s, ‖a d‖)
      (∀ p, IntegrableOn (fun x => ‖partialPosition F (x,p)‖) (outerRegion C R) ∧
        IntegrableOn (fun x => ‖partialPosition F (x,p)‖ ^ 2) (outerRegion C R)) ∧
      Integrable (scalarMarginBudget F (outerRegion C R)) ∧
      (∫ p, scalarMarginBudget F (outerRegion C R) p) ≤
        exteriorEnvelopeFactor ((C + 2) * R ^ 3) n * W ^ 2 * volume.real (closedBall (0 : Space3) 2) := by
  obtain ⟨K, hK₀, hAng⟩ := scalarOutgoingAngularSymbol_jet_le hK H m
  obtain ⟨G, hSlope⟩ := exists_exteriorSlopeBudget C hC
  exact ⟨G, K, hSlope.1, hK₀, scalarOutgoingSpectrum_outer_margin_of_budgets hK H m C hC K hK₀ hAng G hSlope⟩

/-- The two spatial margins feed the scalar Sobolev budget for either
actual quadrature of the same partial-position wave. -/
theorem scalarOmission_of_spatialMargins {F : Plane → ℂ} (hF : Measurable F)
    (hSlice : ∀ p, Integrable (fun k => F (k,p))) {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hFib : ∀ p, IntegrableOn (fun x => ‖partialPosition F (x,p)‖) (outerRegion C R) ∧
      IntegrableOn (fun x => ‖partialPosition F (x,p)‖ ^ 2) (outerRegion C R))
    (hInner : Integrable (scalarMarginBudget F (innerBall R)))
    (hOuter : Integrable (scalarMarginBudget F (outerRegion C R)))
    (b : Bool) (f : Space3 → QG.ScalarModel.Test)
    (hf : ∀ p x, f p x = quadrature b (partialPosition F (x,p))) :
    Integrable (fun p => scalarSpatialBudget (omittedTest C R hC (f p))) ∧
    (∫ p, scalarSpatialBudget (omittedTest C R hC (f p))) ≤
      (∫ p, scalarMarginBudget F (innerBall R) p) + ∫ p, scalarMarginBudget F (outerRegion C R) p := by
  have hPt p := scalarSpatialBudget_omitted_le hC hR p
    (partialPosition_slice_continuous p (hSlice p)) b (f p) (hf p) (hFib p).1 (hFib p).2
  have hm := scalarSpatialBudget_omitted_measurable hF hC hR b f hf
  have hi := (hInner.add hOuter).mono' hm.aestronglyMeasurable (.of_forall fun p => by
    rw [Real.norm_of_nonneg (by unfold scalarSpatialBudget; positivity)]
    exact hPt p)
  refine ⟨hi, (integral_mono hi (hInner.add hOuter) hPt).trans_eq ?_⟩
  exact integral_add hInner hOuter

end QG.Scalar.Evaporation.TerminalOutgoingScalarOuterMargin
