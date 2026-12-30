import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOutgoingScalarOuterMargin
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularSupNorm

/-! Uniform scalar estimates for the canonical terminal angular cut.
The retained basis uses the literal aperture and its half-threshold
radial synthesis on the detector's physical distance interval. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Classical ComplexConjugate ContDiff ENNReal Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson QG.Recognition QG.Scalar.Laboratory QG.Scalar.Barriers

namespace QG.Scalar.Evaporation.TerminalOutgoingScalarUniformMargins

open TerminalActualShearIntegratedJets TerminalActualShearSymbol TerminalAngularJetBounds
open TerminalAngularSupNorm TerminalAngularTranslation TerminalCauchySymbolBounds
open TerminalContractedPhase TerminalContractedPotentials TerminalContractedShell TerminalCottonInverse
open TerminalInnerLocalization TerminalOuterLocalization TerminalOuterSymbolBudget
open TerminalOutgoingScalarInnerMargin TerminalOutgoingScalarOmission
open TerminalOutgoingScalarOuterMargin TerminalOutgoingScalarSymbolRates
open TerminalRadialPacketTail TerminalRadialWindow TerminalTaperDerivatives
open TerminalShellAmplitude (omittedTest)
open private outgoingCutWindow outgoingCutWindow_bounds outgoingCutWindow_floor_pos
  retainedAngularDensity jet_neg_add_const jet_conj jet_sum
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearIntegratedJets
open private scalarRotation from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedPhase
open private directionalJet_mul_le from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets
open private log_two_add_scale_ge_one from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearRatioJets
open private outgoingAngularDensity outgoingAngularDensity_smoothAt outgoingAngularDensity_homogeneous
  whiteRaw_jet_le scalarAngularTerm_data scalarAngularBudget_nonneg
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOutgoingScalarSymbolRates

set_option maxHeartbeats 1600000

private abbrev angularRow (m : ModeIndex) (x : Angle) (b : Component) : ℂ :=
  (angularFiber modes m x.val b : ℂ)

private theorem angularRow_mem {m : ModeIndex} {L : ℕ} (hm : m.type = .scalar)
    (hdegree : m.degree ≤ L) : angularRow m ∈ scalarModeCutSpan L :=
  Submodule.subset_span ⟨⟨m, hm, hdegree⟩, rfl⟩

private theorem angularRow_norm (m : ModeIndex) : solidL2Norm (packedAngular (angularRow m)) = 1 := by
  have h := solidL2Norm_modeSum_sq (modes := modes) {m} (fun _ => 1)
  have hs : (fun x => ∑ i ∈ ({m} : Finset ModeIndex), (1 : ℂ) •
      Records.solidModeVector modes i x) = packedAngular (angularRow m) := by
    funext x
    simp [packedAngular, Records.solidModeVector]
  rw [hs] at h
  have he : solidL2Norm (packedAngular (angularRow m)) ^ 2 = (1 : ℝ) ^ 2 := by
    simpa only [Finset.sum_singleton, norm_one] using h
  exact le_antisymm ((sq_le_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp he.le)
    ((sq_le_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp he.ge)

private theorem angleCut_size {R : ℝ} (hR : 1 ≤ R) :
    (angularCut R : ℝ) + 3 ≤ 4 * R ^ (1 / 3 : ℝ) := by
  have hp := Real.one_le_rpow hR (by norm_num : 0 ≤ (1 / 3 : ℝ))
  have hf := Nat.floor_le (zero_le_one.trans hp)
  unfold angularCut
  linarith

private theorem canonicalAngularExtension_jet_le :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧
      ∀ {R : ℝ}, 1 ≤ R → ∀ (m : ModeIndex), m.type = .scalar → m.degree ≤ angularCut R →
        ∀ (b : Component) (n : ℕ) (u k : Space3), ‖u‖ = 1 → ‖k‖ = 1 →
          ‖directionalJet u n (angularExtension (fun x => angularRow m x b)) k‖ ≤
            B n * R ^ (1 + (n : ℝ) / 3) := by
  obtain ⟨P, hP, hSup⟩ := canonicalCut_pointwise_le
  choose D hD hJet using angularDegree_jet_le
  refine ⟨fun n => D n * P * 4 ^ (n + 3), fun n => mul_nonneg (mul_nonneg (hD n) hP) (by positivity), ?_⟩
  intro R hR m hm hd b n u k hu hk
  let d := angularCut R
  have hf : angularRow m ∈ scalarModeCutSpan d := angularRow_mem hm hd
  have hPt (x : Angle) : ‖angularRow m x b‖ ≤ P * ((d : ℝ) + 3) ^ 2 := by
    simpa [angularRow_norm m] using hSup hf (Submodule.zero_mem (tensorCutSpan d)) x b
  have hdeg := scalarModeCutSpan_angularDegree hf b
  have hR₀ := zero_lt_one.trans_le hR
  calc
    _ ≤ D n * (P * ((d : ℝ) + 3) ^ 2) * ((d : ℝ) + 1) ^ (n + 1) :=
      hJet n hdeg hPt u k hu hk
    _ ≤ D n * (P * ((d : ℝ) + 3) ^ 2) * ((d : ℝ) + 3) ^ (n + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (mul_nonneg (hD n) (mul_nonneg hP (sq_nonneg _)))
    _ = D n * P * ((d : ℝ) + 3) ^ (n + 3) := by
      rw [show n + 3 = 2 + (n + 1) by omega, pow_add]
      ring
    _ ≤ D n * P * (4 * R ^ (1 / 3 : ℝ)) ^ (n + 3) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (angleCut_size hR) _) (mul_nonneg (hD n) hP)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hR₀.le, show (1 / 3 : ℝ) * (↑(n + 3) : ℝ) =
        1 + (n : ℝ) / 3 by push_cast; ring]
      ring

private theorem density_eq_extension (m : ModeIndex) (b : Component) :
    outgoingAngularDensity modes m b = fun k =>
      (scalarRotation b * (‖k‖⁻¹ : ℝ)) * angularExtension (fun x => angularRow m x b) k := by
  funext k
  by_cases hk : k = 0
  · subst k
    simp [outgoingAngularDensity, retainedAngularDensity, angularExtension]
  · have hτ : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    simp only [outgoingAngularDensity, retainedAngularDensity, angularExtension, hk, dite_false,
      direction, angularRow, Complex.ofReal_inv]
    field_simp [hτ, Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)]

private theorem canonicalDensity_jet_le :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧
      ∀ {R : ℝ}, 1 ≤ R → ∀ (m : ModeIndex), m.type = .scalar → m.degree ≤ angularCut R →
        ∀ (b : Component) (n : ℕ) (u k : Space3), ‖u‖ = 1 → k ≠ 0 →
          ‖directionalJet u n (outgoingAngularDensity modes m b) k‖ ≤
            (B n * R ^ (1 + (n : ℝ) / 3)) * ‖k‖ ^ (-1 - (n : ℝ)) := by
  let w (b : Component) (k : Space3) : ℂ := scalarRotation b * (‖k‖⁻¹ : ℝ)
  have hW (b : Component) (k : Space3) (hk : k ≠ 0) : ContDiffAt ℝ ∞ (w b) k :=
    contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp k
      ((contDiffAt_norm ℝ hk).inv (norm_ne_zero_iff.mpr hk)))
  have hHom (b : Component) : Homogeneous (-1) (w b) := by
    intro r hr k hk
    simp [w, norm_smul, Real.norm_of_nonneg hr.le, mul_inv_rev, Real.rpow_neg_one,
      Complex.real_smul, mul_comm, mul_left_comm]
  obtain ⟨D, hD, hAng⟩ := canonicalAngularExtension_jet_le
  choose C hC hWJ using fun (b : Component) (j : ℕ) => homogeneous_jet_le (-1) (hW b) (hHom b) j
  let E (n : ℕ) := ∑ b, C b n
  have hE (n : ℕ) : 0 ≤ E n := Finset.sum_nonneg fun b _ => hC b n
  refine ⟨leibnizConstant E D, leibnizConstant_nonneg hE hD, ?_⟩
  intro R hR m hm hd b n u k hu hk
  apply homogeneous_jet_le_of_sphere (fun _ => outgoingAngularDensity_smoothAt modes m b)
    (outgoingAngularDensity_homogeneous modes m b) n _ hu hk
  intro v y hv hy
  let S := R ^ (1 / 3 : ℝ)
  have hR₀ := zero_lt_one.trans_le hR
  have hS : 1 ≤ S := Real.one_le_rpow hR (by norm_num)
  have hy₀ := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  let F := angularExtension (fun x => angularRow m x b)
  have hF : ContDiffAt ℝ ∞ F y :=
    angularExtension_smooth (scalarModeCutSpan_angularDegree (angularRow_mem hm hd) b) hy₀
  have hw (j : ℕ) : ‖directionalJet v j (w b) y‖ ≤ E j * S ^ j := by
    have hb : ‖directionalJet v j (w b) y‖ ≤ C b j := by
      simpa only [hy, Real.one_rpow, mul_one] using hWJ b j v y hv hy₀
    exact hb.trans ((Finset.single_le_sum (fun c _ => hC c j) (Finset.mem_univ b)).trans
      (le_mul_of_one_le_right (hE j) (one_le_pow₀ hS)))
  have hf (j : ℕ) : ‖directionalJet v j F y‖ ≤ (D j * R) * S ^ j := by
    refine (hAng hR m hm hd b j v y hv hy).trans_eq ?_
    rw [show (1 + (j : ℝ) / 3) = 1 + (1 / 3 : ℝ) * (j : ℝ) by ring,
      Real.rpow_add hR₀, Real.rpow_one, Real.rpow_mul_natCast hR₀.le]
    simp only [S, mul_assoc]
  rw [density_eq_extension]
  refine (directionalJet_mul_le v y n (hW b y hy₀) hF (zero_le_one.trans hS) hE hw hf).trans_eq ?_
  rw [show (1 + (n : ℝ) / 3) = 1 + (1 / 3 : ℝ) * (n : ℝ) by ring,
    Real.rpow_add hR₀, Real.rpow_one, Real.rpow_mul_natCast hR₀.le]
  simp only [leibnizConstant, Finset.sum_mul, S]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- One angular jet sequence works simultaneously for every canonical
normalized scalar row below the growing physical degree cutoff. -/
theorem canonicalScalar_angularBudget :
    ∀ (c : Constants) (A : Shear c), A.K = actualSymbol c A.cut →
      ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ ∀ {R : ℝ}, 1 ≤ R →
        ∀ (m : ModeIndex), m.type = .scalar → m.degree ≤ angularCut R →
          ∀ {t : ℝ}, 0 < t → ∀ (k p u : Space3) (j : Component) (n : ℕ),
            (k,p) ∈ outgoingCutWindow t → ‖u‖ = 1 →
            ‖directionalJet u n (fun l => scalarOutgoingAngularSymbol A modes m j (l,p)) k‖ ≤
              scalarAngularBudget (fun i => B i * R ^ (1 + (i : ℝ) / 3)) t n := by
  intro c A hK
  obtain ⟨B, hB, hRaw⟩ := whiteRaw_jet_le c A.cut
  obtain ⟨D, hD, hDen⟩ := canonicalDensity_jet_le
  let J (n : ℕ) := ∑ _ : Spins 3, leibnizConstant B D n
  have hJ (n : ℕ) : 0 ≤ J n := Finset.sum_nonneg fun _ _ => leibnizConstant_nonneg hB hD n
  refine ⟨J, hJ, ?_⟩
  intro R hR m hm hd t ht k p u j n hk hu
  let Z := scalarSymbolScale t
  let Q := Real.log (2 + 2 / t)
  let S := R ^ (1 / 3 : ℝ)
  have hR₀ := zero_lt_one.trans_le hR
  have hS : 1 ≤ S := Real.one_le_rpow hR (by norm_num)
  have hs₀ : 0 ≤ S := zero_le_one.trans hS
  have hRad := (outgoingCutWindow_bounds hk).2.2
  have hRet₀ : -(k+p) ≠ 0 := neg_ne_zero.mpr (norm_pos_iff.mp (ht.trans_le hRad.1))
  have hQ : 1 ≤ Q := log_two_add_scale_ge_one ((le_div_iff₀ ht).mpr (by simpa only [one_mul] using hRad.1.trans hRad.2))
  have hInv : t⁻¹ ≤ Z := by
    have hl : 1 ≤ Real.sqrt Q := (Real.le_sqrt zero_le_one (zero_le_one.trans hQ)).mpr (by simpa using hQ)
    have ha : t⁻¹ ≤ 2 / t := by rw [div_eq_mul_inv]; linarith [inv_nonneg.mpr ht.le]
    exact ha.trans (le_mul_of_one_le_right (by positivity : 0 ≤ 2 / t) hl)
  have hZ : 0 ≤ Z := (inv_nonneg.mpr ht.le).trans hInv
  have hZS : Z ≤ Z * S := le_mul_of_one_le_right hZ hS
  let Raw := fun (b : Spins 3) (l : Space3) =>
    inverseWhiteFactor c.hbar sc l * A.K (translatedTriple (l+p,p)) b
  let Ang := fun (b : Spins 3) (l : Space3) => outgoingAngularDensity modes m (b 0) (-(l+p))
  obtain ⟨hRawAt, hAngAt⟩ := scalarAngularTerm_data hK modes m ht hk
  have hLeg (i : Fin 3) : translatedTriple (k+p,p) i ≠ 0 :=
    norm_pos_iff.mp ((outgoingCutWindow_floor_pos ht).trans_le (hk.2 i).1)
  have hRawJ (b : Spins 3) (i : ℕ) : ‖directionalJet u i (Raw b) k‖ ≤ (B i * Q) * (Z*S) ^ i :=
    (by simpa only [Raw, hK] using hRaw ht k p u i b hRad.1 hLeg hu :
      ‖directionalJet u i (Raw b) k‖ ≤ (B i * Q) * Z ^ i).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hZ hZS i) (mul_nonneg (hB i) (zero_le_one.trans hQ)))
  have hAngJ (b : Spins 3) (i : ℕ) : ‖directionalJet u i (Ang b) k‖ ≤
      (D i * R * t⁻¹) * (Z*S) ^ i := by
    have hAt := outgoingAngularDensity_smoothAt modes m (b 0) hRet₀
    change ‖directionalJet u i (fun l => outgoingAngularDensity modes m (b 0) (-(l+p))) k‖ ≤ _
    rw [jet_neg_add_const u k p i hAt]
    have hb := hDen hR m hm hd (b 0) i (-u) (-(k+p)) (by simpa using hu) hRet₀
    rw [show -1 - (i : ℝ) = -((i + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← inv_pow, norm_neg, pow_succ,
      show 1 + (i : ℝ) / 3 = 1 + (1 / 3 : ℝ) * (i : ℝ) by ring,
      Real.rpow_add hR₀, Real.rpow_one, Real.rpow_mul_natCast hR₀.le] at hb
    have hr := inv_anti₀ ht hRad.1
    have hr₀ := inv_nonneg.mpr (norm_nonneg (k+p))
    refine hb.trans ?_
    calc
      _ = (D i * R * ‖k+p‖⁻¹) * (‖k+p‖⁻¹ * S) ^ i := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left hr (mul_nonneg (hD i) hR₀.le))
        (pow_le_pow_left₀ (mul_nonneg hr₀ hs₀) (mul_le_mul_of_nonneg_right (hr.trans hInv) hs₀) i)
        (pow_nonneg (mul_nonneg hr₀ hs₀) _) (mul_nonneg (mul_nonneg (hD i) hR₀.le) (inv_nonneg.mpr ht.le))
  let f := fun (b : Spins 3) (l : Space3) => if (b 1,b 2) = (sc,j) then Raw b l * Ang b l else 0
  have hf (b : Spins 3) : ContDiffAt ℝ ∞ (f b) k := by
    by_cases hb : (b 1,b 2) = (sc,j)
    · simpa only [f, hb, ite_true] using (hRawAt b).mul (hAngAt b)
    · simpa only [f, hb, ite_false] using
        (contDiffAt_const (c := (0 : ℂ)) (𝕜 := ℝ) (n := ∞) (x := k))
  have hj (b : Spins 3) : ‖directionalJet u n (f b) k‖ ≤
      leibnizConstant B D n * R * t⁻¹ * Q * (Z*S) ^ n := by
    by_cases hb : (b 1,b 2) = (sc,j)
    · simp only [f, hb, ite_true]
      refine (directionalJet_mul_le u k n (hRawAt b) (hAngAt b) (mul_nonneg hZ hs₀)
        (fun i => mul_nonneg (hB i) (zero_le_one.trans hQ)) (hRawJ b) (hAngJ b)).trans_eq ?_
      simp only [leibnizConstant, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · have hz : directionalJet u n (fun _ : Space3 => (0 : ℂ)) k = 0 := by
        rw [directionalJet_eq_iteratedDeriv _ _ _ contDiffAt_const]
        cases n <;> simp
      simp only [f, hb, ite_false, hz, norm_zero]
      positivity [leibnizConstant_nonneg hB hD n]
  change ‖directionalJet u n (fun l => conj (∑ b, f b l)) k‖ ≤ _
  rw [jet_conj u k n (ContDiffAt.sum fun b _ => hf b),
    Complex.norm_conj, jet_sum Finset.univ u k n (fun b _ => hf b)]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hj b)).trans_eq ?_
  unfold scalarAngularBudget
  beta_reduce
  rw [show 1 + (n : ℝ) / 3 = 1 + (1 / 3 : ℝ) * (n : ℝ) by ring,
    Real.rpow_add hR₀, Real.rpow_one, Real.rpow_mul_natCast hR₀.le]
  simp only [J, Z, Q, S, mul_pow, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring


private theorem detectorInterval_finite (C R : ℝ) : volume (detectorInterval C R) < ⊤ :=
  isCompact_Icc.measure_lt_top

private theorem detectorInterval_mass_le {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) :
    (volume : Measure ℝ).real (detectorInterval C R) ≤ (C + 1) * R ^ 3 := by
  rw [Measure.real, detectorInterval, Real.volume_Icc, ENNReal.toReal_ofReal']
  exact max_le_iff.mpr ⟨sub_le_self _ (by positivity), by positivity⟩

/-- The single coefficient operator supplied by half-threshold spectral
synthesis works for every retained normalized basis row, on the same
positive detector interval and in its Lebesgue L¹ norm. -/
theorem retainedDetector_radialEvaluation (T : TerminalRadialWindow.Taper) {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    {ι : Type} (b : HilbertBasis ι ℂ radialHilbert.E) (keep : Finset ι) (w : ι → ℝ)
    (hEigen : ∀ i, concentration T (detectorInterval C R) measurableSet_Icc (b i) = (w i : ℂ) • b i)
    (hkeep : ∀ i ∈ keep, 1 / 2 ≤ w i) :
    ∃ L : TerminalRadialWindow.Radial →L[ℂ] TerminalRadialWindow.Radial, ‖L‖ ^ 2 ≤ 2 ∧
      ∀ i : keep,
        (⇑(b i) : ℝ → ℂ) =ᵐ[volume] radialEvaluation T (detectorInterval C R) (L (b i)) ∧
        IntegrableOn (⇑(L (b i))) (detectorInterval C R) ∧
        (∫ d in detectorInterval C R, ‖L (b i) d‖) ≤ Real.sqrt (2 * (C + 1)) * R ^ (3 / 2 : ℝ) := by
  let s := detectorInterval C R
  let μ := (volume : Measure ℝ).restrict s
  have hs : MeasurableSet s := measurableSet_Icc
  have hfin : volume s < ⊤ := detectorInterval_finite C R
  let : IsFiniteMeasure μ := ⟨by rwa [Measure.restrict_apply_univ]⟩
  obtain ⟨L, hL, hrows⟩ := retained_radialEvaluation T hs hfin b keep w hEigen hkeep
  refine ⟨L, hL, fun i => ?_⟩
  obtain ⟨hrow,henergy⟩ := hrows i
  let a := L (b i)
  have ha : MemLp (⇑a) 2 μ := (Lp.memLp a).restrict s
  refine ⟨hrow, ha.integrable (by norm_num), ?_⟩
  have hb := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun _ => 1) (g := fun d => ‖a d‖)
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => norm_nonneg _)
    (by simpa using (memLp_const (1 : ℝ) : MemLp _ 2 μ)) (by simpa using ha.norm)
  simp only [one_mul, Real.rpow_two, one_pow, integral_const, smul_eq_mul, mul_one,
    ← Real.sqrt_eq_rpow] at hb
  rw [show μ.real univ = volume.real s from measureReal_restrict_apply_univ s] at hb
  have hR₀ := zero_lt_one.trans_le hR
  calc
    _ ≤ Real.sqrt (volume.real s) * Real.sqrt (∫ d in s, ‖a d‖ ^ 2) := hb
    _ ≤ Real.sqrt ((C+1) * R ^ 3) * Real.sqrt 2 :=
      mul_le_mul (Real.sqrt_le_sqrt (detectorInterval_mass_le hC hR)) henergy (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ C + 1), Real.sqrt_eq_rpow (R ^ (3 : ℕ)),
        ← Real.rpow_natCast R 3, ← Real.rpow_mul hR₀.le, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
      norm_num
      ring


/-- The half-threshold list on the actual detector interval carries a
single normalized source coefficient operator. Its rank and projection
defect are those of the same radial read. -/
theorem exists_retainedDetector_synthesis {C R W : ℝ} (hC : 0 ≤ C)
    (hR : 1 ≤ R) (hR₀ : 0 < R) (hW : 1 ≤ W) :
    let T := terminalAperture R W hR₀ hW
    let s := detectorInterval C R
    ∃ (ι : Type) (b : HilbertBasis ι ℂ radialHilbert.E) (keep : Finset ι)
      (w : ι → ℝ) (L : TerminalRadialWindow.Radial →L[ℂ] TerminalRadialWindow.Radial),
      (∀ i, concentration T s measurableSet_Icc (b i) = (w i : ℂ) • b i) ∧
      (∀ i, i ∈ keep ↔ 1 / 2 ≤ w i) ∧
      (keep.card : ℝ) ≤ (volume s).toReal * ((∫ k, (T.χ k) ^ 2) / Real.pi) ∧
      (∀ v : TerminalRadialWindow.Radial, ‖v - QG.Witness.truncate b keep v‖ ^ 2 ≤
        2 * (‖v‖ ^ 2 - ‖read T s measurableSet_Icc v‖ ^ 2)) ∧
      ‖L‖ ^ 2 ≤ 2 ∧
      ∀ i : keep, (⇑(b i) : ℝ → ℂ) =ᵐ[volume] radialEvaluation T s (L (b i)) ∧
        IntegrableOn (⇑(L (b i))) s ∧
        (∫ d in s, ‖L (b i) d‖) ≤ Real.sqrt (2 * (C + 1)) * R ^ (3 / 2 : ℝ) := by
  intro T s
  obtain ⟨ι,b,keep,w,hEigen,hKeep,hRank,hDefect⟩ :=
    exists_halfThreshold T measurableSet_Icc (detectorInterval_finite C R)
  obtain ⟨L,hL,hRows⟩ := retainedDetector_radialEvaluation T hC hR b keep w hEigen
    (fun i hi => (hKeep i).mp hi)
  exact ⟨ι,b,keep,w,L,hEigen,hKeep,hRank,hDefect,hL,hRows⟩

open private scalarOutgoingSpectrum_smooth from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearIntegratedJets
open private scalarOutgoingSpectrum_compact from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOutgoingScalarOmission
open private radialJacobianBudget_nonneg from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOutgoingScalarInnerMargin
open private radialL2 from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOutgoingScalarOuterMargin

/-- This bound for both scalar quadratures uses one set of derivative
constants across every normalized retained angular row. The test in
the conclusion has the original physical quadrature identification;
operator bounds on a material number graph remain separate inputs. -/
theorem canonicalScalar_detectorOmission
    {c : Constants} {A : Shear c} (hK : A.K = actualSymbol c A.cut) (C : ℝ) (hC : 0 ≤ C) :
    ∃ G B P : ℕ → ℝ, (∀ i, 0 ≤ G i) ∧ (∀ i, 0 ≤ B i) ∧ (∀ i, 0 ≤ P i) ∧
      ∀ {R W : ℝ} (hR : 64 ≤ R) (hR₀ : 0 < R) (hW : 1 ≤ W)
        (m : ModeIndex), m.type = .scalar → m.degree ≤ angularCut R →
      ∀ {a : ℝ → ℂ}, IntegrableOn a (detectorInterval C R) →
      ∀ {M : ℝ}, (∫ d in detectorInterval C R, ‖a d‖) ≤ M →
      ∀ (imaginary : Bool) (j : Component) (b : Bool) (f : Space3 → Test),
      let T := terminalAperture R W hR₀ hW
      let t := (2 * R * W ^ 12)⁻¹
      let K := fun i => B i * R ^ (1 + (i : ℝ) / 3)
      let P₀ := fun i => P i * (2 * R * W ^ 12) ^ i
      let F := scalarOutgoingSpectrum A T (detectorInterval C R) modes m a imaginary j
      (∀ p x, f p x = quadrature b (partialPosition F (x,p))) →
      ∀ (nInner : ℕ) {nOuter : ℕ}, 3 < nOuter →
        let D := leibnizConstant (scalarAngularBudget K t) P₀
        let δ := R ^ (5 / 2 : ℝ) / 4
        let V := (volume : Measure Space3).real (innerBall R)
        let L := (2 * Real.pi) ^ (-3 / 2 : ℝ) * solid.real univ *
          (2 * leibnizConstant radialJacobianBudget D nInner) * (M / δ ^ nInner)
        let U := outerEnvelope (scalarTransportBudget G K P₀ t) nOuter M
        Integrable (fun p => scalarSpatialBudget (omittedTest C R hC (f p))) ∧
        (∫ p, scalarSpatialBudget (omittedTest C R hC (f p))) ≤
          (4 * Real.pi * ((2 * Real.pi) ^ (-3 / 2 : ℝ)) ^ 2 * V + 1) *
            (L ^ 2 * V * volume.real (closedBall (0 : Space3) 2)) +
          exteriorEnvelopeFactor ((C + 2) * R ^ 3) nOuter * U ^ 2 *
            volume.real (closedBall (0 : Space3) 2) := by
  obtain ⟨G,hG⟩ := exists_exteriorSlopeBudget C hC
  obtain ⟨B,hB,hAngular⟩ := canonicalScalar_angularBudget c A hK
  obtain ⟨P,hP₀,hTaper⟩ := terminalAperture_scalarTaperJetBudget
  refine ⟨G,B,P,hG.1,hB,hP₀,?_⟩
  intro R W hR hR₀ hW m hm hd a ha M hM imaginary j b f
  dsimp only
  intro hf ni no hn
  let T := terminalAperture R W hR₀ hW
  let t := (2 * R * W ^ 12)⁻¹
  let K := fun i => B i * R ^ (1 + (i : ℝ) / 3)
  let P₀ := fun i => P i * (2 * R * W ^ 12) ^ i
  let s := detectorInterval C R
  let F := scalarOutgoingSpectrum A T s modes m a imaginary j
  let D := leibnizConstant (scalarAngularBudget K t) P₀
  let δ := R ^ (5 / 2 : ℝ) / 4
  let V := (volume : Measure Space3).real (innerBall R)
  let L (x : ℝ) := (2 * Real.pi) ^ (-3 / 2 : ℝ) * solid.real univ *
    (2 * leibnizConstant radialJacobianBudget D ni) * (x / δ ^ ni)
  let U (x : ℝ) := outerEnvelope (scalarTransportBudget G K P₀ t) no x
  let mass := ∫ d in s, ‖a d‖
  have hR₁ : 1 ≤ R := by linarith
  have hW₀ := zero_lt_one.trans_le hW
  have ht : 0 < t := by dsimp only [t]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hK₀ (i : ℕ) : 0 ≤ K i := mul_nonneg (hB i) (Real.rpow_nonneg hR₀.le _)
  have hQ : ∀ {r : ℝ}, 0 < r → ∀ (k p u : Space3) (j : Component) (n : ℕ),
      (k,p) ∈ outgoingCutWindow r → ‖u‖ = 1 →
        ‖directionalJet u n (fun l => scalarOutgoingAngularSymbol A modes m j (l,p)) k‖ ≤
          scalarAngularBudget K r n :=
    fun {r} hr => hAngular hR₁ m hm hd (t := r) hr
  have hPlateau := terminalAperture_plateau R W hR₀ hW
  have hSupp : tsupport T.χ ⊆ Ici t := fun _ hx => (hPlateau.2.1 hx).1
  have hs : MeasurableSet s := measurableSet_Icc
  have hsD : s ⊆ closedBall (0 : ℝ) ((C + 1) * R ^ 3) := by
    intro d hd
    have hLower : 0 ≤ R ^ (5 / 2 : ℝ) / 2 := by positivity
    obtain ⟨hLo,hHi⟩ := hd
    rwa [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (hLower.trans hLo)]
  have hP := hTaper R W hR₀ hW
  obtain ⟨hInner,hIn⟩ := scalarOutgoingSpectrum_inner_margin_of_angular_budget hK modes m K hK₀ hQ
    T hPlateau.1 ht hSupp P₀ hP hs hsD ha imaginary j R ni hδ
    (fun d hd => sourceGap_detectorInterval hR hd)
  obtain ⟨hOuterFib,hOuter,hOut⟩ := scalarOutgoingSpectrum_outer_margin_of_budgets hK modes m C hC K hK₀ hQ
    G hG T hPlateau.1 ht hSupp P₀ hP hR₁ hs (subset_refl s) ha imaginary j hn
  have hF : ContDiff ℝ ∞ F :=
    scalarOutgoingSpectrum_smooth hK T hPlateau.1 ht hSupp hs hsD modes m ha imaginary j
  have hComp := (scalarOutgoingSpectrum_compact hK T ht hSupp s modes m a imaginary j).2
  have hSlice (p : Space3) : Integrable (fun k => F (k,p)) :=
    (hF.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport (hComp p)
  obtain ⟨hi,hBoth⟩ := scalarOmission_of_spatialMargins hF.continuous.measurable
    hSlice hC hR₁ hOuterFib hInner hOuter b f hf
  have hLC : 0 ≤ (2 * Real.pi) ^ (-3 / 2 : ℝ) * solid.real univ *
      (2 * leibnizConstant radialJacobianBudget D ni) := by
    have hJ := leibnizConstant_nonneg radialJacobianBudget_nonneg
      (leibnizConstant_nonneg (scalarAngularBudget_nonneg hK₀ ht) hP.1) ni
    positivity
  have hUC : 0 ≤ (2 * Real.pi) ^ (-3 / 2 : ℝ) * scalarTransportBudget G K P₀ t no 0 := by
    have hKt (i : ℕ) : 0 ≤ G i * t⁻¹ ^ i := mul_nonneg (hG.1 i) (pow_nonneg (inv_nonneg.mpr ht.le) _)
    have hBt (i : ℕ) : 0 ≤ volume.real (closedBall (0 : Space3) 2) * D i :=
      mul_nonneg measureReal_nonneg (leibnizConstant_nonneg (scalarAngularBudget_nonneg hK₀ ht) hP.1 i)
    exact mul_nonneg (by positivity) (transportConstant_nonneg hKt hBt no 0)
  have hMass₀ : 0 ≤ mass := integral_nonneg fun _ => norm_nonneg _
  have hLs : L mass ^ 2 ≤ L M ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hLC (div_nonneg hMass₀ (pow_nonneg hδ.le _)))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hM (pow_nonneg hδ.le _)) hLC) 2
  have hUs : U mass ^ 2 ≤ U M ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hUC hMass₀) (mul_le_mul_of_nonneg_left hM hUC) 2
  have hExt : 0 ≤ exteriorEnvelopeFactor ((C + 2) * R ^ 3) no := by
    have hNo : (3 : ℝ) < no := by exact_mod_cast hn
    have hDen : 0 < 2 * (no : ℝ) - 3 := by linarith
    unfold exteriorEnvelopeFactor radialL2
    exact add_nonneg (by positivity) (by positivity)
  refine ⟨hi, (hBoth.trans (add_le_add hIn hOut)).trans ?_⟩
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLs measureReal_nonneg) measureReal_nonneg)
      (by have : 0 ≤ volume.real (innerBall R) := measureReal_nonneg; positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUs hExt) measureReal_nonneg)

private theorem leibnizConstant_le_scale {u v B P : ℕ → ℝ} {M S : ℝ}
    (hS : 0 ≤ S) (hM : 0 ≤ M) (hB : ∀ i, 0 ≤ B i) (hv : ∀ i, 0 ≤ v i)
    (hU : ∀ i, u i ≤ B i * M * S ^ i) (hV : ∀ i, v i ≤ P i * S ^ i) (n : ℕ) :
    leibnizConstant u v n ≤ leibnizConstant B P n * M * S ^ n := by
  unfold leibnizConstant
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hchoose : 0 ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
  have hj : i + (n - i) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  calc
    _ ≤ (n.choose i : ℝ) * (B i * M * S ^ i) * (P (n - i) * S ^ (n - i)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hU i) hchoose) (hV (n - i)) (hv _)
        (mul_nonneg hchoose (mul_nonneg (mul_nonneg (hB i) hM) (pow_nonneg hS _)))
    _ = _ := by
      rw [show S ^ n = S ^ i * S ^ (n - i) from
        (congrArg (fun e : ℕ => S ^ e) hj).symm.trans (pow_add S i (n - i))]
      ring

/-- The reciprocal-frequency scale and the growing angular degree use the
same budget for each derivative of the tapered scalar symbol. The
initial amplitude is charged once, after the radius and ratio cut. -/
theorem canonicalScalar_taperedAngularBudget_scale {B P : ℕ → ℝ} {R t : ℝ}
    (hR : 1 ≤ R) (ht : 0 < t) (ht₂ : t ≤ 2)
    (hB : ∀ i, 0 ≤ B i) (hP : ∀ i, 0 ≤ P i) :
    let K := fun i => B i * R ^ (1 + (i : ℝ) / 3)
    let S := scalarSymbolScale t * R ^ (1 / 3 : ℝ)
    let M := R * t⁻¹ * Real.log (2 + 2 / t)
    t⁻¹ ≤ S ∧ 0 ≤ M ∧
    ∀ i, leibnizConstant (scalarAngularBudget K t) (fun j => P j * t⁻¹ ^ j) i ≤
      leibnizConstant B P i * M * S ^ i := by
  intro K S M
  have hR₀ := zero_lt_one.trans_le hR
  have hQ : 1 ≤ Real.log (2 + 2 / t) :=
    log_two_add_scale_ge_one ((le_div_iff₀ ht).mpr (by simpa only [one_mul] using ht₂))
  have hL : 1 ≤ Real.sqrt (Real.log (2 + 2 / t)) :=
    (Real.le_sqrt zero_le_one (zero_le_one.trans hQ)).mpr (by simpa using hQ)
  have hZ : t⁻¹ ≤ scalarSymbolScale t := by
    have hu : t⁻¹ ≤ 2 / t := by rw [div_eq_mul_inv]; linarith [inv_nonneg.mpr ht.le]
    exact hu.trans (le_mul_of_one_le_right (by positivity) hL)
  have ht₀ := inv_nonneg.mpr ht.le
  have hS : t⁻¹ ≤ S := hZ.trans
    (le_mul_of_one_le_right (ht₀.trans hZ) (Real.one_le_rpow hR (by norm_num)))
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hR₀.le ht₀) (zero_le_one.trans hQ)
  refine ⟨hS,hM,?_⟩
  apply leibnizConstant_le_scale (ht₀.trans hS) hM hB
    (fun j => mul_nonneg (hP j) (pow_nonneg ht₀ _)) _ _
  · intro j
    unfold scalarAngularBudget
    change B j * R ^ (1 + (j : ℝ) / 3) * t⁻¹ * Real.log (2 + 2 / t) *
      scalarSymbolScale t ^ j ≤ B j * M * S ^ j
    rw [show 1 + (j : ℝ) / 3 = 1 + (1 / 3 : ℝ) * (j : ℝ) by ring, Real.rpow_add hR₀,
      Real.rpow_one, Real.rpow_mul_natCast hR₀.le]
    dsimp only [M,S]
    rw [mul_pow]
    apply le_of_eq
    ring
  · intro j
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀ hS _) (hP j)

/-- The exterior normalized slope adds no larger derivative scale to
the tapered scalar angular bound. -/
theorem canonicalScalar_outerTransport_scale {G B P : ℕ → ℝ} {R t : ℝ}
    (hR : 1 ≤ R) (ht : 0 < t) (ht₂ : t ≤ 2) (hG : ∀ i, 0 ≤ G i)
    (hB : ∀ i, 0 ≤ B i) (hP : ∀ i, 0 ≤ P i) (n m : ℕ) :
    let K := fun i => B i * R ^ (1 + (i : ℝ) / 3)
    let S := scalarSymbolScale t * R ^ (1 / 3 : ℝ)
    let M := R * t⁻¹ * Real.log (2 + 2 / t)
    scalarTransportBudget G K (fun j => P j * t⁻¹ ^ j) t n m ≤
      transportConstant G (fun i => volume.real (closedBall (0 : Space3) 2) *
        leibnizConstant B P i) n m * M * S ^ (n+m) := by
  intro K S M
  obtain ⟨hS,hM,hD⟩ := canonicalScalar_taperedAngularBudget_scale hR ht ht₂ hB hP
  apply scalarTransportBudget_le_commonScale ht hS hM hG
    (fun i => mul_nonneg measureReal_nonneg (leibnizConstant_nonneg hB hP i)) _ n m
  intro i
  exact (mul_le_mul_of_nonneg_left (hD i) measureReal_nonneg).trans_eq (by ring)

/-- Radial integration on the inner ball has the same derivative scale;
the Cartesian Jacobian contributes only its fixed coefficient list. -/
theorem canonicalScalar_innerRadial_scale {B P : ℕ → ℝ} {R t : ℝ}
    (hR : 1 ≤ R) (ht : 0 < t) (ht₁ : t ≤ 1) (hB : ∀ i, 0 ≤ B i)
    (hP : ∀ i, 0 ≤ P i) (n : ℕ) :
    let K := fun i => B i * R ^ (1 + (i : ℝ) / 3)
    let S := scalarSymbolScale t * R ^ (1 / 3 : ℝ)
    let M := R * t⁻¹ * Real.log (2 + 2 / t)
    leibnizConstant radialJacobianBudget
      (leibnizConstant (scalarAngularBudget K t) (fun j => P j * t⁻¹ ^ j)) n ≤
        leibnizConstant radialJacobianBudget (leibnizConstant B P) n * M * S ^ n := by
  intro K S M
  obtain ⟨hS,hM,hD⟩ := canonicalScalar_taperedAngularBudget_scale hR ht
    (ht₁.trans (by norm_num)) hB hP
  have ht' : 1 ≤ t⁻¹ := by simpa only [inv_one] using inv_anti₀ ht ht₁
  have hS₁ : 1 ≤ S := ht'.trans hS
  unfold leibnizConstant
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hp : 0 ≤ (n.choose i : ℝ) * radialJacobianBudget i :=
    mul_nonneg (Nat.cast_nonneg _) (radialJacobianBudget_nonneg _)
  have hidx : n - i ≤ n := Nat.sub_le _ _
  have hCoeff := leibnizConstant_nonneg hB hP (n-i)
  calc
    _ ≤ ((n.choose i : ℝ) * radialJacobianBudget i) *
        (leibnizConstant B P (n-i) * M * S ^ (n-i)) :=
      mul_le_mul_of_nonneg_left (hD (n-i)) hp
    _ = ((n.choose i : ℝ) * radialJacobianBudget i * leibnizConstant B P (n-i) * M) *
        S ^ (n-i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS₁ hidx)
      (mul_nonneg (mul_nonneg hp hCoeff) hM)


end QG.Scalar.Evaporation.TerminalOutgoingScalarUniformMargins
