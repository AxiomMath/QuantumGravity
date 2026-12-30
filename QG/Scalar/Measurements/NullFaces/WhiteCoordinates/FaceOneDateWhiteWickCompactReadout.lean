import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickAttainedReadout
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickPlaneInversion

/-! The omitted spectrum is the exact difference from the two compact masks. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped FourierTransform InnerProductSpace ContDiff
open QG.Scalar.Evaporation.TerminalContractedShell QG.Scalar.Evaporation.TerminalActualShearSymbol
open QG.Scalar.Binding.PressureFillingWeylHilbert (ComponentSpace)

namespace QG.Scalar.Laboratory

open private wick_cis_norm from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickOutgoingPhase

private theorem whiteWickSumInput_smooth {M : Plane → ℂ} (hM : ContDiff ℝ ∞ M)
    (s : ℝ) {g : Space3 → ℂ} (hg : Integrable g) {R : ℝ}
    (hgR : ∀ᵐ z ∂volume, R < ‖z‖ → g z = 0) :
    ContDiff ℝ ∞ (whiteWickSumInput s M g) := by
  have hF : ContDiff ℝ ∞ (𝓕 g) := Real.contDiff_fourier fun n _ => by
    refine (hg.norm.const_mul (|R| ^ n)).mono'
      (((continuous_norm.pow n).aestronglyMeasurable).mul hg.norm.aestronglyMeasurable) ?_
    filter_upwards [hgR] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases h : R < ‖z‖
    · simp [hz h]
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) ((le_of_not_gt h).trans (le_abs_self R)) _) (norm_nonneg _)
  let L (q : Plane) : Space3 := (s / (2 * Real.pi)) • (q.1 + q.2)
  have hL : ContDiff ℝ ∞ L := (contDiff_fst.add contDiff_snd).const_smul _
  have hEq : whiteWickSumInput s M g = fun q => M q * (𝓕 g) (L q) := by
    funext q
    rw [whiteWickSumInput, Real.fourier_eq']
    congr 1
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    unfold L cis
    simp only [real_inner_smul_right, smul_eq_mul]
    congr 2
    rw [real_inner_comm z (q.1 + q.2)]
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [hEq]
  exact hM.mul (hF.comp hL)

private theorem maskedPair_integrable (χ : Test) (hχ : HasCompactSupport (χ : Space3 → ℝ))
    {U : Plane → ℂ} (hU : Continuous U) :
    Integrable (fun x => ((χ x.1 : ℂ) * (χ x.2 : ℂ)) * U x) whiteWickPlaneVolume := by
  let f (x : Plane) := ((χ x.1 : ℂ) * (χ x.2 : ℂ)) * U x
  have hC : Continuous f :=
    (((Complex.continuous_ofReal.comp χ.continuous).comp continuous_fst).mul
      ((Complex.continuous_ofReal.comp χ.continuous).comp continuous_snd)).mul hU
  have hs : tsupport f ⊆ tsupport (χ : Space3 → ℝ) ×ˢ tsupport (χ : Space3 → ℝ) := by
    refine closure_minimal ?_ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro x hx
    constructor
    · by_contra h
      exact hx (by simp [f, image_eq_zero_of_notMem_tsupport h])
    · by_contra h
      exact hx (by simp [f, image_eq_zero_of_notMem_tsupport h])
  exact hC.integrable_of_hasCompactSupport ((hχ.prod hχ).of_isClosed_subset (isClosed_tsupport _) hs)

/-- The Fourier cut and the Fourier error sum to the original momentum
component. The physical normalization is exact. -/
theorem whiteWickPlaneMomentum_mask_add_omitted {M : Plane → ℂ}
    (hM : ContDiff ℝ ∞ M) (hMc : HasCompactSupport M) (χ : Test)
    (hχ : HasCompactSupport (χ : Space3 → ℝ)) (q : Plane) :
    let U := whiteWickPlanePosition M
    whiteWickPlaneMomentum (fun x => ((χ x.1 : ℂ) * (χ x.2 : ℂ)) * U x) q +
      whiteWickPlaneMomentum (whiteWickOmittedPair χ U) q = M q := by
  let U := whiteWickPlanePosition M
  let A (x : Plane) := ((χ x.1 : ℂ) * (χ x.2 : ℂ)) * U x
  let B := whiteWickOmittedPair χ U
  have hU : Integrable U whiteWickPlaneVolume := whiteWickPlanePosition_integrable hM hMc
  have hA : Integrable A whiteWickPlaneVolume :=
    maskedPair_integrable χ hχ (whiteWickPlanePosition_contDiff hM.continuous hMc).continuous
  have hBA : B = U - A := by
    funext x
    simp only [B, whiteWickOmittedPair, Pi.sub_apply, A]
    ring
  let P (x : Plane) := cis (⟪x.1, (-q).1⟫_ℝ + ⟪x.2, (-q).2⟫_ℝ)
  have hP : Continuous P := by unfold P cis; fun_prop
  have hint {f : Plane → ℂ} (hf : Integrable f whiteWickPlaneVolume) :
      Integrable (fun x => P x * f x) whiteWickPlaneVolume :=
    hf.norm.mono' (hP.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (ae_of_all _ fun x => by simp [P, wick_cis_norm])
  rw [← whiteWickPlaneMomentum_position hM hMc q]
  change whiteWickPlaneMomentum A q + whiteWickPlaneMomentum B q = whiteWickPlaneMomentum U q
  rw [hBA]
  unfold whiteWickPlaneMomentum whiteWickPlanePosition
  change _ • (∫ x, P x * A x ∂whiteWickPlaneVolume) + _ •
    (∫ x, P x * (U x - A x) ∂whiteWickPlaneVolume) = _ •
    (∫ x, P x * U x ∂whiteWickPlaneVolume)
  simp only [mul_sub, integral_sub (hint hU) (hint hA), smul_sub]
  abel

/-- The actual cut component after forwarding the same two compact masks
and summing both the shear spins and incoming Cartesian components. -/
def whiteWickAttainedCompactSpectrum (c : Constants) (cut : ShearCut)
    (u L K ℓ : ℝ) (g : ComponentSpace Component) (χ : Test)
    (q : Plane) (r s : Component) : ℂ :=
  ∑ t : Spins 3 × Component, whiteWickPlaneMomentum (fun x =>
    ((χ x.1 : ℂ) * (χ x.2 : ℂ)) *
      whiteWickCauchyPair_actualGatePosition c cut t.1 r s t.2 u L K ℓ (g t.2) x) q

/-- At the attained scale the sealed omitted-pair expression is the exact
transform-side error of the literal compact two-leg potential. -/
theorem whiteWickAttainedCompact_add_omitted (c : Constants) (cut : ShearCut)
    (u : ℝ) (hu : 0 ≤ u)
    {c₀ c₁ ν R : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hν : 0 < ν) :
    ∀ᶠ K : ℝ in atTop, ∀ {ℓ L : ℝ},
        c₀*K^(3/2 : ℝ) ≤ ℓ → ℓ ≤ c₁*K^(3/2 : ℝ) →
        ν*K^(-1/4 : ℝ) ≤ L → L ≤ 1 →
        ∀ (g : ComponentSpace Component),
        (∀ t, MemLp (g t : Space3 → ℂ) 2 volume) →
        (∀ t, ∀ᵐ z ∂volume, R < ‖z‖ → g t z = 0) →
        ∀ (χ : Test), HasCompactSupport (χ : Space3 → ℝ) →
        ∀ (q : Plane) (r s : Component),
          whiteWickAttainedCompactSpectrum c cut u L K ℓ g χ q r s +
            whiteWickAttainedOmittedSpectrum c cut u L K ℓ g χ q r s =
            whiteWickCauchyPair_fullSymbol c cut u L K ℓ g q r s := by
  classical
  obtain ⟨_, _, _, _, hScale⟩ := whiteWickAttained_powers hc₀ hc₁ hν
  filter_upwards [hScale] with K hK
  intro ℓ L hLo hHi hL hL₁ g hg hgR χ hχ q r s
  obtain ⟨hℓ, hL₀, hU, _⟩ := hK.2 hLo hHi hL hL₁
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have hK₀ := zero_lt_one.trans_le hK.1
  unfold whiteWickAttainedCompactSpectrum whiteWickAttainedOmittedSpectrum whiteWickCauchyPair_fullSymbol
  rw [← Finset.sum_add_distrib, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨_, _, hG⟩ := whiteWickCauchyPair_normalizedGate_fderiv_le c cut a r s t u hu
  obtain ⟨hM, hMs, _⟩ := hG hℓ₀ hK₀ hL₀ hL₁ hU
  let M := whiteWickCauchyPair_actualGateSymbol c cut a r s t u L K ℓ
  have hMc : HasCompactSupport M := (isCompact_closedBall (0 : Plane) 2).of_isClosed_subset
    (isClosed_tsupport _) hMs
  have hgI := (whiteWickCompactLift_l1 R (hg t) (hgR t)).1
  exact whiteWickPlaneMomentum_mask_add_omitted
    (whiteWickSumInput_smooth hM (-ℓ) hgI (hgR t))
    (whiteWickSumInput_hasCompactSupport hMc (-ℓ) (g t)) χ hχ q

private theorem bilateralReadout_add (h : ℝ) (q : Plane) (U V : Component → Fibre)
    (i j : Component) :
    whiteWickBilateralReadout h q (U + V) i j =
      whiteWickBilateralReadout h q U i j + whiteWickBilateralReadout h q V i j := by
  unfold whiteWickBilateralReadout
  simp only [Pi.add_apply, map_add]
  change whiteWickCauchyReadout h q.1
    ((fun a => whiteWickCauchyReadout h q.2 (U a) j) +
      (fun a => whiteWickCauchyReadout h q.2 (V a) j)) i = _
  rw [map_add]
  rfl

/-- The actual compact readout error has rapid squared weighted norm.
The theorem compares the two readouts themselves on the same lift, at the
same length and moving gate, with the original pair of Cauchy masks. -/
theorem whiteWickAttainedCompact_readout_error (c : Constants) (cut : ShearCut)
    (u : ℝ) (hu : 0 ≤ u)
    {c₀ c₁ ν R ρ R' : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hν : 0 < ν)
    (hR : 0 ≤ R) (hρ : 0 < ρ) (hR' : R+ρ < R') (d e N : ℕ) :
    ∃ C ≥ 0, ∀ᶠ K : ℝ in atTop, ∀ {ℓ L : ℝ}
        (hℓ : 0 < ℓ), c₀*K^(3/2 : ℝ) ≤ ℓ → ℓ ≤ c₁*K^(3/2 : ℝ) →
        ν*K^(-1/4 : ℝ) ≤ L → L ≤ 1 →
        ∀ (g : ComponentSpace Component) (G : ℝ),
        (∀ t, MemLp (g t : Space3 → ℂ) 2 volume) →
        (∀ t, ∀ᵐ z ∂volume, R < ‖z‖ → g t z = 0) →
        (∀ t, (eLpNorm (g t : Space3 → ℂ) 2 volume).toReal ≤ G) →
        let χ := oneDateCauchyMask (mul_pos hℓ (show 0 < R+ρ by linarith))
          (mul_lt_mul_of_pos_left hR' hℓ)
        ∀ i j : Component,
          let H (q : Plane) := ((max 1 ‖q.1‖ ^ d) * (max 1 ‖q.2‖ ^ e)) ^ 2 *
            ‖whiteWickBilateralReadout c.hbar q
                (whiteWickCauchyPair_fullSymbol c cut u L K ℓ g q) i j -
              whiteWickBilateralReadout c.hbar q
                (whiteWickAttainedCompactSpectrum c cut u L K ℓ g χ q) i j‖ ^ 2
          Integrable H whiteWickPlaneVolume ∧
            (∫ q, H q ∂whiteWickPlaneVolume) ≤ C * (K^(-(N : ℝ)) * G)^2 := by
  obtain ⟨C, hC, hErr⟩ := whiteWickAttainedOmitted_readout_weighted c cut u hu hc₀ hc₁ hν
    hR hρ hR' d e N
  refine ⟨C, hC, ?_⟩
  filter_upwards [hErr, whiteWickAttainedCompact_add_omitted c cut u hu hc₀ hc₁ hν (R := R)]
    with K hErr hEq
  intro ℓ L hℓ hLo hHi hL hL₁ g G hg hgR hG χ i j H
  have hχ : HasCompactSupport (χ : Space3 → ℝ) := by
    change IsCompact (tsupport (χ : Space3 → ℝ))
    rw [show tsupport (χ : Space3 → ℝ) = Metric.closedBall 0 (ℓ * R') from
      oneDateCauchyMask_support _ _]
    exact isCompact_closedBall _ _
  have hSplit (q : Plane) :
      whiteWickCauchyPair_fullSymbol c cut u L K ℓ g q =
        whiteWickAttainedCompactSpectrum c cut u L K ℓ g χ q +
          whiteWickAttainedOmittedSpectrum c cut u L K ℓ g χ q :=
    funext fun r => funext fun s => (hEq hLo hHi hL hL₁ g hg hgR χ hχ q r s).symm
  have hRead (q : Plane) :
      whiteWickBilateralReadout c.hbar q (whiteWickCauchyPair_fullSymbol c cut u L K ℓ g q) i j -
        whiteWickBilateralReadout c.hbar q (whiteWickAttainedCompactSpectrum c cut u L K ℓ g χ q) i j =
        whiteWickBilateralReadout c.hbar q (whiteWickAttainedOmittedSpectrum c cut u L K ℓ g χ q) i j := by
    rw [hSplit, bilateralReadout_add]
    abel
  dsimp only [H]
  simp_rw [hRead]
  exact hErr hℓ hLo hHi hL hL₁ g G hg hgR hG i j

end QG.Scalar.Laboratory
