import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickReadoutPrice

/-! The rapid omitted-potential error after both exact white readouts. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped ContDiff InnerProductSpace
open QG.Scalar.Evaporation.TerminalContractedShell QG.Scalar.Evaporation.TerminalActualShearSymbol
open QG.Scalar.Binding.PressureFillingWeylHilbert (ComponentSpace)

namespace QG.Scalar.Laboratory

private theorem whiteWickPlaneMomentum_measurable {f : Plane → ℂ} (hf : Measurable f) :
    Measurable (whiteWickPlaneMomentum f) := by
  let F (w : Plane × Plane) :=
    cis (⟪w.2.1, (-w.1).1⟫_ℝ + ⟪w.2.2, (-w.1).2⟫_ℝ) * f w.2
  have hC : Continuous (fun w : Plane × Plane =>
      cis (⟪w.2.1, (-w.1).1⟫_ℝ + ⟪w.2.2, (-w.1).2⟫_ℝ)) := by
    unfold cis
    fun_prop
  have hF : StronglyMeasurable F := (hC.measurable.mul (hf.comp measurable_snd)).stronglyMeasurable
  change Measurable (fun q => ((2 * Real.pi) ^ (-3 : ℝ)) •
    ∫ x, F (q, x) ∂whiteWickPlaneVolume)
  exact (measurable_const (a := (2 * Real.pi) ^ (-3 : ℝ))).smul
    (hF.integral_prod_right' (ν := whiteWickPlaneVolume)).measurable

private theorem weighted_sum_integral_le {ι : Type*} [Fintype ι]
    (w : Plane → ℝ) (hw : Measurable w) (hw₀ : ∀ q, 0 ≤ w q)
    (F : ι → Plane → ℂ) (hF : ∀ t, Measurable (F t))
    (B : ι → ℝ)
    (hB : ∀ t, Integrable (fun q => w q * ‖F t q‖ ^ 2) whiteWickPlaneVolume ∧
      (∫ q, w q * ‖F t q‖ ^ 2 ∂whiteWickPlaneVolume) ≤ B t) :
    Integrable (fun q => w q * ‖∑ t, F t q‖ ^ 2) whiteWickPlaneVolume ∧
      (∫ q, w q * ‖∑ t, F t q‖ ^ 2 ∂whiteWickPlaneVolume) ≤
        (Fintype.card ι : ℝ) * ∑ t, B t := by
  classical
  let n := (Fintype.card ι : ℝ)
  let D (q : Plane) := w q * ‖∑ t, F t q‖ ^ 2
  let M (q : Plane) := n * ∑ t, w q * ‖F t q‖ ^ 2
  have hD : Measurable D := hw.mul ((Finset.measurable_sum _ fun t _ => hF t).norm.pow_const 2)
  have hM : Integrable M whiteWickPlaneVolume :=
    (integrable_finsetSum _ fun t _ => (hB t).1).const_mul n
  have hle (q : Plane) : D q ≤ M q := by
    have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ (fun t => F t q)) 2
    have hC : (∑ t, ‖F t q‖) ^ 2 ≤ n * ∑ t, ‖F t q‖ ^ 2 := by
      simpa [n] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ))
        (fun t => ‖F t q‖)
    exact (mul_le_mul_of_nonneg_left (hn.trans hC) (hw₀ q)).trans_eq (by
      simp only [M, ← Finset.mul_sum]
      ring)
  have hI : Integrable D whiteWickPlaneVolume :=
    hM.mono' hD.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (mul_nonneg (hw₀ q) (sq_nonneg _))]
      exact hle q)
  refine ⟨hI, (integral_mono hI hM hle).trans ?_⟩
  unfold M
  rw [integral_const_mul, integral_finsetSum _ (fun t _ => (hB t).1)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => (hB t).2) (by positivity)

/-- The sum of the literal componentwise omitted spectra with the common
physical Cauchy mask. -/
def whiteWickAttainedOmittedSpectrum (c : Constants) (cut : ShearCut)
    (u L K ℓ : ℝ) (g : ComponentSpace Component) (χ : Test)
    (q : Plane) (r s : Component) : ℂ :=
  ∑ t : Spins 3 × Component, whiteWickPlaneMomentum (whiteWickOmittedPair χ
    (whiteWickCauchyPair_actualGatePosition c cut t.1 r s t.2 u L K ℓ (g t.2))) q

/-- Rapid squared Hilbert error on the full readout, including the sums
over the incoming lift and shear components. The constants are uniform
in the moving gate, the dilation length, the lift, and both outgoing momenta. -/
theorem whiteWickAttainedOmitted_readout_weighted (c : Constants) (cut : ShearCut)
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
              (whiteWickAttainedOmittedSpectrum c cut u L K ℓ g χ q) i j‖ ^ 2
          Integrable H whiteWickPlaneVolume ∧
            (∫ q, H q ∂whiteWickPlaneVolume) ≤ C * (K^(-(N : ℝ)) * G)^2 := by
  classical
  let σ := Spins 3 × Component
  choose C hC hEst using fun (r s : Component) (t : σ) =>
    whiteWickCauchyOmitted_attained_weighted c cut t.1 r s t.2 u hu
      hc₀ hc₁ hν hR hρ hR' (d+4) (e+4) N
  choose n hn J hJ hExt using fun (r s : Component) (t : σ) =>
    whiteWickCauchyPair_attained_exterior c cut t.1 r s t.2 u hu hc₀ hc₁ hν hR hρ N
  let A (r s : Component) := (Fintype.card σ : ℝ) * ∑ t, C r s t
  refine ⟨(12 * ‖fieldScale c.hbar‖)^4 * ∑ r, ∑ s, A r s, ?_, ?_⟩
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ =>
      Finset.sum_nonneg fun s _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => hC r s t))
  filter_upwards [eventually_all.mpr fun r => eventually_all.mpr fun s => eventually_all.mpr (hEst r s),
    eventually_all.mpr fun r => eventually_all.mpr fun s => eventually_all.mpr (hExt r s)]
    with K hK hE
  intro ℓ L hℓ hLo hHi hL hL₁ g G hg hSupp hG χ i j H
  let F (r s : Component) (t : σ) (q : Plane) := whiteWickPlaneMomentum
    (whiteWickOmittedPair χ (whiteWickCauchyPair_actualGatePosition c cut t.1 r s t.2 u L K ℓ (g t.2))) q
  let W (q : Plane) := whiteWickReadoutWeight d q.1 * whiteWickReadoutWeight e q.2
  let E := (K^(-(N : ℝ)) * G)^2
  have hF (r s : Component) (t : σ) : Measurable (F r s t) := by
    have hSmooth := ((hE r s t).2 hLo hHi hL hL₁ (hg t.2) (hSupp t.2)).2.1
    exact whiteWickPlaneMomentum_measurable (whiteWickOmittedPair_contDiff χ hSmooth).continuous.measurable
  have hK₀ : 0 ≤ K := zero_le_one.trans (hE sc sc ((fun _ => sc), sc)).1
  have hG₀ : 0 ≤ G := (ENNReal.toReal_nonneg).trans (hG sc)
  have hBound (r s : Component) (t : σ) :
      Integrable (fun q => W q * ‖F r s t q‖^2) whiteWickPlaneVolume ∧
        (∫ q, W q * ‖F r s t q‖^2 ∂whiteWickPlaneVolume) ≤ C r s t * E := by
    have h := hK r s t hℓ hLo hHi hL hL₁ (hg t.2) (hSupp t.2)
      (whiteWickReadoutWeight d) (whiteWickReadoutWeight e) (whiteWickReadoutWeight_measurable d)
      (whiteWickReadoutWeight_measurable e) (whiteWickReadoutWeight_nonneg d)
      (whiteWickReadoutWeight_nonneg e) (whiteWickReadoutWeight_low d) (whiteWickReadoutWeight_low e)
      (fun k hk => (whiteWickReadoutWeight_high d k hk).le)
      (fun k hk => (whiteWickReadoutWeight_high e k hk).le)
    refine ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left ?_ (hC r s t))⟩
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left (hG t.2) (by positivity)
  have hSum (r s : Component) := weighted_sum_integral_le W
    (((whiteWickReadoutWeight_measurable d).comp measurable_fst).mul
      ((whiteWickReadoutWeight_measurable e).comp measurable_snd))
    (fun q => mul_nonneg (whiteWickReadoutWeight_nonneg _ _) (whiteWickReadoutWeight_nonneg _ _))
    (F r s) (hF r s) (fun t => C r s t * E) (hBound r s)
  have hRead := whiteWickBilateralReadout_weighted_integral_le d e c.hbar
    (whiteWickAttainedOmittedSpectrum c cut u L K ℓ g χ)
    (fun r s => Finset.measurable_sum _ fun t _ => hF r s t)
    (fun r s => A r s * E) i j (fun r s => ⟨(hSum r s).1, (hSum r s).2.trans_eq (by
      dsimp only [A]
      rw [← Finset.sum_mul, mul_assoc])⟩)
  exact ⟨hRead.1, hRead.2.trans_eq (by simp only [← Finset.sum_mul, mul_assoc, E])⟩

end QG.Scalar.Laboratory
