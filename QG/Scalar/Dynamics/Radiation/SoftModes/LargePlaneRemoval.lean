import QG.Scalar.Dynamics.Radiation.SoftModes.PulseContactFlight
import QG.Scalar.Dynamics.Radiation.SoftModes.LargePlanePolar
import QG.Scalar.Fields.Returns.Laws.RareScalarFilters
import QG.Scalar.Fields.Returns.Laws.ReturnWaveDensity

/-! Uniform removal of plane cutoffs in the polarized dual pairing. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open private annularSum annularNeg from QG.Scalar.Fields.Returns.Laws.ReturnWaveDensity
open private planeTriple_ne_zero_ae from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

set_option autoImplicit false

private theorem pulsePlane_mask_integrable {χ : Space3 × Space3 → ℝ} (hχ : Measurable χ)
    (hB : ∀ z, ‖χ z‖ ≤ 1) {f : Space3 × Space3 → ℂ} (hf : Integrable f) :
    Integrable (fun z => (χ z : ℂ) * f z) := by
  apply hf.norm.mono' ((Complex.continuous_ofReal.measurable.comp hχ).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  refine .of_forall fun z => ?_
  change ‖(χ z : ℂ) * f z‖ ≤ ‖f z‖
  rw [norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (hB z)

private theorem pulsePlane_polar_integral {D : Amp → Space3 × Space3 → ℂ}
    (hI : ∀ a, Annular a → Integrable (D a)) {a g : Amp} (ha : Annular a) (hg : Annular g)
    {χ : Space3 × Space3 → ℝ} (hχ : Measurable χ) (hB : ∀ z, ‖χ z‖ ≤ 1) :
    Integrable (fun z => (χ z : ℂ) * pulsePlanePolar D a g z) ∧
      pulsePolar (pulsePlaneIntegral χ D) a g = (∫ z, (χ z : ℂ) * pulsePlanePolar D a g z).re := by
  let U (f : Amp) (z : Space3 × Space3) := (χ z : ℂ) * D f z
  have hplus : Integrable (U (g+a)) := pulsePlane_mask_integrable hχ hB (hI _ (annularSum hg ha))
  have hminus : Integrable (U (g-a)) := pulsePlane_mask_integrable hχ hB
    (hI _ (by rw [sub_eq_add_neg]; exact annularSum hg (annularNeg ha)))
  have hg' : Integrable (U g) := pulsePlane_mask_integrable hχ hB (hI _ hg)
  have hForm : (fun z => (χ z : ℂ) * pulsePlanePolar D a g z) =
      fun z => ((1/2:ℝ) : ℂ) * (U (g+a) z + U (g-a) z - (2:ℂ) * U g z) := by
    funext z
    simp only [pulsePlanePolar, U]
    push_cast
    ring
  rw [hForm]
  refine ⟨((hplus.add hminus).sub (hg'.const_mul (2:ℂ))).const_mul _, ?_⟩
  have hSub : (∫ z, U (g+a) z + U (g-a) z - 2 * U g z) =
      (∫ z, U (g+a) z + U (g-a) z) - ∫ z, 2 * U g z :=
    integral_sub (hplus.add hminus) (hg'.const_mul (2:ℂ))
  rw [integral_const_mul, hSub, integral_add hplus hminus, integral_const_mul,
    Complex.re_ofReal_mul, Complex.sub_re, Complex.add_re]
  change ((∫ z, U (g+a) z).re + (∫ z, U (g-a) z).re - 2 * (∫ z, U g z).re) / 2 = _
  norm_num [Complex.mul_re]
  ring

set_option maxHeartbeats 1000000 in
/-- The cutoff error in the polarized plane integral vanishes uniformly
over annular probes at the local amplitude norm. -/
theorem pulsePlaneIntegral_filter_removal {D : Amp → Space3 × Space3 → ℂ} (hD : PulsePlaneExpansion D)
    (hI : ∀ a, Annular a → Integrable (D a)) {a : Amp} (ha : Annular a) {r R : ℝ}
    (hr : 0 < r) (hR : r < R) (hs : ∀ k, ‖k‖ ∉ Icc r R → a k = 0)
    (χ : ℝ → Space3 × Space3 → ℝ) (hχ : ∀ L, Measurable (χ L))
    (hBound : ∀ L z, ‖χ L z‖ ≤ 1)
    (hLim : ∀ L : ℕ → ℝ, Tendsto L atTop atTop →
      ∀ᵐ z ∂volume, Tendsto (fun n => χ (L n) z) atTop (𝓝 1)) :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ L, 0 ≤ ε L ∧ ∀ g, Annular g →
      |pulsePolar (pulsePlaneIntegral (fun _ => 1) D) a g - pulsePolar (pulsePlaneIntegral (χ L) D) a g| ≤
        ε L * pulseCapNorm (4*R) g := by
  obtain ⟨C,hC,hPolar⟩ := pulsePlanePolar_bound hD ha hr hR hs
  obtain ⟨δ,hδ,hFilter⟩ := pulsePlaneFilter (by linarith : 0 < 2*R) χ hχ hBound hLim
  refine ⟨fun L => C * δ L, by simpa only [mul_zero] using hδ.const_mul C,
    fun L => ⟨mul_nonneg hC (hFilter L).1, fun g hg => ?_⟩⟩
  let P := pulsePlanePolar D a g
  let A (z : Space3 × Space3) := (1:ℂ) * P z
  let B (z : Space3 × Space3) := (χ L z : ℂ) * P z
  let M (z : Space3 × Space3) := ‖χ L z - 1‖ * pulsePlaneWeight (2*R) z * pulsePlaneProbe g z
  obtain ⟨hA,hAE⟩ := pulsePlane_polar_integral hI ha hg measurable_const
    (fun _ => (norm_one : ‖(1:ℝ)‖ = 1).le)
  obtain ⟨hB,hBE⟩ := pulsePlane_polar_integral hI ha hg (hχ L) (hBound L)
  obtain ⟨hM,hPrice⟩ := (hFilter L).2 g hg.1
  have hPoint : ∀ᵐ z ∂volume, ‖A z - B z‖ ≤ C * M z := by
    filter_upwards [hPolar] with z hz
    have he : A z - B z = ((1-χ L z : ℝ) : ℂ) * P z := by
      simp only [A, B, Complex.ofReal_sub, Complex.ofReal_one, sub_mul]
    rw [he, norm_mul, Complex.norm_real, norm_sub_rev]
    calc
      _ ≤ ‖χ L z - 1‖ * (C * pulsePlaneWeight (2*R) z * pulsePlaneProbe g z) :=
        mul_le_mul_of_nonneg_left (hz g) (norm_nonneg _)
      _ = _ := by dsimp only [M]; ring
  rw [hAE, hBE, ← Complex.sub_re, ← integral_sub hA hB]
  change |(∫ z, A z - B z).re| ≤ C * δ L * pulseCapNorm (4*R) g
  calc
    _ ≤ ‖∫ z, A z - B z‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ z, ‖A z - B z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, C * M z := integral_mono_ae (hA.sub hB).norm (hM.const_mul C) hPoint
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc, show 4*R = 2*(2*R) by ring]
      exact mul_le_mul_of_nonneg_left hPrice hC

private theorem pulseShearFlight_shift_continuous (t : ℝ) {f : Amp} (hf : Annular f) (b : Component) :
    Continuous (fun k => shiftAmp (freeFlight t f) k b) := by
  have hF : Continuous (fun k => freeFlight t f k b) := by
    have h : Continuous (fun k : Space3 => Complex.exp (-Complex.I * (t * ‖k‖ : ℝ))) := by fun_prop
    exact h.mul (hf.2.1 b 0).continuous
  have hR : Continuous (fun k => rotateScalar (freeFlight t f) k b) := by
    by_cases hb : b = sc
    · rw [hb]
      change Continuous (fun k => -(-Complex.I * freeFlight t f k sc))
      have hSc : Continuous (fun k => freeFlight t f k sc) := by rwa [hb] at hF
      exact continuous_neg.comp (continuous_const.mul hSc)
    · simpa only [rotateScalar, signAmp, undoScalar, hb, ite_false] using hF
  have hMate : Continuous (fun k => realMate (rotateScalar (freeFlight t f)) k b) :=
    Complex.continuous_conj.comp (hR.comp continuous_neg)
  simp only [shiftAmp, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  exact continuous_const.mul (hR.sub hMate)

/-- Both shear endpoints have integrable densities for annular amplitudes. -/
theorem pulseShearVertex_integrable (c : Constants) (t : ℝ) {f : Amp} (hf : Annular f) :
    Integrable (pulseShearVertex c (freeFlight t f)) := by
  apply pulsePlaneExpansion_integrable (pulsePlaneExpansion_shear c t) hf
  obtain ⟨K,_,_,hK,hSymbol⟩ := cubic_symbol c
  let v := white c.hbar (shiftAmp (freeFlight t f))
  let G (p : Space3 × Space3) := ∑ b, K (planeTriple p) b * ∏ i, v (planeTriple p i) (b i)
  have hV (b : Component) : Measurable (fun k => v k b) := by
    have h : Continuous (fun k : Space3 => ((Real.sqrt (c.hbar * ‖k‖ / 2) : ℝ) : ℂ)) := by fun_prop
    exact (h.mul (pulseShearFlight_shift_continuous t hf b)).measurable
  have hG : Measurable G := by
    apply Finset.measurable_fun_sum _
    intro b _
    refine ((hK b).comp (measurable_pi_iff.mpr fun i => (plane_leg_quasiMeasurePreserving i).measurable)).mul ?_
    exact Finset.measurable_fun_prod _ fun i _ => (hV (b i)).comp (plane_leg_quasiMeasurePreserving i).measurable
  apply hG.aestronglyMeasurable.congr
  filter_upwards [planeTriple_ne_zero_ae] with p hp
  exact ((hSymbol (planeTriple p) hp).1 v).symm

private theorem pulseShearVertex_zero_integrable (c : Constants) {f : Amp} (hf : Annular f) :
    Integrable (pulseShearVertex c f) := by
  simpa only [freeFlight_zero] using pulseShearVertex_integrable c 0 hf

private theorem pulseShearFlight_integral_split (c : Constants) (T : ℝ)
    {χ : Space3 × Space3 → ℝ} (hχ : Measurable χ) (hB : ∀ z, ‖χ z‖ ≤ 1)
    {f : Amp} (hf : Annular f) :
    pulsePlaneIntegral χ (pulseShearFlight c T) f = pulsePlaneIntegral χ (pulseShearVertex c) f -
      pulsePlaneIntegral χ (fun u => pulseShearVertex c (freeFlight T u)) f := by
  simp only [pulsePlaneIntegral, pulseShearFlight, mul_sub]
  rw [integral_sub (pulsePlane_mask_integrable hχ hB (pulseShearVertex_zero_integrable c hf))
    (pulsePlane_mask_integrable hχ hB (pulseShearVertex_integrable c T hf)), Complex.sub_re]

/-- The same cap norm controls removal of the shear filter in the signed
difference of the two flight endpoints. -/
theorem pulseShearFlight_filter_removal (c : Constants) (cut : ShearCut) (T : ℝ)
    {a : Amp} (ha : Annular a) {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hs : ∀ k, ‖k‖ ∉ Icc r R → a k = 0) :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ L, 0 ≤ ε L ∧ ∀ g, Annular g →
      |pulsePolar (pulsePlaneIntegral (fun _ => 1) (pulseShearFlight c T)) a g -
        pulsePolar (pulsePlaneIntegral (rareShearFilter cut L) (pulseShearFlight c T)) a g| ≤
        ε L * pulseCapNorm (4*R) g := by
  have h0 : PulsePlaneExpansion (pulseShearVertex c) := by
    change PulsePlaneExpansion (fun u p => cubicKernel c (white c.hbar (shiftAmp u)) (planeTriple p))
    simpa only [freeFlight_zero] using pulsePlaneExpansion_shear c 0
  obtain ⟨ε₀,hε₀,h₀⟩ := pulsePlaneIntegral_filter_removal h0
    (fun _ => pulseShearVertex_zero_integrable c) ha hr hR hs (rareShearFilter cut)
    (rareShearFilter_measurable cut) (rareShearFilter_contract cut) (rareShearFilter_tendsto_ae cut)
  obtain ⟨ε₁,hε₁,h₁⟩ := pulsePlaneIntegral_filter_removal (pulsePlaneExpansion_shear c T)
    (fun _ => pulseShearVertex_integrable c T) ha hr hR hs (rareShearFilter cut)
    (rareShearFilter_measurable cut) (rareShearFilter_contract cut) (rareShearFilter_tendsto_ae cut)
  refine ⟨fun L => ε₀ L + ε₁ L, by simpa only [add_zero] using hε₀.add hε₁,
    fun L => ⟨add_nonneg (h₀ L).1 (h₁ L).1, fun g hg => ?_⟩⟩
  have hSplit {χ : Space3 × Space3 → ℝ} (hχ : Measurable χ) (hB : ∀ z, ‖χ z‖ ≤ 1) :
      pulsePolar (pulsePlaneIntegral χ (pulseShearFlight c T)) a g =
        pulsePolar (pulsePlaneIntegral χ (pulseShearVertex c)) a g -
          pulsePolar (pulsePlaneIntegral χ (fun u => pulseShearVertex c (freeFlight T u))) a g := by
    have hplus := annularSum hg ha
    have hminus : Annular (g-a) := by rw [sub_eq_add_neg]; exact annularSum hg (annularNeg ha)
    simp only [pulsePolar, pulseShearFlight_integral_split c T hχ hB hplus,
      pulseShearFlight_integral_split c T hχ hB hminus, pulseShearFlight_integral_split c T hχ hB hg]
    ring
  rw [hSplit measurable_const (fun _ => (norm_one : ‖(1:ℝ)‖ = 1).le),
    hSplit (rareShearFilter_measurable cut L) (rareShearFilter_contract cut L), sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add ((h₀ L).2 g hg) ((h₁ L).2 g hg)).trans_eq (by ring))

end QG.Scalar.Dynamics.Radiation
