import QG.Scalar.Geometry.Normalization.PriorGaussianOccupationCarrier
import QG.Witness.SpectralStock

/-! Ordinary occupation tails of the finite Gaussian at the physical dilation. -/

noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal Classical

namespace QG.Scalar.Integration

open ScalarModel Boson Recognition Witness QG.Scalar.Geometry.PriorGaussian

variable {H : Hilbert} {ħ : ℝ}

private theorem number_count_expVec_pair (F : Fock H ħ) {I : Set ℝ} (hI : MeasurableSet I)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪F.expVec f, F.number.P I (F.expVec g)⟫_ℂ =
      ∑' n : ℕ, if (n : ℝ) ∈ I then pairAmp f g ^ n / n.factorial else 0 := by
  classical
  let w := F.number.P I (F.expVec g)
  rw [← (F.inner (F.expVec f) w).tsum_eq]
  apply tsum_congr
  intro n
  have hG : F.wave n w =ᵐ[volume] if (n : ℝ) ∈ I then exponentialSector g n else 0 := by
    filter_upwards [F.count I hI n (F.expVec g), F.exponential _ hg n] with k hCut hExp
    by_cases h : (n : ℝ) ∈ I
    · simpa only [h, ite_true, hExp] using hCut
    · simpa only [h, ite_false, Pi.zero_apply] using hCut
  rw [sectorInner_congr (F.exponential _ hf n) hG]
  by_cases h : (n : ℝ) ∈ I
  · simp only [h, ite_true, exponential_inner]
  · simp [h, sectorInner]

/-- A positive physical dilation preserves every occupation projection on
the full Hilbert space. The tested Gram at each occupation is unchanged. -/
theorem fock_number_scaling (F : Fock H ħ) {L : ℝ} (hL : 0 < L)
    {I : Set ℝ} (hI : MeasurableSet I) (v : H.E) :
    F.number.P I (F.scaling L v) = F.scaling L (F.number.P I v) := by
  let U := F.scaling L
  let V := U.toContinuousLinearEquiv.toContinuousLinearMap
  let b (f : {f : Amp // Amplitude f}) := F.expVec f
  have hRange : range b = F.expVec '' {f | Amplitude f} := by
    ext v₀
    exact ⟨fun ⟨f, h⟩ => ⟨f, f.property, h⟩, fun ⟨f, hf, h⟩ => ⟨⟨f, hf⟩, h⟩⟩
  have hTotal : Total b := (totalSpan b).mpr (hRange.symm ▸ F.total)
  have hOps : (F.number.P I).comp V = V.comp (F.number.P I) := by
    apply onTotal hTotal
    intro g
    change F.number.P I (U (F.expVec g)) = U (F.number.P I (F.expVec g))
    apply U.symm.injective
    rw [U.symm_apply_apply]
    apply eqByTotal hTotal
    intro f
    have hPair : ⟪U (F.expVec f), F.number.P I (U (F.expVec g))⟫_ℂ =
        ⟪F.expVec f, F.number.P I (F.expVec g)⟫_ℂ := by
      dsimp only [U]
      rw [F.scalingLaw L hL f f.property, F.scalingLaw L hL g g.property,
        number_count_expVec_pair F hI (dilate_valid hL f.property) (dilate_valid hL g.property),
        number_count_expVec_pair F hI f.property g.property, dilate_pair hL]
    change ⟪F.expVec f, U.symm (F.number.P I (U (F.expVec g)))⟫_ℂ = _
    rw [← U.inner_map_map (F.expVec f) (U.symm (F.number.P I (U (F.expVec g)))),
      U.apply_symm_apply]
    exact hPair
  exact DFunLike.congr_fun hOps v

/-- The exact installed carrier density has the same number law at every
positive dilation, on the ordinary cut where that density is prepared. -/
theorem installedCarrier_numberLaw (F : Fock H ħ) (C : Submodule ℂ RealFrameAmbient)
    (κ : Density (fockCarrier F C)) {L : ℝ} (hL : 0 < L) :
    stateLaw (installCarrierDensity F C κ L) F.number =
      Measure.sum (fun i => F.number.law (κ.vec i : H.E)) := by
  have hLaw (v : H.E) : F.number.law (F.scaling L v) = F.number.law v := by
    let := F.number.finite (F.scaling L v)
    let := F.number.finite v
    apply finiteMeasureExt
    intro I hI
    rw [F.number.mass _ _ hI, F.number.mass _ _ hI, fock_number_scaling F hL hI,
      (F.scaling L).norm_map]
  change Measure.sum (fun i => F.number.law (F.scaling L (κ.vec i : H.E))) = _
  congr 1
  funext i
  exact hLaw _

/-- An occupation moment bound on the exact carrier is a uniform
count-tail bound after every positive dilation. -/
theorem installedCarrier_numberTail (F : Fock H ħ) (C : Submodule ℂ RealFrameAmbient)
    (κ : Density (fockCarrier F C)) {L N : ℝ} (hL : 0 < L) (hN : 0 < N)
    (k : ℕ) {B : ℝ≥0∞}
    (hMoment : (∫⁻ e, ENNReal.ofReal (e ^ k)
      ∂Measure.sum (fun i => F.number.law (κ.vec i : H.E))) ≤ B) :
    stateLaw (installCarrierDensity F C κ L) F.number (Ici N) ≤
      B / ENNReal.ofReal (N ^ k) := by
  rw [installedCarrier_numberLaw F C κ hL]
  let μ := Measure.sum (fun i => F.number.law (κ.vec i : H.E))
  let f : ℝ → ℝ≥0∞ := fun e => ENNReal.ofReal (e ^ k)
  let a := f N
  have hA : a ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hN _)).ne'
  have hF : AEMeasurable f μ := (by fun_prop : Measurable f).aemeasurable
  have hMeas := meas_ge_le_lintegral_div hF hA (show a ≠ ⊤ from ENNReal.ofReal_ne_top)
  have hSub : Ici N ⊆ {e | a ≤ f e} :=
    fun _ he => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hN.le he _)
  exact (measure_mono hSub).trans (hMeas.trans (ENNReal.div_le_div_right hMoment a))

end QG.Scalar.Integration
