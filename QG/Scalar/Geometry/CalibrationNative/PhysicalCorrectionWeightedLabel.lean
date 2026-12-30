import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionLabelProduct
import QG.Boson.Removal.Normal

/-! The one-particle label produced by the physical weighted removal. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry.PhysicalCorrectionWeightedLabel
open ScalarModel ScalarModel.BH Boson Boson.Removal Recognition QG.Spectral QG.Scalar.Fields
open PhysicalCorrectionCappedRemoval PhysicalCorrectionLabelProduct PhysicalEnergyWindow
open private mulAmp mulAmp_valid mulAmp_add pair_weight_eq
  from QG.Scalar.Geometry.CalibrationNative.PhysicalEnergyWindow
open private norm_sq_of_toLp from QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionCappedRemoval

variable {H : Hilbert}

private def amplitudeSector (a : Amp) : Sector 1 :=
  fun k i => a (k 0) (i 0)

private theorem amplitudeSector_valid {a : Amp} (ha : Amplitude a) :
    SymmetricSector (amplitudeSector a) := by
  refine ⟨fun i => (ha.1 (i 0)).comp_measurePreserving
    (volume_preserving_funUnique (Fin 1) Space3), ?_, ?_⟩
  · intro σ
    have hσ : σ = Equiv.refl (Fin 1) := by
      apply Equiv.ext
      intro i
      exact Subsingleton.elim _ _
    subst σ
    exact .of_forall fun _ _ => rfl
  · filter_upwards [(volume_preserving_funUnique (Fin 1) Space3).quasiMeasurePreserving.ae ha.2]
      with k hk
    intro i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change Screen (k 0) (a (k 0)) at hk
    simpa [amplitudeSector] using hk

private def amplitudeLabel {a : Amp} (ha : Amplitude a) : OneParticleLabel :=
  (sector_memLp (amplitudeSector_valid ha)).toLp (fun p => amplitudeSector a p.1 p.2)

private theorem amplitudeLabel_ae {a : Amp} (ha : Amplitude a) :
    (amplitudeLabel ha : Modes 1 → ℂ) =ᵐ[dm 1] fun p => a (p.1 0) (p.2 0) :=
  (sector_memLp (amplitudeSector_valid ha)).coeFn_toLp

private theorem amplitudeLabel_norm {a : Amp} (ha : Amplitude a) :
    ‖amplitudeLabel ha‖ = normAmp a := by
  have h := sector_memLp (amplitudeSector_valid ha)
  have hNorm : ‖amplitudeLabel ha‖^2 =
      ∫ p : Modes 1, ‖amplitudeSector a p.1 p.2‖^2 ∂dm 1 := by
    apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _)).mp
    rw [amplitudeLabel, norm_sq_of_toLp h, ofReal_integral_eq_lintegral_ofReal
      (h.integrable_norm_pow (by decide)) (.of_forall fun _ => sq_nonneg _)]
  have hSector : sectorInner (amplitudeSector a) (amplitudeSector a) = pairAmp a a := by
    rw [sectorInner]
    calc
      _ = ∫ k : Shell 1, ∑ i : Component, conj (a (k 0) i) * a (k 0) i := by
        apply integral_congr_ae
        exact .of_forall fun k =>
          Equiv.sum_comp (Equiv.funUnique (Fin 1) Component) (fun i => conj (a (k 0) i) * a (k 0) i)
      _ = _ := (volume_preserving_funUnique (Fin 1) Space3).integral_comp'
        (fun k => ∑ i : Component, conj (a k i) * a k i)
  have hMass : 0 ≤ (pairAmp a a).re := by
    rw [← hSector, ← sector_integral_sq (amplitudeSector_valid ha)]
    exact integral_nonneg fun _ => sq_nonneg _
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  change ‖amplitudeLabel ha‖^2 = (Real.sqrt (pairAmp a a).re)^2
  rw [hNorm, sector_integral_sq (amplitudeSector_valid ha), hSector, Real.sq_sqrt hMass]

private theorem weightedAmp_valid {w : Space3 → ℝ} (hw : Measurable w)
    {W : ℝ} (hW : ∀ k, w k ≤ W) {f : Amp} (hf : Amplitude f) :
    Amplitude (mulAmp (fun k => Real.sqrt (w k)) f) :=
  mulAmp_valid (Real.continuous_sqrt.measurable.comp hw)
    (fun k => by
      change |Real.sqrt (w k)| ≤ Real.sqrt W
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hW k)) hf

/-- Multiplication by the square root of the active weight on the original momentum and spin label. -/
def weightedLabel {w : Space3 → ℝ} (hw : Measurable w)
    {W : ℝ} (hW : ∀ k, w k ≤ W) {f : Amp} (hf : Amplitude f) : OneParticleLabel :=
  amplitudeLabel (weightedAmp_valid hw hW hf)

theorem weightedLabel_ae {w : Space3 → ℝ} (hw : Measurable w)
    {W : ℝ} (hW : ∀ k, w k ≤ W) {f : Amp} (hf : Amplitude f) :
    (weightedLabel hw hW hf : Modes 1 → ℂ) =ᵐ[dm 1]
      fun p => (Real.sqrt (w (p.1 0)) : ℂ) * f (p.1 0) (p.2 0) :=
  amplitudeLabel_ae (weightedAmp_valid hw hW hf)

theorem weightedLabel_add {w : Space3 → ℝ} (hw : Measurable w)
    {W : ℝ} (hW : ∀ k, w k ≤ W) {f z : Amp} (hf : Amplitude f) (hz : Amplitude z) :
    weightedLabel hw hW (amplitude_add hf hz) = weightedLabel hw hW hf + weightedLabel hw hW hz := by
  apply Lp.ext
  filter_upwards [weightedLabel_ae hw hW (amplitude_add hf hz), weightedLabel_ae hw hW hf,
    weightedLabel_ae hw hW hz, Lp.coeFn_add (weightedLabel hw hW hf) (weightedLabel hw hW hz)] with p h₁ h₂ h₃ h₄
  rw [h₁, h₄]
  change _ = (weightedLabel hw hW hf : Modes 1 → ℂ) p + (weightedLabel hw hW hz : Modes 1 → ℂ) p
  rw [h₂, h₃]
  exact mul_add _ _ _

/-- The centre coefficient is the square root of its original active-energy mean. -/
theorem weightedLabel_norm_sq {w : Space3 → ℝ} (hw : Measurable w)
    (hw₀ : ∀ k, 0 ≤ w k) {W : ℝ} (hW : ∀ k, w k ≤ W) {f : Amp} (hf : Amplitude f) :
    ‖weightedLabel hw hW hf‖ ^ 2 = additiveCentreMean w f := by
  unfold weightedLabel
  rw [amplitudeLabel_norm]
  have h := congrArg Complex.re (pair_norm_sq (weightedAmp_valid hw hW hf))
  rw [pair_weight_eq] at h
  simp only [Complex.ofReal_re, ← Complex.ofReal_pow, Real.mul_self_sqrt (hw₀ _)] at h
  simpa only [additiveCentreMean] using h.symm

theorem weightedWave_smul_expVec (S : Sectors H) {w : Space3 → ℝ} (hw : Measurable w)
    {W : ℝ} (hW : ∀ k, w k ≤ W) {z : Amp} (hz : Amplitude z) (c : ℂ) (n : ℕ) :
    weightedWave S w (c • S.expVec z) n =ᵐ[(dm 1).prod (dm n)]
      (pure S (weightedLabel hw hW hz) (c • S.expVec z) n : Modes 1 × Modes n → ℂ) := by
  let v := c • S.expVec z
  have hTail : ∀ᵐ p : Modes 1 × Modes n ∂(dm 1).prod (dm n),
      S.wave n v p.2.1 p.2.2 = c * exponentialSector z n p.2.1 p.2.2 := by
    have h := (Measure.quasiMeasurePreserving_snd (μ := dm 1) (ν := dm n)).ae
      ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell n))) (ν := Measure.count (α := Spins n))).ae
        ((S.wave_smul n c (S.expVec z)).trans ((S.exponential hz n).const_smul c)))
    filter_upwards [h] with p hp
    exact congrFun hp p.2.2
  filter_upwards [ae_join (d := 1) (S.wave_smul (1+n) c (S.expVec z)),
    raw_coherent_ae (d := 1) (n := n) S hz, hTail,
    Measure.quasiMeasurePreserving_fst.ae (weightedLabel_ae hw hW hz),
    pure_ae S (weightedLabel hw hW hz) v n] with p hs hr ht hl hp
  change _ = (pure S (weightedLabel hw hW hz) v n : Modes 1 × Modes n → ℂ) p
  rw [hp, hl, ht, weightedWave]
  have hRaw : raw (S.wave (1+n) v) p.1 p.2 =
      c * raw (S.wave (1+n) (S.expVec z)) p.1 p.2 := by
    simp only [v, Removal.raw, hs, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hRaw, hr]
  simp only [modeProd, Fin.prod_univ_one]
  ring

/-- After Weyl displacement the removed label gains exactly the weighted centre,
while the spectator is displaced by the same original centre. -/
theorem weightedWave_weyl_expVec (S : Sectors H) {w : Space3 → ℝ} (hw : Measurable w)
    {W : ℝ} (hW : ∀ k, w k ≤ W) {f z : Amp} (hf : Amplitude f) (hz : Amplitude z) (n : ℕ) :
    weightedWave S w (S.displacement f (S.expVec z)) n =ᵐ[(dm 1).prod (dm n)]
      (pure S (weightedLabel hw hW hz + weightedLabel hw hW hf)
        (S.displacement f (S.expVec z)) n : Modes 1 × Modes n → ℂ) := by
  rw [S.ordinary hf hz, add_comm (weightedLabel hw hW hz), ← weightedLabel_add hw hW hf hz]
  exact weightedWave_smul_expVec S hw hW (amplitude_add hf hz) (shiftCoeff f z) n

end QG.Scalar.Geometry.PhysicalCorrectionWeightedLabel
