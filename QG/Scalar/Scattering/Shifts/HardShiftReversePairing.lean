import QG.Scalar.Scattering.Shifts.HardShiftReverseRow
import QG.Scalar.Scattering.Shifts.HardShiftCartesian
import QG.Scalar.Scattering.Shifts.HardShiftSymmetricPairing

/-! Disintegration over the conserved spatial total for the complex
transpose of the marked hard-shift row. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

local instance reversePairingPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

local instance reversePairingLegSFinite : SFinite occupationLegMeasure := by
  unfold occupationLegMeasure
  infer_instance

local instance reversePairingSampleSFinite : SFinite sampleMeasure := by
  unfold sampleMeasure
  infer_instance

local instance reversePairingFibreSFinite : SFinite hardShiftOutgoingFibreMeasure := by
  unfold hardShiftOutgoingFibreMeasure
  infer_instance

private def hardShiftOutputEquiv : Space3 × HardShiftOutgoingFibre ≃ᵐ HardShiftOutput :=
  MeasurableEquiv.prodAssoc.symm.trans
    (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl (Space3 × Angle)))

private theorem hardShiftOutputEquiv_preserves :
    MeasurePreserving hardShiftOutputEquiv
      ((volume : Measure Space3).prod hardShiftOutgoingFibreMeasure)
      ((volume : Measure Four).prod (occupationLegMeasure.prod phaseTwo)) := by
  let μ := (volume : Measure ℝ)
  let ν := (volume : Measure Space3)
  let ρ := occupationLegMeasure.prod phaseTwo
  have h₀ := (measurePreserving_prodAssoc ν μ ρ).symm MeasurableEquiv.prodAssoc
  have h₁ := (Measure.measurePreserving_swap (μ := ν) (ν := μ)).prod
    (MeasurePreserving.id ρ)
  exact h₁.comp h₀

theorem hardShiftOutputMeasure_integral_fixedTotal {f : Shell 3 → ℂ}
    (hf : Measurable f) (hI : Integrable f (occupationSpectralMeasure 1)) :
    (∫ k, f k ∂occupationSpectralMeasure 1) =
      ∫ v : Space3, ∫ o : HardShiftOutgoingFibre,
        hardShiftOutputDomain.indicator (f ∘ hardShiftOutputMap) (hardShiftToOutput v o)
          ∂hardShiftOutgoingFibreMeasure := by
  let F := hardShiftOutputDomain.indicator (f ∘ hardShiftOutputMap)
  have hg := (hardShiftOutputMeasure_integrable_iff hf).mp hI
  have hF : Integrable F ((volume : Measure Four).prod (occupationLegMeasure.prod phaseTwo)) :=
    (integrable_indicator_iff measurableSet_hardShiftOutputDomain).mpr hg
  have hComp := (hardShiftOutputEquiv_preserves.integrable_comp_emb
    hardShiftOutputEquiv.measurableEmbedding).mpr hF
  calc
    _ = ∫ z, f (hardShiftOutputMap z) ∂hardShiftOutputMeasure :=
      hardShiftOutputMeasure_integral hf
    _ = ∫ z, F z ∂(volume : Measure Four).prod (occupationLegMeasure.prod phaseTwo) :=
      (integral_indicator measurableSet_hardShiftOutputDomain).symm
    _ = ∫ y : Space3 × HardShiftOutgoingFibre, F (hardShiftOutputEquiv y)
        ∂(volume : Measure Space3).prod hardShiftOutgoingFibreMeasure :=
      (hardShiftOutputEquiv_preserves.integral_comp hardShiftOutputEquiv.measurableEmbedding F).symm
    _ = _ := integral_prod _ hComp

private theorem hardShiftPairSpectral_eq : pairSpectral = occupationSpectralMeasure 0 := by
  have hp : (volume : Measure (Shell 2)).restrict pairTimelike = volume := by
    simpa only [occupationFirstPairTimelike_zero] using restrict_occupationFirstPairTimelike 0
  rw [pairSpectral, hp, occupationSpectralMeasure]

private def hardShiftInputEquiv : Space3 × Sample ≃ᵐ Four × Angle :=
  MeasurableEquiv.prodAssoc.symm.trans
    (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl Angle))

private theorem hardShiftInputEquiv_preserves :
    MeasurePreserving hardShiftInputEquiv ((volume : Measure Space3).prod sampleMeasure)
      ((volume : Measure Four).prod phaseTwo) := by
  have h₀ := (measurePreserving_prodAssoc (volume : Measure Space3) (volume : Measure ℝ)
    phaseTwo).symm MeasurableEquiv.prodAssoc
  have h₁ := (Measure.measurePreserving_swap (μ := (volume : Measure Space3))
    (ν := (volume : Measure ℝ))).prod (MeasurePreserving.id phaseTwo)
  exact h₁.comp h₀

theorem hardShiftInputMeasure_integral_fixedTotal {f : Shell 2 → ℂ}
    (hf : Measurable f) (hI : Integrable f (occupationSpectralMeasure 0)) :
    (∫ p, f p ∂occupationSpectralMeasure 0) =
      ∫ v : Space3, ∫ z : Sample,
        (futureCone ×ˢ (univ : Set Angle)).indicator
          (fun x => f (boostedRestPair x.1 x.2)) ((z.1,v),z.2) ∂sampleMeasure := by
  let C := futureCone ×ˢ (univ : Set Angle)
  let G := fun x : Four × Angle => f (boostedRestPair x.1 x.2)
  let F := C.indicator G
  have hC : MeasurableSet C := isOpen_futureCone.measurableSet.prod MeasurableSet.univ
  have hPr : (volume.restrict futureCone).prod phaseTwo =
      ((volume : Measure Four).prod phaseTwo).restrict C := by
    unfold C
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := (volume : Measure Four)) (ν := phaseTwo)
        futureCone (univ : Set Angle))
  have hμ : occupationSpectralMeasure 0 =
      Measure.map (fun x : Four × Angle => boostedRestPair x.1 x.2)
        (((volume : Measure Four).prod phaseTwo).restrict C) := by
    rw [← hardShiftPairSpectral_eq, pairSpectral_eq_map, hPr]
  have hG : Integrable G (((volume : Measure Four).prod phaseTwo).restrict C) := by
    rw [hμ] at hI
    exact (integrable_map_measure hf.aestronglyMeasurable
      measurable_boostedRestPair.aemeasurable).mp hI
  have hF : Integrable F ((volume : Measure Four).prod phaseTwo) :=
    (integrable_indicator_iff hC).mpr hG
  have hComp := (hardShiftInputEquiv_preserves.integrable_comp_emb
    hardShiftInputEquiv.measurableEmbedding).mpr hF
  calc
    _ = ∫ x, G x ∂((volume : Measure Four).prod phaseTwo).restrict C := by
      rw [hμ, integral_map measurable_boostedRestPair.aemeasurable hf.aestronglyMeasurable]
    _ = ∫ x, F x ∂(volume : Measure Four).prod phaseTwo := (integral_indicator hC).symm
    _ = ∫ y : Space3 × Sample, F (hardShiftInputEquiv y) ∂(volume : Measure Space3).prod sampleMeasure :=
      (hardShiftInputEquiv_preserves.integral_comp hardShiftInputEquiv.measurableEmbedding F).symm
    _ = _ := integral_prod _ hComp

/-- Exact spin-summed matrix row at fixed total. Absolute integrability of
the physical two-shell and marked output pairing is an explicit premise. -/
theorem hardShiftReverseRow_component_pairing (c : Constants) (B D t : ℝ)
    (v : Space3) (a : Spins 3) {w : Sector 3} {u : Sector 2}
    (hu : ∀ s, Measurable (fun p => u p s))
    (hI : ∀ (i : Fin 2) (s : Spins 2), Integrable (fun y : HardShiftOutgoingFibre × Sample =>
      conj (w (hardShiftOutputMap (hardShiftToOutput v y.1)) a) *
        (cis (t*(y.1.1-y.2.1)/c.hbar) *
          ((hardShiftReverseCoeff c B D v i a s y.1 y.2 : ℂ) *
            u (hardShiftIncomingPair v y.2) s)))
      (hardShiftOutgoingFibreMeasure.prod sampleMeasure)) :
    (∫ o : HardShiftOutgoingFibre,
      conj (w (hardShiftOutputMap (hardShiftToOutput v o)) a) *
        hardShiftOutputDomain.indicator
          (fun out => hardShiftFreeMarked c B D t u (hardShiftOutputMap out) a)
          (hardShiftToOutput v o) ∂hardShiftOutgoingFibreMeasure) =
    ∑ i : Fin 2, ∑ s : Spins 2, ∫ z : Sample, conj (hardShiftReverseRow c B D t v i a s w z) *
      u (hardShiftIncomingPair v z) s ∂sampleMeasure := by
  let H (i : Fin 2) (s : Spins 2) (o : HardShiftOutgoingFibre) (z : Sample) :=
    conj (w (hardShiftOutputMap (hardShiftToOutput v o)) a) *
      (cis (t*(o.1-z.1)/c.hbar) *
        ((hardShiftReverseCoeff c B D v i a s o z : ℂ) *
          u (hardShiftIncomingPair v z) s))
  have hInt (i : Fin 2) (s : Spins 2) :
      Integrable (fun o => ∫ z, H i s o z ∂sampleMeasure) hardShiftOutgoingFibreMeasure :=
    (hI i s).integral_prod_left
  have hsec : ∀ᵐ o ∂hardShiftOutgoingFibreMeasure, ∀ (i : Fin 2) (s : Spins 2),
      Integrable (H i s o) sampleMeasure := by
    simp only [ae_all_iff]
    exact fun i s => (hI i s).prod_right_ae
  calc
    _ = ∫ o : HardShiftOutgoingFibre,
        ∑ i : Fin 2, ∑ s : Spins 2, ∫ z : Sample, H i s o z ∂sampleMeasure
          ∂hardShiftOutgoingFibreMeasure := by
      apply integral_congr_ae
      filter_upwards [hsec] with o ho
      rw [hardShiftFreeMarked_eq_fixedTotalRows c B D t v o a hu, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← integral_const_mul]
      simp_rw [Finset.mul_sum]
      exact integral_finsetSum _ (fun s _ => ho i s)
    _ = ∑ i : Fin 2, ∑ s : Spins 2,
        ∫ o : HardShiftOutgoingFibre, ∫ z : Sample, H i s o z ∂sampleMeasure
          ∂hardShiftOutgoingFibreMeasure := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun s _ => hInt i s))]
      exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun s _ => hInt i s))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro s _
      simp_rw [H, integral_const_mul]
      exact hardShiftReverseRow_pairing c B D t v i a s w u (hI i s)


open private measurable_hardShiftCartesian from QG.Scalar.Scattering.Shifts.HardShiftCartesian
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp

private theorem occupationPacketMeasure_eq_scaled_spectral (n : ℕ) :
    occupationPacketMeasure n =
      ENNReal.ofReal (((2*Real.pi)^4)⁻¹) • occupationSpectralMeasure n := by
  let Z := (2*Real.pi)^4
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hW : Measurable (fun p : Shell (2+n) => ENNReal.ofReal (onShell p)) := by
    unfold onShell legMeasure
    fun_prop
  unfold occupationSpectralMeasure occupationPacketMeasure
  change volume.withDensity _ = ENNReal.ofReal Z⁻¹ •
    volume.withDensity (fun p : Shell (2+n) => ENNReal.ofReal (Z * onShell p))
  simp_rw [ENNReal.ofReal_mul hZ.le]
  rw [show (fun p : Shell (2+n) => ENNReal.ofReal Z * ENNReal.ofReal (onShell p)) =
    ENNReal.ofReal Z • (fun p : Shell (2+n) => ENNReal.ofReal (onShell p)) from rfl,
    withDensity_smul _ hW, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le),
    inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one, one_smul]

theorem sectorInner_cartesian_spectral (c : Constants) (n : ℕ) {u w : Sector (2+n)}
    (hu : ∀ s, Measurable (fun p => u p s)) (hw : ∀ a, Measurable (fun p => w p a)) :
    sectorInner (cartesian c w) (cartesian c u) =
      ((((2*Real.pi)^4)⁻¹ : ℝ) : ℂ) *
        ∫ p, ∑ a, conj (w p a) * u p a ∂occupationSpectralMeasure n := by
  let b (p : Shell (2+n)) : Shell (2+n) := c.hbar⁻¹ • p
  let W (p : Shell (2+n)) : ℝ≥0∞ := ENNReal.ofReal (jac c p ^ 2)
  let μ := occupationPacketMeasure n
  have hB : Measurable b := measurable_const_smul _
  have hW : Measurable W := by unfold W jac; fun_prop
  have hmap : (μ.withDensity W).map b = volume := by
    apply Measure.ext_of_lintegral
    intro H hH
    rw [lintegral_map hH hB]
    change (∫⁻ p, (H ∘ b) p ∂μ.withDensity W) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hW (hH.comp hB)]
    exact lintegral_occupationPacketMeasure_cartesian c n hH
  let F (k : Shell (2+n)) := ∑ a, conj (cartesian c w k a) * cartesian c u k a
  have hF : Measurable F := Finset.measurable_sum _ fun a _ =>
    (Complex.continuous_conj.measurable.comp (measurable_hardShiftCartesian c (hw a))).mul
      (measurable_hardShiftCartesian c (hu a))
  change (∫ k, F k ∂volume) = _
  calc
    _ = ∫ p, ∑ a, conj (w p a) * u p a ∂occupationPacketMeasure n := by
      conv_lhs => rw [← hmap, integral_map hB.aemeasurable hF.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hW
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      have hlegs : ∀ᵐ p : Shell (2+n) ∂μ, ∀ j, p j ≠ 0 :=
        (ae_shell_leg_ne_zero (2+n)).filter_mono
          (withDensity_absolutelyContinuous volume (fun p => ENNReal.ofReal (onShell p))).ae_le
      filter_upwards [hlegs] with p hp
      have hj := jac_pos_of_legs c hp
      have hcart (g : Sector (2+n)) (a : Spins (2+n)) :
          cartesian c g (b p) a = g p a / jac c p := by
        simp only [cartesian, b, smul_inv_smul₀ c.quantum.ne']
      simp only [W, ENNReal.toReal_ofReal (sq_nonneg _), F, hcart, Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.ofReal_pow, map_div₀, Complex.conj_ofReal]
      field_simp [Complex.ofReal_ne_zero.mpr hj.ne']
    _ = _ := by
      rw [occupationPacketMeasure_eq_scaled_spectral, integral_smul_measure,
        ENNReal.toReal_ofReal (by positivity), Complex.real_smul]

/-- The Cartesian sector pairing equals the exact reverse rows, with the
common Fourier normalization retained. The integrability premise is for the
physical complex pairings, and the row contains every actual spin assignment. -/
theorem hardShiftReverseRow_sector_pairing (c : Constants) (B D t : ℝ)
    {w : Sector 3} {u : Sector 2}
    (hw : ∀ a, Measurable (fun k => w k a)) (hu : ∀ s, Measurable (fun p => u p s))
    (hf : Integrable (fun k => ∑ a : Spins 3, conj (w k a) *
      hardShiftFreeMarked c B D t u k a) (occupationSpectralMeasure 1))
    (hI : ∀ᵐ v : Space3 ∂volume, ∀ (a : Spins 3) (i : Fin 2) (s : Spins 2),
      Integrable (fun y : HardShiftOutgoingFibre × Sample =>
        conj (w (hardShiftOutputMap (hardShiftToOutput v y.1)) a) *
          (cis (t*(y.1.1-y.2.1)/c.hbar) *
            ((hardShiftReverseCoeff c B D v i a s y.1 y.2 : ℂ) *
              u (hardShiftIncomingPair v y.2) s)))
        (hardShiftOutgoingFibreMeasure.prod sampleMeasure)) :
    sectorInner (cartesian c w) (cartesian c (hardShiftFreeMarked c B D t u)) =
      ((((2*Real.pi)^4)⁻¹ : ℝ) : ℂ) *
        ∫ v : Space3, ∑ a : Spins 3, ∑ i : Fin 2, ∑ s : Spins 2,
          ∫ z : Sample, conj (hardShiftReverseRow c B D t v i a s w z) *
            u (hardShiftIncomingPair v z) s ∂sampleMeasure := by
  rw [sectorInner_cartesian_spectral c 1
    (fun a => measurable_hardShiftFreeMarked c B D t hu a) hw]
  congr 1
  have hm : Measurable (fun k => ∑ a : Spins 3, conj (w k a) * hardShiftFreeMarked c B D t u k a) :=
    Finset.measurable_sum _ fun a _ => (Complex.continuous_conj.measurable.comp (hw a)).mul
      (measurable_hardShiftFreeMarked c B D t hu a)
  rw [hardShiftOutputMeasure_integral_fixedTotal hm hf]
  apply integral_congr_ae
  filter_upwards [hI] with v hIv
  let F (a : Spins 3) (o : HardShiftOutgoingFibre) :=
    conj (w (hardShiftOutputMap (hardShiftToOutput v o)) a) *
      hardShiftOutputDomain.indicator (fun out =>
        hardShiftFreeMarked c B D t u (hardShiftOutputMap out) a) (hardShiftToOutput v o)
  have hRow (a : Spins 3) :
      (∫ o, F a o ∂hardShiftOutgoingFibreMeasure) =
        ∑ i : Fin 2, ∑ s : Spins 2,
          ∫ z : Sample, conj (hardShiftReverseRow c B D t v i a s w z) *
            u (hardShiftIncomingPair v z) s ∂sampleMeasure :=
    hardShiftReverseRow_component_pairing c B D t v a hu (hIv a)
  rw [← Finset.sum_congr rfl (fun a _ => hRow a)]
  -- Each component is integrable on the fixed-total output in the stated domain.
  have hComp (a : Spins 3) : Integrable (F a) hardShiftOutgoingFibreMeasure := by
    let H (i : Fin 2) (s : Spins 2) (o : HardShiftOutgoingFibre) (z : Sample) :=
      conj (w (hardShiftOutputMap (hardShiftToOutput v o)) a) *
        (cis (t*(o.1-z.1)/c.hbar) *
          ((hardShiftReverseCoeff c B D v i a s o z : ℂ) *
            u (hardShiftIncomingPair v z) s))
    have hs : ∀ᵐ o ∂hardShiftOutgoingFibreMeasure, ∀ (i : Fin 2) (s : Spins 2),
        Integrable (H i s o) sampleMeasure := by
      simp only [ae_all_iff]
      exact fun i s => (hIv a i s).prod_right_ae
    apply (integrable_finsetSum (s := Finset.univ) (fun i _ =>
      integrable_finsetSum (s := Finset.univ) (fun s _ => (hIv a i s).integral_prod_left))).congr
    filter_upwards [hs] with o ho
    change (∑ i : Fin 2, ∑ s : Spins 2, ∫ z, H i s o z ∂sampleMeasure) = F a o
    symm
    unfold F
    rw [hardShiftFreeMarked_eq_fixedTotalRows c B D t v o a hu, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← integral_const_mul]
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum _ (fun s _ => ho i s)
  rw [← integral_finsetSum _ (fun a _ => hComp a)]
  apply integral_congr_ae
  refine ae_of_all _ fun o => ?_
  change hardShiftOutputDomain.indicator _ (hardShiftToOutput v o) = ∑ a, F a o
  by_cases ho : hardShiftToOutput v o ∈ hardShiftOutputDomain
  · simp [F, indicator_of_mem ho]
  · simp [F, indicator_of_notMem ho]

end QG.Scalar.Scattering
