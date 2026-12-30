import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRawBounds
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsidePair

/-! A bounded middle-mode kernel between two outside Fourier rows. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators Classical ComplexConjugate

namespace QG.Scalar.Fields

open private installedRawLift
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRawBounds
open private regularIntegralMul_le_sqrt from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairFourier

variable {A B S : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace S]
  {α : Measure A} {β : Measure B} {τ : Measure S}
  [SFinite α] [SFinite β] [SFinite τ]

private theorem positionPair_lift_sq [IsFiniteMeasure β] (f : A × S → ℂ) :
    (∫ z : (A × B) × S, ‖f (z.1.1,z.2)‖^2 ∂((α.prod β).prod τ)) =
      β.real univ * (∫ z, ‖f z‖^2 ∂α.prod τ) := by
  let J : (A × B) × S ≃ᵐ (A × S) × B :=
    MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl A).prodCongr MeasurableEquiv.prodComm).trans
        (MeasurableEquiv.prodAssoc.symm))
  have hJ : MeasurePreserving J ((α.prod β).prod τ) ((α.prod τ).prod β) :=
    ((measurePreserving_prodAssoc α τ β).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id α).prod (measurePreserving_swap (μ := β) (ν := τ))).comp
        (measurePreserving_prodAssoc α β τ))
  let F (z : (A × S) × B) := ‖f z.1‖^2
  change (∫ z, F (J z) ∂((α.prod β).prod τ)) = _
  rw [hJ.integral_comp' F]
  exact integral_fun_fst (fun z => ‖f z‖^2)

/-- The absolute pairing is integrable on the fixed mode measures and
its integral is bounded by the product of the two squared-mass roots.
The third measure may contain any number of common spectators. -/
theorem responseCalibration_positionPair_bound {U : Set A} {V : Set B}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hu : α U < ⊤) (hv : β V < ⊤)
    {f : A × S → ℂ} {g : B × S → ℂ} (hf : MemLp f 2 (α.prod τ)) (hg : MemLp g 2 (β.prod τ))
    {K : (A × B) × S → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hm : AEStronglyMeasurable K ((α.prod β).prod τ)) (hb : ∀ z, ‖K z‖ ≤ C)
    (hs : ∀ z, K z ≠ 0 → z.1 ∈ U ×ˢ V) :
    let F (z : (A × B) × S) := K z * conj (f (z.1.1,z.2)) * g (z.1.2,z.2)
    Integrable F ((α.prod β).prod τ) ∧
      (∫ z, ‖F z‖ ∂((α.prod β).prod τ)) ≤
        C * Real.sqrt ((β.real V) * ∫ z, ‖f z‖^2 ∂α.prod τ) *
          Real.sqrt ((α.real U) * ∫ z, ‖g z‖^2 ∂β.prod τ) := by
  intro F
  let αU := α.restrict U
  let βV := β.restrict V
  let D := (U ×ˢ V) ×ˢ (univ : Set S)
  let f' (z : (A × B) × S) := f (z.1.1,z.2)
  let g' (z : (A × B) × S) := g (z.1.2,z.2)
  have hD : MeasurableSet D := (hU.prod hV).prod MeasurableSet.univ
  let : IsFiniteMeasure αU := ⟨by rw [Measure.restrict_apply_univ]; exact hu⟩
  let : IsFiniteMeasure βV := ⟨by rw [Measure.restrict_apply_univ]; exact hv⟩
  have hα : (αU.prod τ) ≤ α.prod τ := Measure.prod_mono Measure.restrict_le_self le_rfl
  have hβ : (βV.prod τ) ≤ β.prod τ := Measure.prod_mono Measure.restrict_le_self le_rfl
  have hf' : MemLp f' 2 ((αU.prod βV).prod τ) := installedRawLift (hf.mono_measure hα)
  let J : (A × B) × S ≃ᵐ (B × A) × S :=
    MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl S)
  have hJ : MeasurePreserving J ((αU.prod βV).prod τ) ((βV.prod αU).prod τ) :=
    (measurePreserving_swap (μ := αU) (ν := βV)).prod (MeasurePreserving.id τ)
  have hg₀ := hg.mono_measure hβ
  have hg'' : MemLp (fun z : (B × A) × S => g (z.1.1,z.2)) 2 ((βV.prod αU).prod τ) :=
    installedRawLift hg₀
  have hg' : MemLp g' 2 ((αU.prod βV).prod τ) := hg''.comp_measurePreserving hJ
  have he : ((α.prod β).prod τ).restrict D = (αU.prod βV).prod τ := by
    change ((α.prod β).prod τ).restrict ((U ×ˢ V) ×ˢ univ) = _
    rw [← prod_restrict, ← prod_restrict, restrict_univ]
  have hK := hm.mono_measure (he ▸ Measure.restrict_le_self (s := D))
  have hI : Integrable F ((αU.prod βV).prod τ) :=
    ((hf'.star.integrable_mul hg').bdd_mul hK (ae_of_all _ hb)).congr
      (ae_of_all _ fun z => (mul_assoc (K z) (conj (f' z)) (g' z)).symm)
  have h₀ (z : (A × B) × S) : z ∉ D → F z = 0 := by
    intro hz
    have hn : K z = 0 := by
      by_contra hn
      exact hz ⟨hs z hn, mem_univ _⟩
    simp [F, hn]
  have hc : D.indicator F = F := by
    funext z
    by_cases hz : z ∈ D
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz, h₀ z hz]
  constructor
  · rw [← hc, integrable_indicator_iff hD]
    change Integrable F (((α.prod β).prod τ).restrict D)
    rw [he]
    exact hI
  have hp := hf'.norm.integrable_mul hg'.norm
  have hsqf : (∫ z, ‖f' z‖^2 ∂((αU.prod βV).prod τ)) ≤
      β.real V * ∫ z, ‖f z‖^2 ∂α.prod τ := by
    rw [positionPair_lift_sq (β := βV) f]
    have hm : βV.real univ = β.real V := by rw [measureReal_def, Measure.restrict_apply_univ]; rfl
    rw [hm]
    exact mul_le_mul_of_nonneg_left
      (integral_mono_measure hα (ae_of_all _ fun _ => sq_nonneg _) (hf.integrable_norm_pow (by decide)))
      ENNReal.toReal_nonneg
  have hsqg : (∫ z, ‖g' z‖^2 ∂((αU.prod βV).prod τ)) ≤
      α.real U * ∫ z, ‖g z‖^2 ∂β.prod τ := by
    change (∫ z, (fun p : (B × A) × S => ‖g (p.1.1,p.2)‖^2) (J z) ∂_) ≤ _
    rw [hJ.integral_comp' (fun p : (B × A) × S => ‖g (p.1.1,p.2)‖^2),
      positionPair_lift_sq (β := αU) g]
    have hm : αU.real univ = α.real U := by rw [measureReal_def, Measure.restrict_apply_univ]; rfl
    rw [hm]
    exact mul_le_mul_of_nonneg_left
      (integral_mono_measure hβ (ae_of_all _ fun _ => sq_nonneg _) (hg.integrable_norm_pow (by decide)))
      ENNReal.toReal_nonneg
  calc
    _ = ∫ z, ‖F z‖ ∂((αU.prod βV).prod τ) := by
      rw [← he, ← integral_indicator hD]
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : z ∈ D <;> simp [hz, h₀]
    _ ≤ ∫ z, C * (‖f' z‖ * ‖g' z‖) ∂((αU.prod βV).prod τ) := by
      refine integral_mono hI.norm (hp.const_mul _) fun z => ?_
      simp only [F, norm_mul, Complex.norm_conj]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((regularIntegralMul_le_sqrt hf'.norm hg'.norm
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans ?_) hC
      exact mul_le_mul (Real.sqrt_le_sqrt hsqf) (Real.sqrt_le_sqrt hsqg)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end QG.Scalar.Fields
