import QG.Scalar.Scattering.AnnularFrames.CellAnnularSpectatorWindows
import QG.Scalar.Scattering.AnnularFrames.CellAnnularRegularReversal

/-! Haar rotation and the untouched counted spectator multiplicities. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel QG.Scalar.Binding

local instance : MeasurableSpace Component := ⊤
local instance : MeasurableSingletonClass Component := ⟨fun _ => trivial⟩
local instance : IsFiniteMeasure tripleLabelMeasure :=
  ⟨tripleLabelMeasure_univ.trans_lt (by norm_num)⟩

abbrev OrderedTripleTwoSpectatorMultiplicity (b : Bool) :=
  (Shell 2 × (sortedTriplePieceLengths b × Equiv.Perm (Fin 3))) × (Spins 2 × Spins 3)

/-- These factors are spectators, lengths, ordered momentum labels, and both
sets of spin counts. Only the free Haar orientation has been taken out. -/
def orderedTripleTwoSpectatorMultiplicityMeasure (b : Bool) :
    Measure (OrderedTripleTwoSpectatorMultiplicity b) :=
  ((orderedTripleSpectatorMomentumMeasure 2 (1,0)).prod
    ((sortedTriplePieceLengthMeasure b).prod tripleLabelMeasure)).prod
      ((Measure.count : Measure (Spins 2)).prod (Measure.count : Measure (Spins 3)))

instance (b : Bool) : IsFiniteMeasure (orderedTripleTwoSpectatorMultiplicityMeasure b) := by
  let := orderedTripleSpectatorMomentumMeasure_finite 2 (1,0)
  unfold orderedTripleTwoSpectatorMultiplicityMeasure
  infer_instance

/-- Move the orientation to the front without mixing multiplicities. -/
def orderedTripleTwoSpectatorProductChart (b : Bool) :
    OrderedTripleSpinCoordinates b 2 ≃ᵐ
      VacancySO3 × OrderedTripleTwoSpectatorMultiplicity b :=
  let e := (MeasurableEquiv.refl (Shell 2)).prodCongr
    (MeasurableEquiv.prodAssoc :
      (VacancySO3 × sortedTriplePieceLengths b) × Equiv.Perm (Fin 3) ≃ᵐ
        VacancySO3 × (sortedTriplePieceLengths b × Equiv.Perm (Fin 3)))
  let f := (MeasurableEquiv.prodAssoc.symm :
      Shell 2 × (VacancySO3 × (sortedTriplePieceLengths b × Equiv.Perm (Fin 3))) ≃ᵐ
        (Shell 2 × VacancySO3) × (sortedTriplePieceLengths b × Equiv.Perm (Fin 3))).trans
    (MeasurableEquiv.prodComm.prodCongr
      (MeasurableEquiv.refl (sortedTriplePieceLengths b × Equiv.Perm (Fin 3))))
  ((e.trans (f.trans MeasurableEquiv.prodAssoc)).prodCongr
    (MeasurableEquiv.refl (Spins 2 × Spins 3))).trans MeasurableEquiv.prodAssoc

theorem orderedTripleTwoSpectatorProductChart_apply (b : Bool)
    (z : OrderedTripleSpinCoordinates b 2) :
    orderedTripleTwoSpectatorProductChart b z =
      (z.1.2.1.1, ((z.1.1, (z.1.2.1.2, z.1.2.2)), z.2)) := rfl

theorem orderedTripleTwoSpectatorProductChart_measurePreserving (b : Bool) :
    MeasurePreserving (orderedTripleTwoSpectatorProductChart b)
      (orderedTripleSpinCoordinateMeasure b 2 (1,0))
      (vacancySO3Haar.prod (orderedTripleTwoSpectatorMultiplicityMeasure b)) := by
  let μ := orderedTripleSpectatorMomentumMeasure 2 (1,0)
  let ρ := vacancySO3Haar
  let ν := sortedTriplePieceLengthMeasure b
  let κ := tripleLabelMeasure
  let σ := (Measure.count : Measure (Spins 2)).prod (Measure.count : Measure (Spins 3))
  let := orderedTripleSpectatorMomentumMeasure_finite 2 (1,0)
  have he := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ρ ν κ)
  have hf := (Measure.measurePreserving_swap (μ := μ) (ν := ρ)).prod (MeasurePreserving.id (ν.prod κ))
  have ha := MeasurePreserving.symm
    (MeasurableEquiv.prodAssoc : (Shell 2 × VacancySO3) ×
      (sortedTriplePieceLengths b × Equiv.Perm (Fin 3)) ≃ᵐ
      Shell 2 × (VacancySO3 × (sortedTriplePieceLengths b × Equiv.Perm (Fin 3))))
    (measurePreserving_prodAssoc μ ρ (ν.prod κ))
  have h₀ := hf.comp ha
  have h₁ := (measurePreserving_prodAssoc ρ μ (ν.prod κ)).comp (h₀.comp he)
  exact (measurePreserving_prodAssoc ρ (μ.prod (ν.prod κ)) σ).comp
    (h₁.prod (MeasurePreserving.id σ))

section ScalarProduct

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

private theorem eLpNorm_regularScalarProduct (f : RotationWaves ℂ) (u : Lp ℂ 2 μ) :
    eLpNorm (fun z : VacancySO3 × X => f z.1 * u z.2) 2 (vacancySO3Haar.prod μ) =
      eLpNorm f 2 vacancySO3Haar * eLpNorm u 2 μ := by
  have hf := (Lp.stronglyMeasurable f).measurable
  have hu := (Lp.stronglyMeasurable u).measurable
  have hz : Measurable (fun z : VacancySO3 × X => f z.1 * u z.2) :=
    (hf.comp measurable_fst).mul (hu.comp measurable_snd)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hz.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hu.aestronglyMeasurable]
  simp only [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ (2 : ℝ≥0∞).toReal)]
  rw [lintegral_prod_mul (hf.enorm.pow_const _).aemeasurable (hu.enorm.pow_const _).aemeasurable,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

private theorem memLp_regularScalarProduct (f : RotationWaves ℂ) (u : Lp ℂ 2 μ) :
    MemLp (fun z : VacancySO3 × X => f z.1 * u z.2) 2 (vacancySO3Haar.prod μ) := by
  rw [memLp_iff, eLpNorm_regularScalarProduct]
  exact ENNReal.mul_lt_top (Lp.memLp f).eLpNorm_lt_top (Lp.memLp u).eLpNorm_lt_top

private def regularScalarProduct (f : RotationWaves ℂ) (u : Lp ℂ 2 μ) :
    Lp ℂ 2 (vacancySO3Haar.prod μ) :=
  (memLp_regularScalarProduct f u).toLp _

private theorem ae_regularScalarProduct (f : RotationWaves ℂ) (u : Lp ℂ 2 μ) :
    ⇑(regularScalarProduct f u) =ᵐ[vacancySO3Haar.prod μ]
      fun z => f z.1 * u z.2 :=
  MemLp.coeFn_toLp (memLp_regularScalarProduct f u)

/-- A unit multiplicity class is an isometric tensor factor for Haar waves. -/
def regularScalarProductEmbedding (u : Lp ℂ 2 μ) (hu : ‖u‖ = 1) :
    RotationWaves ℂ →ₗᵢ[ℂ] Lp ℂ 2 (vacancySO3Haar.prod μ) where
  toFun f := regularScalarProduct f u
  map_add' f g := by
    apply Lp.ext
    filter_upwards [ae_regularScalarProduct (f + g) u, ae_regularScalarProduct f u,
      ae_regularScalarProduct g u, Lp.coeFn_add (regularScalarProduct f u) (regularScalarProduct g u),
      (Measure.quasiMeasurePreserving_fst (ν := μ)).ae (Lp.coeFn_add f g)] with z h₁ h₂ h₃ h₄ h₅
    change regularScalarProduct (f + g) u z = (regularScalarProduct f u + regularScalarProduct g u) z
    rw [h₁, h₄, Pi.add_apply, h₂, h₃, h₅, Pi.add_apply, add_mul]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [ae_regularScalarProduct (c • f) u, ae_regularScalarProduct f u,
      Lp.coeFn_smul c (regularScalarProduct f u),
      (Measure.quasiMeasurePreserving_fst (ν := μ)).ae (Lp.coeFn_smul c f)] with z h₁ h₂ h₃ h₄
    change regularScalarProduct (c • f) u z = (c • regularScalarProduct f u) z
    rw [h₁, h₃, h₄, Pi.smul_apply, Pi.smul_apply, h₂, smul_eq_mul, smul_eq_mul, mul_assoc]
  norm_map' f := by
    change ‖regularScalarProduct f u‖ = ‖f‖
    rw [regularScalarProduct, Lp.norm_toLp, eLpNorm_regularScalarProduct,
      ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def, hu, mul_one]

theorem ae_regularScalarProductEmbedding (u : Lp ℂ 2 μ) (hu : ‖u‖ = 1) (f : RotationWaves ℂ) :
    ⇑(regularScalarProductEmbedding u hu f) =ᵐ[vacancySO3Haar.prod μ]
      fun z => f z.1 * u z.2 :=
  ae_regularScalarProduct f u

end ScalarProduct

end QG.Scalar.Scattering.AnnularFrame
