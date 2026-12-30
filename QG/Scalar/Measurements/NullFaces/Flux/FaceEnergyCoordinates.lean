import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyDensity
import QG.Scalar.Measurements.NullFaces.Flux.FaceHalfCoordinates

/-! The affine energy as a squared real Hilbert norm, including the two corrected low orders. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff Topology NNReal ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b : ℝ} {z : Label} {D : Diamond e b z} {positive : Bool}

open scoped InnerProductSpace
attribute [local instance] faceMasterSpeciesCountable faceMasterModeCountable
  faceMasterModeMeasurable faceMasterModeSingleton

variable {B : ℝ} {F G : Profile}

open private radialPrimitive radialPoincare from QG.Scalar.Measurements.NullFaces.Flux.FaceRadialHalfEnergy

theorem faceEnergy_sub (hb : 0 < B) (hF : energyDomain positive B F)
    (hG : energyDomain positive B G) : energyDomain positive B (F-G) :=
  ⟨completed_sub_profiles hF.1 hG.1,fun j => (hF.2.1 j).sub (hG.2.1 j),
    (faceEnergy_sub_le hb hF hG).trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) hF.2.2, ENNReal.mul_lt_top (by norm_num) hG.2.2⟩)⟩

def faceAffineMeasure (B : ℝ) : Measure (ModeIndex × ℝ) :=
  Measure.count.prod (volume.restrict (Ioo 0 B))

abbrev FaceAffineL2 (B : ℝ) := Lp ℝ 2 (faceAffineMeasure B)
abbrev FaceEnergySpace (B : ℝ) := WithLp 2 (FaceAffineL2 B × FaceAffineL2 B)

private def affineSquare (B : ℝ) (F : Profile) :=
  ∫⁻ p, ENNReal.ofReal (faceMasterProfile F p ^ 2) ∂faceAffineMeasure B

private theorem affineSquare_modes (B : ℝ) (hF : ∀ j, Measurable (F j)) :
    affineSquare B F = ∑' j, ∫⁻ t in Ioo 0 B, ENNReal.ofReal (F j t ^ 2) := by
  have h : Measurable (faceMasterProfile F) := measurable_from_prod_countable_right hF
  rw [affineSquare,faceAffineMeasure,lintegral_prod _ (h.pow_const 2).ennreal_ofReal.aemeasurable,
    lintegral_count]
  rfl

private theorem affineAngular_measurable (hF : completed B F) (positive : Bool) (j : ModeIndex) :
    Measurable (faceMasterCentrifugal positive F j) :=
  measurable_const.mul ((hF.1 j).1.div measurable_id)

private theorem affineEnergy_eq (hF : energyDomain positive B F) :
    energyForm positive B F =
      affineSquare B (faceMasterRadialDerivative F) + affineSquare B (faceMasterCentrifugal positive F) := by
  have hD (j) : Measurable (faceMasterRadialDerivative F j) := measurable_deriv _
  rw [affineSquare_modes _ hD,affineSquare_modes _ (affineAngular_measurable hF.1 _),
    ← ENNReal.tsum_add]
  unfold energyForm
  refine tsum_congr fun j => ?_
  rw [← lintegral_add_left ((hD j).pow_const 2).ennreal_ofReal]
  refine lintegral_congr fun t => ?_
  simp only [faceMasterRadialDerivative,faceMasterCentrifugal,mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ (order positive j : ℝ) * ((order positive j : ℝ) + 1)),
    ENNReal.ofReal_add (sq_nonneg _) (by positivity : 0 ≤ (order positive j : ℝ) *
      ((order positive j : ℝ) + 1) * (F j t / t)^2)]

private theorem affineEnergy_finite (hF : energyDomain positive B F) :
    affineSquare B (faceMasterRadialDerivative F) < ⊤ ∧
    affineSquare B (faceMasterCentrifugal positive F) < ⊤ := by
  have h := hF.2.2
  rw [affineEnergy_eq hF] at h
  exact ENNReal.add_lt_top.mp h

theorem faceDerivative_memLp (hF : energyDomain positive B F) :
    MemLp (faceMasterProfile (faceMasterRadialDerivative F)) 2 (faceAffineMeasure B) :=
  faceSquare_memLp (measurable_from_prod_countable_right fun j => measurable_deriv (F j))
    (affineEnergy_finite hF).1

theorem faceAngular_memLp (hF : energyDomain positive B F) :
    MemLp (faceMasterProfile (faceMasterCentrifugal positive F)) 2 (faceAffineMeasure B) :=
  faceSquare_memLp (measurable_from_prod_countable_right (affineAngular_measurable hF.1 _))
    (affineEnergy_finite hF).2

def faceEnergy (hF : energyDomain positive B F) : FaceEnergySpace B :=
  WithLp.toLp 2 ((faceDerivative_memLp hF).toLp _,(faceAngular_memLp hF).toLp _)

theorem faceEnergy_norm_sq (hF : energyDomain positive B F) :
    ‖faceEnergy hF‖^2 = (energyForm positive B F).toReal := by
  rw [affineEnergy_eq hF, ENNReal.toReal_add (affineEnergy_finite hF).1.ne
    (affineEnergy_finite hF).2.ne,WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (by positivity)]
  exact congrArg₂ (· + ·) (faceSquare_norm (faceDerivative_memLp hF))
    (faceSquare_norm (faceAngular_memLp hF))

private theorem affineSquare_le_derivative (hb : 0 < B) (hF : energyDomain positive B F) :
    affineSquare B F ≤ ENNReal.ofReal (B^2) * affineSquare B (faceMasterRadialDerivative F) := by
  have hD (j) : Measurable (faceMasterRadialDerivative F j) := measurable_deriv _
  have hfin := (affineEnergy_finite hF).1
  rw [affineSquare_modes B hD] at hfin
  rw [affineSquare_modes _ (fun j => (hF.1.1 j).1),affineSquare_modes B hD,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro j
  let g := (Ioo 0 B).indicator (deriv (F j))
  have hg : Measurable g := (measurable_deriv _).indicator measurableSet_Ioo
  have he : (∫⁻ t : ℝ, ENNReal.ofReal (g t^2)) =
      ∫⁻ t in Ioo 0 B, ENNReal.ofReal (faceMasterRadialDerivative F j t ^ 2) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases h : t ∈ Ioo (0 : ℝ) B <;> simp [g,faceMasterRadialDerivative,h]
  have hq : Integrable (fun t => g t^2) := by
    refine (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp (faceSquare_memLp hg ?_)
    rw [he]
    exact (ENNReal.le_tsum (f := fun k => ∫⁻ t in Ioo 0 B,
      ENNReal.ofReal (faceMasterRadialDerivative F k t ^ 2)) j).trans_lt hfin
  have hs := (hF.1.1 j).2
  rw [← he]
  exact (setLIntegral_le_lintegral _ _).trans
    (radialPoincare hb hg hq hs (radialPrimitive hb (hF.2.1 j) hs))

theorem facePosition_memLp (hb : 0 < B) (hF : energyDomain positive B F) :
    MemLp (faceMasterProfile F) 2 (faceAffineMeasure B) :=
  faceSquare_memLp (measurable_from_prod_countable_right fun j => (hF.1.1 j).1)
    ((affineSquare_le_derivative hb hF).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (affineEnergy_finite hF).1))

def facePosition (hb : 0 < B) (hF : energyDomain positive B F) : FaceAffineL2 B :=
  (facePosition_memLp hb hF).toLp _

theorem facePosition_norm (hb : 0 < B) (hF : energyDomain positive B F) :
    ‖facePosition hb hF‖ ≤ B * ‖faceEnergy hF‖ := by
  have h := (affineSquare_le_derivative hb hF).trans (show
      ENNReal.ofReal (B^2) * affineSquare B (faceMasterRadialDerivative F) ≤
        ENNReal.ofReal (B^2) * energyForm positive B F from by
    rw [affineEnergy_eq hF]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right bot_le) bot_le)
  have ht := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.2.2).ne h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg B)] at ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,faceEnergy_norm_sq,facePosition,faceSquare_norm]
  exact ht

end QG.Scalar.Measurements.Stations
