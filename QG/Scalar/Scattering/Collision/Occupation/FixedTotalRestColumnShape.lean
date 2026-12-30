import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCommon
import QG.Scalar.Scattering.Collision.Generators.OrdinaryMixedRestColumn

/-! The shape-coordinate map for screened rest sectors, and its adjoint
for transporting vector-valued angular columns to the occupation sum. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition

open private restShapes_embedding from QG.Scalar.Scattering.Collision.Generators.OrdinaryRestCoordinates

local notation "RestSector" n => fixedTotalOccupation n (1,0) unitOccupationTotal_future
local notation "RestSectorHilbert" n => fixedTotalOccupationHilbert n (1,0) unitOccupationTotal_future
local notation "RestHilbert" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future

private theorem restShape_fibre_preserving (n : ℕ) :
    MeasurePreserving (Subtype.val : RestShapes n → Shell (2+n)) (restShapeVolume n)
      (occupationFibreMeasure n (1,0)) :=
  ⟨(restShapes_embedding n).measurable, map_restShapeVolume n⟩

private def fixedTotalRestShapeWave {n : ℕ} (u : RestSector n)
    (z : OrdinaryRestIndex n) : ℂ := fixedTotalOccupationWave u z.1.val z.2

private theorem measurable_fixedTotalRestShapeWave {n : ℕ} (u : RestSector n) :
    Measurable (fixedTotalRestShapeWave u) :=
  measurable_from_prod_countable_left fun i =>
    (measurable_fixedTotalOccupationWave u i).comp (restShapes_embedding n).measurable

private theorem lintegral_norm_fixedTotalRestShapeWave {n : ℕ} (u : RestSector n) :
    (∫⁻ z, ‖fixedTotalRestShapeWave u z‖ₑ ^ (2 : ℕ) ∂ordinaryRestPhase n) =
      ENNReal.ofReal (‖u‖^2) := by
  have h := measurable_fixedTotalRestShapeWave u
  rw [ordinaryRestPhase, lintegral_prod _ (h.enorm.pow_const 2).aemeasurable]
  simp_rw [lintegral_count, tsum_fintype]
  have hF : Measurable (mixedFibreDensity (fixedTotalOccupationWave u)) := by
    unfold mixedFibreDensity
    exact Finset.measurable_sum _ fun i _ => (measurable_fixedTotalOccupationWave u i).enorm.pow_const 2
  exact (lintegral_map hF (restShape_fibre_preserving n).measurable).symm.trans
    (by rw [(restShape_fibre_preserving n).map_eq, fixedTotalOccupationWave_norm])

private theorem memLp_fixedTotalRestShapeWave {n : ℕ} (u : RestSector n) :
    MemLp (fixedTotalRestShapeWave u) 2 (ordinaryRestPhase n) := by
  have h : AEStronglyMeasurable (fixedTotalRestShapeWave u) (ordinaryRestPhase n) :=
    (measurable_fixedTotalRestShapeWave u).aestronglyMeasurable
  change eLpNorm _ 2 _ < ⊤
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) h]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [lintegral_norm_fixedTotalRestShapeWave]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

private theorem fixedTotalRestShapeWave_ae {n : ℕ} (u : RestSector n) :
    fixedTotalRestShapeWave u =ᵐ[ordinaryRestPhase n] fun z => (u.val z.1.val).ofLp z.2 := by
  have h := (restShape_fibre_preserving n).quasiMeasurePreserving.ae (fixedTotalOccupationWave_ae u)
  exact ((Measure.quasiMeasurePreserving_fst (μ := restShapeVolume n)
    (ν := Measure.count (α := Spins (2+n)))).ae h).mono
      fun z hz => congrFun hz z.2

/-- Isometric inclusion of a screened Bose rest sector in its ordinary
shape and spin L² chart. Its adjoint projects incoming chart columns to the sector. -/
def fixedTotalRestShapeIsometry (n : ℕ) : (RestSector n) →ₗᵢ[ℂ] Lp ℂ 2 (ordinaryRestPhase n) where
  toFun u := (memLp_fixedTotalRestShapeWave u).toLp (fixedTotalRestShapeWave u)
  map_add' u v := by
    apply Lp.ext
    have h₀ := Lp.coeFn_add u.val v.val
    have h₁ := (restShape_fibre_preserving n).quasiMeasurePreserving.ae h₀
    have h₂ := (Measure.quasiMeasurePreserving_fst (μ := restShapeVolume n)
      (ν := Measure.count (α := Spins (2+n)))).ae h₁
    filter_upwards [(memLp_fixedTotalRestShapeWave (u+v)).coeFn_toLp,
      (memLp_fixedTotalRestShapeWave u).coeFn_toLp, (memLp_fixedTotalRestShapeWave v).coeFn_toLp,
      fixedTotalRestShapeWave_ae (u+v), fixedTotalRestShapeWave_ae u, fixedTotalRestShapeWave_ae v, h₂,
      Lp.coeFn_add ((memLp_fixedTotalRestShapeWave u).toLp _)
        ((memLp_fixedTotalRestShapeWave v).toLp _)] with z hz hu hv hwz hwu hwv hval hadd
    rw [hz, hadd, Pi.add_apply, hu, hv, hwz, hwu, hwv]
    exact congrArg (fun w : FixedTotalSpin n => w.ofLp z.2) hval
  map_smul' b u := by
    apply Lp.ext
    have h₀ := Lp.coeFn_smul b u.val
    have h₁ := (restShape_fibre_preserving n).quasiMeasurePreserving.ae h₀
    have h₂ := (Measure.quasiMeasurePreserving_fst (μ := restShapeVolume n)
      (ν := Measure.count (α := Spins (2+n)))).ae h₁
    filter_upwards [(memLp_fixedTotalRestShapeWave (b • u)).coeFn_toLp,
      (memLp_fixedTotalRestShapeWave u).coeFn_toLp, fixedTotalRestShapeWave_ae (b • u),
      fixedTotalRestShapeWave_ae u, h₂,
      Lp.coeFn_smul b ((memLp_fixedTotalRestShapeWave u).toLp _)] with z hz hu hwz hwu hval hsmul
    simp only [RingHom.id_apply]
    rw [hz, hsmul, Pi.smul_apply, hu, hwz, hwu]
    exact congrArg (fun w : FixedTotalSpin n => w.ofLp z.2) hval
  norm_map' u := by
    let v := (memLp_fixedTotalRestShapeWave u).toLp (fixedTotalRestShapeWave u)
    change ‖v‖ = ‖u‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp
    rw [← lintegral_norm_fixedTotalRestShapeWave u, ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal
        (by norm_num) (by simp) (Lp.aestronglyMeasurable v)]
    norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show (1/2 : ℝ) * (↑(2 : ℕ) : ℝ) = 1 by norm_num,
      ENNReal.rpow_one]
    exact lintegral_congr_ae ((memLp_fixedTotalRestShapeWave u).coeFn_toLp.mono
      fun z h => congrArg (fun a : ℂ => ‖a‖ₑ ^ (2 : ℕ)) h)

theorem fixedTotalRestShapeIsometry_ae (n : ℕ) (u : RestSector n) :
    fixedTotalRestShapeIsometry n u =ᵐ[ordinaryRestPhase n] fixedTotalRestShapeWave u :=
  (memLp_fixedTotalRestShapeWave u).coeFn_toLp

/-- Transport a shape column into its screened occupation within the full
unit-rest sum. The adjoint keeps the exact pairing with screened tests. -/
def fixedTotalRestColumnInclusion (n : ℕ) : Lp ℂ 2 (ordinaryRestPhase n) →L[ℂ] (RestHilbert).E := by
  let f : (RestSectorHilbert n).E →L[ℂ] Lp ℂ 2 (ordinaryRestPhase n) :=
    (fixedTotalRestShapeIsometry n).toContinuousLinearMap
  exact (lp.singleContinuousLinearMap ℂ (fun n => (RestSectorHilbert n).E) 2 n).comp f.adjoint

set_option maxHeartbeats 800000 in
theorem norm_fixedTotalRestColumnInclusion_le (n : ℕ) : ‖fixedTotalRestColumnInclusion n‖ ≤ 1 := by
  let f : (RestSectorHilbert n).E →L[ℂ] Lp ℂ 2 (ordinaryRestPhase n) :=
    (fixedTotalRestShapeIsometry n).toContinuousLinearMap
  have hf : ‖f‖ ≤ 1 := (fixedTotalRestShapeIsometry n).norm_toContinuousLinearMap_le
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖lp.single (E := fun k => (RestSectorHilbert k).E) 2 n (f.adjoint v)‖ ≤ 1 * ‖v‖
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.adjoint.norm_map f).trans_le hf) (norm_nonneg _))

set_option maxHeartbeats 800000 in
/-- The shape-column inclusion has exactly the screened occupation pairing
at its own sector. -/
theorem inner_fixedTotalRestColumnInclusion (n : ℕ) (v : (RestHilbert).E)
    (z : Lp ℂ 2 (ordinaryRestPhase n)) :
    ⟪v, fixedTotalRestColumnInclusion n z⟫_ℂ =
      ⟪fixedTotalRestShapeIsometry n (v n), z⟫_ℂ := by
  let f : (RestSectorHilbert n).E →L[ℂ] Lp ℂ 2 (ordinaryRestPhase n) :=
    (fixedTotalRestShapeIsometry n).toContinuousLinearMap
  change ⟪v, lp.single 2 n (f.adjoint z)⟫_ℂ = ⟪f (v n), z⟫_ℂ
  rw [lp.inner_single_right, ContinuousLinearMap.adjoint_inner_right]

end QG.Scalar.Scattering
