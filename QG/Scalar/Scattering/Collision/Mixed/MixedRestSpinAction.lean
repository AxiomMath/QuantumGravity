import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedExit
import QG.Scalar.Scattering.Collision.Mixed.MixedRestColumnDressing
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Bounded output spin transport on the rest-shape measure. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ComplexConjugate ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private restShapes_embedding from QG.Scalar.Scattering.Collision.Generators.OrdinaryRestCoordinates

private abbrev ShapeL2 (n : ℕ) := Lp ℂ 2 (ordinaryRestPhase n)

private def selectSpin (n : ℕ) (j : Spins (2+n))
    (v : OrdinaryRestIndex n) : OrdinaryRestIndex n := (v.1,j)

private theorem measurable_selectSpin (n : ℕ) (j : Spins (2+n)) :
    Measurable (selectSpin n j) := measurable_fst.prodMk measurable_const

private theorem map_selectSpin (n : ℕ) (j : Spins (2+n)) :
    Measure.map (selectSpin n j) (ordinaryRestPhase n) ≤
      (Fintype.card (Spins (2+n)) : ℝ≥0∞) • ordinaryRestPhase n := by
  have hdirac : Measure.dirac j ≤ (Measure.count : Measure (Spins (2+n))) := by
    rw [Measure.le_iff]
    intro s hs
    rw [Measure.dirac_apply' j hs]
    by_cases h : j ∈ s
    · rw [indicator_of_mem h]
      change (1 : ℝ≥0∞) ≤ Measure.count s
      rw [← Measure.count_singleton j]
      exact measure_mono (Set.singleton_subset_iff.mpr h)
    · rw [indicator_of_notMem h]
      exact bot_le
  let g : Spins (2+n) → Spins (2+n) := fun _ => j
  change Measure.map (Prod.map id g) ((restShapeVolume n).prod Measure.count) ≤ _
  rw [← Measure.map_prod_map _ _ measurable_id (show Measurable g from measurable_const),
    Measure.map_id]
  change (restShapeVolume n).prod (Measure.map (fun _ : Spins (2+n) => j) Measure.count) ≤ _
  rw [Measure.map_const, Measure.count_univ, ENat.card_eq_coe_fintype_card]
  rw [Measure.prod_smul_right, ordinaryRestPhase]
  gcongr
  simp

private theorem quasi_selectSpin (n : ℕ) (j : Spins (2+n)) :
    QuasiMeasurePreserving (selectSpin n j) (ordinaryRestPhase n) (ordinaryRestPhase n) :=
  ⟨measurable_selectSpin n j, Measure.absolutelyContinuous_of_le_smul (map_selectSpin n j)⟩

private theorem memLp_selectSpin (n : ℕ) (j : Spins (2+n)) (f : ShapeL2 n) :
    MemLp (fun z => f (selectSpin n j z)) 2 (ordinaryRestPhase n) :=
  ((Lp.memLp f).of_measure_le_smul (ENNReal.natCast_ne_top _) (map_selectSpin n j)).comp_of_map
    (measurable_selectSpin n j).aemeasurable

private theorem norm_selectSpin (n : ℕ) (j : Spins (2+n)) (f : ShapeL2 n) :
    ‖(memLp_selectSpin n j f).toLp _‖ ≤
      Real.sqrt (Fintype.card (Spins (2+n))) * ‖f‖ := by
  rw [← toReal_enorm, Lp.enorm_toLp, ← toReal_enorm]
  have hnorm : eLpNorm (fun z => f (selectSpin n j z)) 2 (ordinaryRestPhase n) ≤
      (Fintype.card (Spins (2+n)) : ℝ≥0∞) ^ (1 / (2 : ℝ)) * ‖f‖ₑ := by
    change eLpNorm (⇑f ∘ selectSpin n j) 2 (ordinaryRestPhase n) ≤ _
    rw [← eLpNorm_map_measure ((Lp.aestronglyMeasurable f).mono_ac (quasi_selectSpin n j).absolutelyContinuous)
      (measurable_selectSpin n j).aemeasurable, Lp.enorm_def]
    simpa only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul] using
      eLpNorm_le_of_measure_le_smul (f := ⇑f) (p := 2) (map_selectSpin n j)
  have h := ENNReal.toReal_mono (by finiteness) hnorm
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast,
    ← Real.sqrt_eq_rpow] at h
  exact h

private theorem ae_shape_legs_ne_zero (n : ℕ) :
    ∀ᵐ z ∂ordinaryRestPhase n, ∀ l, z.1.val l ≠ 0 := by
  have h := (ae_occupationFibreMeasure_legs_ne_zero n (1,0))
  have hq : QuasiMeasurePreserving (Subtype.val : RestShapes n → Shell (2+n))
      (restShapeVolume n) (occupationFibreMeasure n (1,0)) := by
    exact (show MeasurePreserving _ _ _ from ⟨(restShapes_embedding n).measurable,
      map_restShapeVolume n⟩).quasiMeasurePreserving
  exact (Measure.quasiMeasurePreserving_fst (μ := restShapeVolume n)
    (ν := Measure.count (α := Spins (2+n)))).ae (hq.ae h)

private def spinMultiplier (n : ℕ) (P : futureCone) (j : Spins (2+n))
    (z : OrdinaryRestIndex n) : ℂ :=
  conj (fixedTotalSpinCoeff P z.1.val z.2 j)


private theorem measurable_spinMultiplier (n : ℕ) (P : futureCone) (j : Spins (2+n)) :
    Measurable (spinMultiplier n P j) := by
  apply measurable_from_prod_countable_left
  intro r
  exact Complex.continuous_conj.measurable.comp
    ((measurable_fixedTotalSpinCoeff P.property r j).comp (restShapes_embedding n).measurable)

private theorem ae_norm_spinMultiplier_le (n : ℕ) (P : futureCone) (j : Spins (2+n)) :
    ∀ᵐ z ∂ordinaryRestPhase n, ‖spinMultiplier n P j z‖ ≤ 1 :=
  (ae_shape_legs_ne_zero n).mono fun z hz => by
    rw [spinMultiplier, Complex.norm_conj]
    exact norm_fixedTotalSpinCoeff_le_one P.property hz _ _

private theorem memLp_spinMul (n : ℕ) (P : futureCone) (j : Spins (2+n))
    (f : ShapeL2 n) :
    MemLp (fun z => spinMultiplier n P j z * f (selectSpin n j z)) 2 (ordinaryRestPhase n) :=
  (memLp_selectSpin n j f).of_le_mul
    ((measurable_spinMultiplier n P j).aestronglyMeasurable.mul
      (memLp_selectSpin n j f).aestronglyMeasurable)
    ((ae_norm_spinMultiplier_le n P j).mono fun z hz => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _))

private def spinMulLinear (n : ℕ) (P : futureCone) (j : Spins (2+n)) :
    ShapeL2 n →ₗ[ℂ] ShapeL2 n where
  toFun f := (memLp_spinMul n P j f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_spinMul n P j (f+g)).coeFn_toLp,
      (quasi_selectSpin n j).ae (Lp.coeFn_add f g), (memLp_spinMul n P j f).coeFn_toLp,
      (memLp_spinMul n P j g).coeFn_toLp,
      Lp.coeFn_add ((memLp_spinMul n P j f).toLp _) ((memLp_spinMul n P j g).toLp _)]
      with z hab hadd ha hb he
    rw [hab, he, Pi.add_apply, ha, hb, hadd, Pi.add_apply, mul_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(memLp_spinMul n P j (a • f)).coeFn_toLp,
      (quasi_selectSpin n j).ae (Lp.coeFn_smul a f), (memLp_spinMul n P j f).coeFn_toLp,
      Lp.coeFn_smul a ((memLp_spinMul n P j f).toLp _)] with z hz hsm hf he
    rw [RingHom.id_apply, hz, he, hsm, Pi.smul_apply, Pi.smul_apply, hf]
    exact mul_smul_comm _ _ _

private theorem norm_spinMulLinear (n : ℕ) (P : futureCone) (j : Spins (2+n))
    (f : ShapeL2 n) :
    ‖spinMulLinear n P j f‖ ≤ Real.sqrt (Fintype.card (Spins (2+n))) * ‖f‖ := by
  refine le_trans ?_ (norm_selectSpin n j f)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(memLp_spinMul n P j f).coeFn_toLp, (memLp_selectSpin n j f).coeFn_toLp,
    ae_norm_spinMultiplier_le n P j] with z h₁ h₂ hz
  change ‖((memLp_spinMul n P j f).toLp _) z‖ ≤ _
  rw [h₁, h₂, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hz

private def spinMul (n : ℕ) (P : futureCone) (j : Spins (2+n)) :
    ShapeL2 n →L[ℂ] ShapeL2 n :=
  (spinMulLinear n P j).mkContinuous _ (norm_spinMulLinear n P j)

private theorem spinMul_ae (n : ℕ) (P : futureCone) (j : Spins (2+n)) (f : ShapeL2 n) :
    spinMul n P j f =ᵐ[ordinaryRestPhase n] fun z =>
      spinMultiplier n P j z * f (selectSpin n j z) :=
  (memLp_spinMul n P j f).coeFn_toLp

/-- The output spin matrix acts on the chart before projection to the
screened occupation. The factor √2 belongs to the incident Bose coordinate. -/
def mixedRestSpinAction (n : ℕ) (P : futureCone) : ShapeL2 n →L[ℂ] ShapeL2 n :=
  (Real.sqrt 2 : ℂ) • ∑ j : Spins (2+n), spinMul n P j

theorem mixedRestSpinAction_ae (n : ℕ) (P : futureCone) (f : ShapeL2 n) :
    mixedRestSpinAction n P f =ᵐ[ordinaryRestPhase n] fun z =>
      (Real.sqrt 2 : ℂ) * ∑ j : Spins (2+n),
        conj (fixedTotalSpinCoeff P z.1.val z.2 j) * f (z.1,j) := by
  unfold mixedRestSpinAction
  simp only [_root_.smul_apply, _root_.sum_apply]
  filter_upwards [Lp.coeFn_smul (Real.sqrt 2 : ℂ) (∑ j : Spins (2+n), spinMul n P j f),
    Lp.coeFn_finsetSum Finset.univ (fun j : Spins (2+n) => spinMul n P j f),
    ae_all_iff.mpr (fun j => spinMul_ae n P j f)] with z hsm hsum hj
  simp only [hsm, Pi.smul_apply, smul_eq_mul, hsum, Finset.sum_apply, hj, selectSpin, spinMultiplier]

theorem norm_mixedRestSpinAction_le (n : ℕ) (P : futureCone) :
    ‖mixedRestSpinAction n P‖ ≤ Real.sqrt 2 *
      (Fintype.card (Spins (2+n)) * Real.sqrt (Fintype.card (Spins (2+n)))) := by
  have hnorm (j : Spins (2+n)) : ‖spinMul n P j‖ ≤ Real.sqrt (Fintype.card (Spins (2+n))) :=
    (spinMulLinear n P j).mkContinuous_norm_le (Real.sqrt_nonneg _) (norm_spinMulLinear n P j)
  unfold mixedRestSpinAction
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hnorm j))

end QG.Scalar.Scattering
