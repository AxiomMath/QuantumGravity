import QG.Scalar.Geometry.Dirichlet.PhaseRiesz
import QG.Scalar.Geometry.Flow.LabelHessianEnergy
import QG.Geometry.Hamiltonian.TTProjection
import Mathlib.Analysis.Normed.Operator.Extend

/-! The spatial TT Hilbert space embeds into the physical momentum coordinates by Parseval. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

theorem zeroWeight_eq (y : Amp) : xWeight 0 y = y := by
  funext k
  simp [xWeight, weightedAmp]

theorem X_zero_iff {y : Amp} : X 0 y ↔ Amplitude y := by
  rw [X, zeroWeight_eq]

private theorem coordinateZero_ae {y : Amp} (hy : X 0 y) (i : Component) :
    ⇑(coordinates 0 y i) =ᵐ[volume] fun k => y k i := by
  rw [coordinates, dite_eq_left (hy.1 i)]
  exact ((hy.1 i).coeFn_toLp).trans (Eventually.of_forall fun k =>
    congrFun (congrFun (zeroWeight_eq y) k) i)

theorem hilbertCoordinateZero_inner {y v : Amp} (hy : X 0 y) (hv : X 0 v) :
    ⟪phaseEquiv.symm (coordinates 0 y), phaseEquiv.symm (coordinates 0 v)⟫_ℝ =
      (pairAmp y v).re := by
  let a := phaseEquiv.symm (coordinates 0 y)
  let b := phaseEquiv.symm (coordinates 0 v)
  let f (i : Component) (k : Space3) := ⟪a i k, b i k⟫_ℂ
  have hi (i : Component) : Integrable (f i) volume := L2.integrable_inner (a i) (b i)
  change ⟪a, b⟫_ℝ = _
  rw [PiLp.inner_apply]
  calc
    (∑ i, ⟪a i, b i⟫_ℝ) = ∑ i, (∫ k, f i k).re := by
      apply Finset.sum_congr rfl
      intro i _
      rw [L2.inner_def]
      exact integral_re (hi i)
    _ = (∫ k, ∑ i, f i k).re := by
      change (∑ i, Complex.reCLM (∫ k, f i k)) = Complex.reCLM (∫ k, ∑ i, f i k)
      rw [← map_sum Complex.reCLM, integral_finsetSum Finset.univ (fun i _ => hi i)]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr (coordinateZero_ae hy),
        ae_all_iff.mpr (coordinateZero_ae hv)] with k hk hl
      exact Finset.sum_congr rfl fun i _ => by
        change ⟪coordinates 0 y i k, coordinates 0 v i k⟫_ℂ = _
        rw [hk i, hl i, RCLike.inner_apply']

def spatialTTTest : TT →ₗ[ℝ] spatialTT where
  toFun q := ⟨tensorL2 q.val, tensorL2_mem q⟩
  map_add' q r := by
    apply Subtype.ext
    exact map_add tensorL2 q.val r.val
  map_smul' a q := by
    apply Subtype.ext
    exact map_smul tensorL2 a q.val

theorem spatialTTTest_dense : DenseRange spatialTTTest := by
  change Dense (spatialTTTest.range : Set spatialTT)
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply (Submodule.topologicalClosure_eq_top_iff (K := spatialTTTest.range)).2
  apply (Submodule.eq_bot_iff _).2
  intro v hv
  apply Subtype.ext
  change (v : TensorL2) = 0
  refine v.property.eq_zero (fun q => ?_)
  have h := (Submodule.mem_orthogonal _ _).mp hv (spatialTTTest q) ⟨q, rfl⟩
  change ⟪tensorL2 q.val, (v : TensorL2)⟫_ℝ = 0 at h
  rwa [real_inner_comm]

private theorem momentumTestData_add (c : Constants) (q r : TT) :
    energyData c (0, (q+r, 0)) = energyData c (0, (q, 0)) + energyData c (0, (r, 0)) := by
  rw [show ((0, (q+r, 0)) : Label) = (0, (q, 0)) + (0, (r, 0)) by simp]
  funext k
  simp only [energyData, amplitude_add_label, toEnergy, weightedAmp, Pi.add_apply, smul_add]

private def momentumTTTest (c : Constants) : TT →ₗ[ℝ] HilbertPhase where
  toFun q := Real.sqrt 2 • phaseEquiv.symm (coordinates 0 (energyData c (0, (q, 0))))
  map_add' q r := by
    rw [momentumTestData_add, coordinates_add
      (Canonical.CarrierLabels.smoothLabels c (0, (q, 0)) 0)
      (Canonical.CarrierLabels.smoothLabels c (0, (r, 0)) 0), map_add, smul_add]
  map_smul' s q := by
    rw [show ((0, (s • q, 0)) : Label) = s • (0, (q, 0)) by simp,
      energyData_smul, coordinates_smul _ (Canonical.CarrierLabels.smoothLabels c (0, (q, 0)) 0),
      map_smul, smul_comm]
    rfl

private theorem momentumTTTest_norm (c : Constants) (q : TT) :
    ‖momentumTTTest c q‖ = ‖spatialTTTest q‖ := by
  let z : Label := (0, (q, 0))
  have hz := Canonical.CarrierLabels.smoothLabels c z 0
  have hsq : ‖momentumTTTest c q‖^2 = ‖spatialTTTest q‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ⟪Real.sqrt 2 • phaseEquiv.symm (coordinates 0 (energyData c z)),
      Real.sqrt 2 • phaseEquiv.symm (coordinates 0 (energyData c z))⟫_ℝ =
        ⟪tensorL2 q.val, tensorL2 q.val⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two,
      Real.sq_sqrt (by norm_num), hilbertCoordinateZero_inner hz hz,
      pair_norm_sq (X_zero_iff.mp hz), ← Complex.ofReal_pow, Complex.ofReal_re,
      ← freeEnergy_eq_normAmp_sq c z, freeEnergy_flat, tensorL2_inner]
    have he : flat z.2 z.2 = ∫ x, ∑ i, ∑ j, q.val i j x * q.val i j x := by
      simp [z, flat]
    rw [he, show flat (sliceLap z.1) z.1 = 0 by simp [z, flat]]
    ring
  nlinarith [norm_nonneg (momentumTTTest c q), norm_nonneg (spatialTTTest q)]

/-- The linear isometric embedding of spatial TT momentum into the completed
Fourier phase coordinates, with the factor √2 of the energy convention included. -/
def ttMomentumEmbedding (c : Constants) : spatialTT →ₗᵢ[ℝ] HilbertPhase :=
  (momentumTTTest c).extendOfIsometry spatialTTTest_dense (momentumTTTest_norm c)

theorem ttMomentumEmbedding_test (c : Constants) (q : TT) :
    ttMomentumEmbedding c (spatialTTTest q) =
      Real.sqrt 2 • phaseEquiv.symm (coordinates 0 (energyData c (0, (q, 0)))) :=
  LinearMap.extendOfIsometry_eq (momentumTTTest c) spatialTTTest_dense (momentumTTTest_norm c) q

/-- Spatial TT momenta in the canonical phase coordinates. -/
def ttMomentumPhase (c : Constants) : spatialTT →L[ℝ] Phase :=
  (Real.sqrt 2)⁻¹ •
    (phaseEquiv.toContinuousLinearMap ∘L (ttMomentumEmbedding c).toContinuousLinearMap)

theorem ttMomentumPhase_test (c : Constants) (q : TT) :
    ttMomentumPhase c (spatialTTTest q) = coordinates 0 (energyData c (0, (q, 0))) := by
  simp only [ttMomentumPhase, smul_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, ttMomentumEmbedding_test, map_smul,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, smul_smul]
  rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', one_smul]

end QG.Scalar.Fields
