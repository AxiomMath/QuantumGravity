import QG.Scalar.Geometry.MassVariation.MassRayProducts
import QG.Scalar.Geometry.MassVariation.FreeSpatialJets

/-! The affine free-field contribution to the physical action rates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.Calibration QG.Geometry QG.Geometry.Hamiltonian

theorem massRay_freeField_affine {y w : Amp} (hy : X 2 y) (hw : X 2 w) (t : ℝ) :
    (∀ j, position (y + t • w) j = position y j + t • position w j) ∧
    (∀ j, velocity (y + t • w) j = velocity y j + t • velocity w j) := by
  have hs := x_add hy (x_smul t hw)
  constructor <;> intro j <;> funext x
  · rw [← positionEvaluation_eq le_rfl hs, coordinates_add hy (x_smul t hw),
      coordinates_smul t hw, map_add, map_smul, positionEvaluation_eq le_rfl hy,
      positionEvaluation_eq le_rfl hw]
    rfl
  · rw [← velocityEvaluation_eq le_rfl hs, coordinates_add hy (x_smul t hw),
      coordinates_smul t hw, map_add, map_smul, velocityEvaluation_eq le_rfl hy,
      velocityEvaluation_eq le_rfl hw]
    rfl

private theorem partialD_affine {f g : Function3} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (t : ℝ) (i : Axis) :
    partialD (f + t • g) i x = partialD f i x + t * partialD g i x := by
  rw [partialD, fderiv_add hf (hg.const_smul _), _root_.add_apply, fderiv_const_smul_field]
  rfl

def freeMassRate (y : Amp) : RateIndex → Space3 → ℝ
  | .inl (k,i,j) => fun x => units.kappa * partialD (position y (tt i j)) k x
  | .inr (.inl (i,j)) => fun x => velocity y (tt i j) x / units.kappa
  | .inr (.inr (.inl _)) => velocity y sc
  | .inr (.inr (.inr (.inl i))) => partialD (position y sc) i
  | .inr (.inr (.inr (.inr _))) => 0

theorem freeMassRate_continuous {y : Amp} (hy : SmoothEnergy y) (i : RateIndex) :
    Continuous (freeMassRate y i) := by
  have hp (j : Component) (k : Axis) :=
    (partialD_smooth (m := 1) (Energy.position_smooth hy j) k).continuous
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
  · exact continuous_const.mul (hp _ _)
  · exact (Energy.velocity_smooth hy (tt i j)).continuous.div_const _
  · exact (Energy.velocity_smooth hy sc).continuous
  · exact hp _ _
  · exact continuous_const
  · exact continuous_const

theorem freeMassRate_memLp {y : Amp} (hy : SmoothEnergy y) (i : RateIndex) :
    MemLp (freeMassRate y i) 2 volume := by
  have hp (j : Component) (k : Axis) : MemLp (partialD (position y j) k) 2 volume :=
    (free_spatial_jets hy j [k]).1.2 (by simp)
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
  · exact (hp _ _).const_mul _
  · simpa only [freeMassRate, div_eq_mul_inv, spatialDerivative, List.foldr_nil] using
      ((free_spatial_jets hy (tt i j) []).2.2).mul_const units.kappa⁻¹
  · exact (free_spatial_jets hy sc []).2.2
  · exact hp _ _
  · exact MemLp.zero
  · exact MemLp.zero

theorem freeMassRate_affine {y w : Amp} (hy : SmoothEnergy y) (hw : SmoothEnergy w)
    (t : ℝ) (i : RateIndex) (x : Space3) :
    freeMassRate (y + t • w) i x = freeMassRate y i x + t * freeMassRate w i x := by
  obtain ⟨hp, hv⟩ := massRay_freeField_affine (hy 2) (hw 2) t
  have hd (j : Component) (k : Axis) :
      partialD (position (y + t • w) j) k x =
        partialD (position y j) k x + t * partialD (position w j) k x := by
    rw [hp, partialD_affine ((Energy.position_smooth hy j).differentiable (by norm_num) x)
      ((Energy.position_smooth hw j).differentiable (by norm_num) x)]
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩ <;>
    simp only [freeMassRate, hd, hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_div, mul_div_assoc, mul_add, mul_left_comm, Pi.zero_apply, mul_zero, add_zero]

/-- The actual ADM momentum and gradient entries split into the affine
free rates and the strictly spatial derivatives of the auxiliary fields. -/
theorem baseDensityRates_eq_free_add {y : Amp} {a : Aux} (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, Differentiable ℝ f) (i : RateIndex) (x : Space3) :
    (baseDensityRates units y a x).entry i =
      freeMassRate y i x + (densityRatesDirection a x).entry i := by
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
  · change partialD (fun z => (1 + a.1.1 z) * kr i j + units.kappa * position y (tt i j) z) k x =
      units.kappa * partialD (position y (tt i j)) k x + partialD a.1.1 k x * kr i j
    have hu := (ha _ (auxiliarySlot_mem a (false, none)) x).hasFDerivAt
    change HasFDerivAt a.1.1 (fderiv ℝ a.1.1 x) x at hu
    have hq := ((Energy.position_smooth hy (tt i j)).differentiable (by norm_num) x).hasFDerivAt
    have he := (((hu.const_add 1).mul_const (kr i j)).add (hq.const_mul units.kappa)).fderiv
    have h := DFunLike.congr_fun he (axis k)
    change partialD (fun z => (1 + a.1.1 z) * kr i j + units.kappa * position y (tt i j) z) k x =
      _ at h
    rw [h]
    simp only [add_apply, smul_apply, smul_eq_mul, partialD]
    ring
  · simp only [DensityRates.entry, freeMassRate, densityRatesDirection, baseDensityRates,
      densityRates, Fields.momentum, Energy.potentials, Energy.data, Matrix.of_apply,
      longitudinal, divergence]
    ring
  · simp [DensityRates.entry, freeMassRate, densityRatesDirection, baseDensityRates, densityRates, Energy.data]
  · simp [DensityRates.entry, freeMassRate, densityRatesDirection, baseDensityRates, densityRates, Energy.data]
  · simp [DensityRates.entry, freeMassRate, densityRatesDirection, baseDensityRates, densityRates, Energy.multipliers]
  · simp [DensityRates.entry, freeMassRate, densityRatesDirection, baseDensityRates, densityRates, Energy.multipliers]

theorem massRayRate_eq_free_add {y v : Amp} {solve : Amp → Aux}
    (hy : SmoothEnergy y) (hv : SmoothEnergy (toEnergy units v)) (t : ℝ)
    (ha : Energy.Stationary units (packet y v t) 0 (solve (packet y v t)))
    (i : RateIndex) (x : Space3) :
    massRayRate y solve v i t x =
      (freeMassRate y i x + t * freeMassRate (toEnergy units v) i x) +
        (densityRatesDirection (solve (packet y v t)) x).entry i := by
  dsimp only [massRayRate]
  rw [baseDensityRates_eq_free_add (y := packet y v t) (fun n => x_add (hy n) (x_smul t (hv n)))
    (fun f hf => ((ha.regular f hf).1 1).differentiable (by norm_num))]
  rw [packet, freeMassRate_affine hy hv]


end QG.Scalar.Geometry.Dirichlet
