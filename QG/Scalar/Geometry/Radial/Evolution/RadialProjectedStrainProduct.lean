import QG.Scalar.Geometry.Radial.Evolution.RadialProjectedStrain
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedShiftProduct

/-! The exact nonconstant strain product is screened in physical L². -/

noncomputable section
open Filter MeasureTheory
open scoped Convolution ENNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Scalar.Fields
open private cartesianIntegral_bound from QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorL2

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

private theorem derivative_angularProduct_memLp {d s : Space3 → ℂ}
    (hd : Measurable d) (hs : Measurable s) (hD : Integrable (fun q => (1 + ‖q‖) * ‖d q‖))
    (hS : MemLp (fun q => (1 + ‖q‖) * ‖s q‖) 2 volume) (a : Axis) :
    MemLp (derivWeight a (radialAngularProductSpectrum d s)) 2 volume := by
  let F (q : Space3) := (1 + ‖q‖) * ‖d q‖
  let G (q : Space3) := (1 + ‖q‖) * ‖s q‖
  let K (k q : Space3) := ((k a : ℂ) * Complex.I) * (d q * s (k - q))
  have hF : Measurable F := by dsimp only [F]; fun_prop
  have hG : Measurable G := by dsimp only [G]; fun_prop
  have hK : Measurable (fun p : Space3 × Space3 => K p.1 p.2) := by
    dsimp only [K]
    fun_prop
  have hD' : eLpNorm (fun q => ‖F q‖ₑ) 1 volume < ∞ := by
    rw [eLpNorm_enorm _ hF.aestronglyMeasurable]
    exact (memLp_one_iff_integrable.mpr hD).eLpNorm_lt_top
  have hS' : eLpNorm (fun q => ‖G q‖ₑ) 2 volume < ∞ := by
    rw [eLpNorm_enorm _ hG.aestronglyMeasurable]
    exact hS.eLpNorm_lt_top
  have hDom (k q : Space3) : ‖K k q‖ₑ ≤ ‖F q‖ₑ * ‖G (k-q)‖ₑ := by
    rw [← enorm_mul, ← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff]
    · have hWeight : ‖k a‖ ≤ (1 + ‖q‖) * (1 + ‖k-q‖) := calc
        _ ≤ ‖k‖ := PiLp.norm_apply_le _ _
        _ ≤ ‖q‖ + ‖k-q‖ := norm_le_insert' k q
        _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg q) (norm_nonneg (k-q))]
      simp only [K, F, G, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + ‖q‖),
        abs_of_nonneg (by positivity : 0 ≤ 1 + ‖k-q‖),
        abs_of_nonneg (norm_nonneg (d q)), abs_of_nonneg (norm_nonneg (s (k-q)))]
      calc
        _ ≤ ((1 + ‖q‖) * (1 + ‖k - q‖)) * (‖d q‖ * ‖s (k - q)‖) :=
          mul_le_mul_of_nonneg_right hWeight (by positivity)
        _ = _ := by ring
    · exact norm_nonneg _
  have hL := (cartesianIntegral_bound hF.enorm hG.enorm hD' hS' hK hDom).2.1
  apply (hL.const_mul (radialAngularFactor : ℂ)).ae_eq
  refine .of_forall fun k => ?_
  change (radialAngularFactor : ℂ) * (∫ q, K k q) = (k a : ℂ) * Complex.I *
    ((radialAngularFactor : ℂ) * ∫ q, d q * s (k - q))
  rw [show (∫ q, K k q) = ((k a : ℂ) * Complex.I) * ∫ q, d q * s (k-q)
    from integral_const_mul _ _]
  ring

end QG.Scalar.Geometry

namespace QG.Scalar.Geometry.Dirichlet.SelectedScalarDirection

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Scalar.Fields QG.Boson.TensorTests
open private realInverseAngular realInverseAngular_toLp_ae
  from QG.Scalar.Geometry.Dirichlet.Plancherel
open private radial_strain_first_moment radial_angularProduct_first_moment from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedShiftProduct

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {A : Canonical.BH.Continuation g J} {K : Set ℝ}

/-- The physical TT projection of one derivative of the nonconstant
conformal coefficient times the shift strain equals the inverse of
the normalized screened product spectrum already priced at order six. -/
theorem nonconstant_tangent_strain_physical_projection (r : SelectedScalarDirection A K C)
    {d : Space3 → ℂ} {Y : Space3 → Axis → ℂ} (hd : Measurable d) (hd₁ : Integrable d)
    (hD : Integrable (fun k => ‖k‖ * ‖d k‖)) (hCon : (A.a r.t).1.1 = inverseReal d)
    (hY : ∀ i, Measurable (fun k => Y k i))
    (a : Axis) (H : ∀ i j, SpatialLpJets 2 6 (r.tangentShiftStrain i j))
    (hStrain : ∀ i j, (fun k => radialNativeShiftStrain Y k (tt i j)) =ᵐ[volume]
      slotFourier (r.tangentShiftStrain i j) (H i j).value) :
    let F : Metric3 := fun x => Matrix.of fun i j =>
      partialD ((A.a r.t).1.1 * r.tangentShiftStrain i j) a x
    ∃ hF : ∀ i j, MemLp (fun x => F x i j) 2 volume,
      ∃ h : ∀ i j, MemLp (screenedStrainSpectrum d Y (tt i j) a) 2 volume,
        ∀ i j, spatialTT.starProjection (spatialTensorL2 F hF) (i,j) =
          realInverseAngular ((h i j).toLp _) := by
  intro F
  let v : Amp := fun k b =>
    derivWeight a (radialAngularProductSpectrum d (fun l => radialNativeShiftStrain Y l b)) k
  let s (i j : Axis) (k : Space3) := radialNativeShiftStrain Y k (tt i j)
  have hD' : Integrable (fun k => (1 + ‖k‖) * ‖d k‖) := by
    simpa only [add_mul, one_mul] using hd₁.norm.fun_add hD
  have hv (i j : Axis) : MemLp (fun k => v k (tt i j)) 2 volume := by
    have hs : Measurable (s i j) := by
      change Measurable (fun k : Space3 => Complex.I * ((k i : ℂ) * Y k j + (k j : ℂ) * Y k i))
      have hYi := hY i
      have hYj := hY j
      fun_prop
    have hbase := (Lp.memLp (angularFourierL2 ((H i j).value.toLp _))).ae_eq (hStrain i j).symm
    have hWeighted : MemLp (fun k => ‖k‖ * ‖s i j k‖) 2 volume := by
      apply (angularFourierL2_norm_memLp ((H i j).lower (by decide : 1 ≤ 6))).norm.ae_eq
      filter_upwards [hStrain i j] with k hk
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      change ‖k‖ * ‖slotFourier (r.tangentShiftStrain i j) (H i j).value k‖ = _
      rw [show s i j k = _ from hk]
    have he : (fun k => (1 + ‖k‖) * ‖s i j k‖) =
        ((fun k => ‖s i j k‖) + fun k => ‖k‖ * ‖s i j k‖) := by
      funext k
      simp only [Pi.add_apply, add_mul, one_mul]
    exact derivative_angularProduct_memLp hd hs hD' (by rw [he]; exact hbase.norm.add hWeighted) a
  have hv₁ (i j : Axis) : Integrable (fun k => v k (tt i j)) := by
    have hs₁ := (slotFourier_integrable ((H i j).lower (by decide : 2 ≤ 6))).congr (hStrain i j).symm
    have hProduct : Integrable (radialAngularProductSpectrum d (s i j)) :=
      (hd₁.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) hs₁).smul _
    have hMoment := radial_angularProduct_first_moment hd₁ hs₁ hD
      (radial_strain_first_moment ((H i j).lower (by decide : 3 ≤ 6)) (hStrain i j))
    apply hMoment.mono'
    · exact (((PiLp.continuous_apply 2 _ a).measurable.complex_ofReal.mul
          measurable_const).aestronglyMeasurable.mul hProduct.aestronglyMeasurable)
    · refine .of_forall fun k => ?_
      simp only [v, derivWeight, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le k a) (norm_nonneg _)
  have hRead (i j : Axis) : (fun x => F x i j) = inverseReal (fun k => v k (tt i j)) :=
    tangent_strain_angularProduct_derivative_readout r hd₁ hD hCon a i j (H i j) (hStrain i j)
  have hInv (i j : Axis) := realInverseAngular_toLp_ae (hv₁ i j) (hv i j)
  let hF (i j : Axis) : MemLp (fun x => F x i j) 2 volume :=
    (Lp.memLp _).ae_eq ((hInv i j).trans (hRead i j).symm.eventuallyEq)
  let u := spatialTensorL2 F hF
  have hU (i j : Axis) : u (i,j) = realInverseAngular ((hv i j).toLp _) := by
    apply Lp.ext
    exact (spatialTensorL2_ae hF i j).trans ((hRead i j).eventuallyEq.trans (hInv i j).symm)
  have hz : ∀ᵐ k ∂volume, v k sc = 0 := by
    refine .of_forall fun k => ?_
    simp [v, derivWeight, radialAngularProductSpectrum, radialNativeShiftStrain, sc, convolution_def]
  obtain ⟨h, hEq⟩ := radial_physical_tt_projection_of_inverse u hv hz hU
  have he (b : Component) : (fun k => radialMeshFibreProjection k (v k) b) =
      screenedStrainSpectrum d Y b a := by
    funext k
    simp only [v, screenedStrainSpectrum, derivWeight, radialMeshFibreProjection, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨hF, fun i j => (he (tt i j)) ▸ h i j, fun i j => ?_⟩
  simpa only [← he] using hEq i j

end QG.Scalar.Geometry.Dirichlet.SelectedScalarDirection
