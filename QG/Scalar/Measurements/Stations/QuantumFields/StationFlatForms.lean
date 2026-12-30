import QG.Scalar.Measurements.Stations.QuantumFields.StationHalfFourier
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore
import QG.Scalar.Measurements.Area.Traces.RadialEnergy

/-! The canonical face forms on a finite angular list of flat compact profiles. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null
open scoped Classical ComplexConjugate ContDiff ENNReal Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Measurements.Area
open private station_transform_weight_integrable
  from QG.Scalar.Measurements.Stations.QuantumFields.StationHalfFourier

set_option autoImplicit false

private theorem stationFlat_radialGram_re {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    (Cone.radialGram f f).re = ∫ p in Ioi (0 : ℝ), p * ‖transform1 f p‖^2 := by
  have hi : IntegrableOn (fun p => p * ‖transform1 f p‖^2) (Ioi (0 : ℝ)) :=
    (station_transform_weight_integrable hf hs).integrableOn.congr_fun
      (fun p hp => by
        change |p| * ‖transform1 f p‖^2 = p * ‖transform1 f p‖^2
        rw [abs_of_pos (mem_Ioi.mp hp)]) measurableSet_Ioi
  have hcast := Complex.ofRealCLM.integral_comp_comm hi
  change (∫ p in Ioi (0 : ℝ), Complex.ofReal (p * ‖transform1 f p‖^2)) =
    Complex.ofReal (∫ p in Ioi (0 : ℝ), p * ‖transform1 f p‖^2) at hcast
  have hNorm (p : ℝ) :
      conj (transform1 f p) * transform1 f p = (‖transform1 f p‖^2 : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  unfold Cone.radialGram
  simp_rw [hNorm, ← Complex.ofReal_mul]
  rw [hcast, Complex.ofReal_re]

/-- Exact half-norm square on a finite angular list of smooth flat profiles. -/
theorem stationFlat_halfNorm_sq {B : ℝ} {F : Profile} (hF : smoothList F (Ioo 0 B))
    (s : Finset ModeIndex) (hs : Function.support F ⊆ ↑s) :
    halfNorm F ^ 2 = ∑ j ∈ s, 2 * (Cone.radialGram (F j) (F j)).re := by
  let I (j : ModeIndex) := ∫ p in Ioi (0 : ℝ), p * ‖transform1 (F j) p‖^2
  let N (j : ModeIndex) := ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (((F j z.1-F j z.2)/(z.1-z.2))^2)
  obtain ⟨⟨K,hK,_,hSupp⟩,hDiff,_⟩ := hF
  have hMode (j : ModeIndex) : ContDiff ℝ ∞ (F j) ∧ HasCompactSupport (F j) :=
    ⟨contDiff_infty.mpr (hDiff j), hK.of_isClosed_subset isClosed_closure (hSupp j)⟩
  have hN (j : ModeIndex) :
      ENNReal.ofReal (1/(2*Real.pi)) * N j = ENNReal.ofReal (2 * I j) :=
    stationHalfFourier (hMode j).1 (hMode j).2
  have hNonneg (j : ModeIndex) : 0 ≤ 2 * I j :=
    mul_nonneg zero_le_two
      (setIntegral_nonneg measurableSet_Ioi fun p hp =>
        mul_nonneg (mem_Ioi.mp hp).le (sq_nonneg _))
  have hZero (j : ModeIndex) (hj : j ∉ s) : N j = 0 := by
    have hz : F j = 0 := Function.notMem_support.mp fun h => hj (hs h)
    simp [N,hz]
  rw [halfNorm,Real.sq_sqrt ENNReal.toReal_nonneg]
  change (ENNReal.ofReal (1/(2*Real.pi)) * ∑' j, N j).toReal = _
  rw [tsum_eq_sum hZero,Finset.mul_sum]
  simp_rw [hN, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => hNonneg j),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ => hNonneg j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [stationFlat_radialGram_re (hMode j).1 (hMode j).2]

/-- The flat-order Dirichlet energy on the supported affine interval equals
the sum of the radial degree energies on the whole positive ray. -/
theorem stationFlat_energyForm_toReal {B : ℝ} {F : Profile} (hb : 0 < B)
    (hF : smoothList F (Ioo 0 B)) (s : Finset ModeIndex) (hs : Function.support F ⊆ ↑s) :
    (energyForm false B F).toReal = ∑ j ∈ s, Cone.degreeEnergy j.degree (F j) := by
  let Eu (j : ModeIndex) := Cone.degreeDensity j.degree (F j)
  let E (j : ModeIndex) := ∫⁻ t in Ioo 0 B, ENNReal.ofReal (Eu j t)
  have hEnergy : energyForm false B F = ∑' j, E j := by
    simp only [energyForm,order,Bool.false_eq_true,false_and,ite_false,Eu,E,Cone.degreeDensity]
  have hTotals := (faceEnergyDomain_smooth (positive := false) hb hF).2.2
  rw [hEnergy] at hTotals
  have hFinite (j : ModeIndex) : E j ≠ ⊤ := ((ENNReal.le_tsum (f := E) j).trans_lt hTotals).ne
  have hNonneg (j : ModeIndex) (t : ℝ) : 0 ≤ Eu j t := by
    dsimp only [Eu,Cone.degreeDensity]
    positivity
  have hZero (j : ModeIndex) (hj : j ∉ s) : E j = 0 := by
    have hz : F j = 0 := Function.notMem_support.mp fun h => hj (hs h)
    simp [E,Eu,Cone.degreeDensity,hz,Pi.zero_def]
  rw [hEnergy,tsum_eq_sum hZero,ENNReal.toReal_sum (fun j _ => hFinite j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hMeas : Measurable (Eu j) := by
    have hc := (hF.2.1 j 0).continuous.measurable
    unfold Eu Cone.degreeDensity
    exact ((measurable_deriv (F j)).pow_const 2).add
      (measurable_const.mul ((hc.div measurable_id).pow_const 2))
  have hInt : IntegrableOn (Eu j) (Ioo 0 B) :=
    (lintegral_ofReal_ne_top_iff_integrable hMeas.aestronglyMeasurable
      (ae_of_all _ (hNonneg j))).mp (hFinite j)
  dsimp only [E]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ (hNonneg j)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun t _ => hNonneg j t)]
  have hSupp : tsupport (F j) ⊆ Ioo 0 B := by
    obtain ⟨K,_,hK,hFK⟩ := hF.1
    exact (hFK j).trans hK
  change (∫ t in Ioo 0 B, Eu j t) = ∫ t in Ioi (0 : ℝ), Eu j t
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self
  intro t ht
  have hOut : t ∈ (tsupport (F j))ᶜ := fun ht' => ht.2 (hSupp ht')
  have hNear : ∀ᶠ u in 𝓝 t, u ∉ tsupport (F j) :=
    isClosed_closure.isOpen_compl.mem_nhds hOut
  have hLocal : F j =ᶠ[𝓝 t] (0 : ℝ → ℝ) :=
    hNear.mono fun _ h => image_eq_zero_of_notMem_tsupport h
  simp [Eu,Cone.degreeDensity,hLocal.eq_of_nhds,hLocal.deriv_eq,Pi.zero_def]

end QG.Scalar.Measurements.Stations
