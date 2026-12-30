import QG.Scalar.Geometry.Dirichlet.PerturbSpatial
import QG.Scalar.Geometry.Dirichlet.PhysicalRates
import QG.Scalar.Geometry.Dirichlet.InverseHilbert

/-! Uniform stability of the actual canonical auxiliary inverse near the vacuum. -/

noncomputable section
open Filter Matrix Set MeasureTheory
open scoped Topology ENNReal NNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 500000

private def flatValueCoordinates : ValueCoordinates := ((fun i j => kr i j),0,0)

private theorem flatMetric :
    (DensityValues.ofCoords flatValueCoordinates).metric = (1 : Mat3) := by
  ext i j
  simp [DensityValues.ofCoords, flatValueCoordinates, kr, Matrix.one_apply]

private theorem flatDet : 0 < (DensityValues.ofCoords flatValueCoordinates).metric.det := by
  rw [flatMetric, Matrix.det_one]
  exact zero_lt_one

private theorem zeroEnergyData (c : Constants) : energyData c 0 = 0 := by
  rw [energyData, QG.Boson.amplitude_zero_label, toEnergy]
  funext k
  simp [weightedAmp]

private theorem vacuumStationary (c : Constants) : Energy.Stationary c 0 0 0 := by
  obtain ⟨r,hr,_,h⟩ := weightedLift_stationary c
  simpa only [weightedLift_origin, zeroEnergyData] using h 0 ((smallData_nhds hr).self_of_nhds)

private theorem vacuumSmooth (c : Constants) : SmoothEnergy (0 : Amp) := by
  simpa only [zeroEnergyData] using CarrierLabels.smoothLabels c 0

theorem energyData_zero_fields : Energy.data (0 : Amp) = ⟨0,0,0,0⟩ := by
  have hq (i : Component) : position (0 : Amp) i = 0 := by
    funext x
    simp [position, inverseReal, realMate]
  have hp (i : Component) : velocity (0 : Amp) i = 0 := by
    funext x
    simp [velocity, inverseReal, realMate]
  simp only [Energy.data, hq, hp]
  rfl

private theorem vacuumValues (c : Constants) (x : Space3) :
    baseDensityValues c 0 0 x = DensityValues.ofCoords flatValueCoordinates := by
  unfold baseDensityValues densityValues
  rw [energyData_zero_fields]
  simp only [DensityValues.ofCoords, flatValueCoordinates, Fields.metric, Energy.potentials, Energy.multipliers,
    Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, add_zero, one_mul]
  rfl

private theorem vacuumMetricFunction (c : Constants) :
    (Energy.data (0 : Amp)).metric c (Energy.potentials (0 : Aux)) = fun _ => (1 : Mat3) := by
  funext x
  exact (congrArg DensityValues.metric (vacuumValues c x)).trans flatMetric

private theorem vacuumRates (c : Constants) (x : Space3) :
    baseDensityRates c 0 0 x = DensityRates.ofCoords 0 := by
  unfold baseDensityRates densityRates
  rw [vacuumMetricFunction, energyData_zero_fields]
  simp [DensityRates.ofCoords, Fields.momentum, Energy.potentials, Energy.multipliers,
    entryD, partialD, fderiv_const_apply, fderiv_zero]
  rfl

private theorem variation_zero : QG.ScalarModel.variation (0 : Aux) := by
  intro f hf
  have he : f = 0 := by
    simpa [auxFields, List.mem_ofFn] using hf
  subst f
  exact ⟨HasCompactSupport.zero, fun _ => contDiff_const⟩

private theorem baseCoords_continuous {c : Constants} {y : Amp} {a : Aux}
    (h : Energy.Stationary c y 0 a) (hy : SmoothEnergy y) :
    Continuous (fun x => (baseDensityValues c y a x).coords) ∧
    Continuous (fun x => (baseDensityRates c y a x).coords) := by
  have hr := Energy.regularPoint_of_stationary h hy
  have hc := planeInputs_continuous hr hy (fun f hf => (h.regular f hf).1 2)
    variation_zero variation_zero
  exact ⟨hc.fst, hc.snd.fst⟩

private theorem jet_continuous {v : Aux} (hv : QG.ScalarModel.variation v) (i : AuxiliaryJet) :
    Continuous (auxiliaryJet v i) := by
  rcases i with i | ⟨i,k⟩
  · exact ((hv _ (auxiliarySlot_mem v i)).2 1).continuous
  · exact (partialD_smooth (m := 1) ((hv _ (auxiliarySlot_mem v i)).2 2) k).continuous

private theorem jet_zero_outside {v : Aux} {x : Space3} (hx : x ∉ auxiliarySupport v)
    (i : AuxiliaryJet) : auxiliaryJet v i x = 0 := by
  have h (j : AuxiliarySlot) : auxiliarySlot v j =ᶠ[𝓝 x] 0 := by
    have hj : x ∉ tsupport (auxiliarySlot v j) := fun ht => hx (mem_iUnion.mpr ⟨j,ht⟩)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hj] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rcases i with i | ⟨i,k⟩
  · exact (h i).eq_of_nhds
  · change partialD (auxiliarySlot v i) k x = 0
    rw [partialD, ((h i).fderiv (𝕜 := ℝ)).eq_of_nhds]
    exact congrFun (partialD_zero k) x

private theorem canonicalHessianDensity_integrable {c : Constants} {y : Amp} {a v w : Aux}
    (h : Energy.Stationary c y 0 a) (hy : SmoothEnergy y)
    (hv : QG.ScalarModel.variation v) (hw : QG.ScalarModel.variation w) :
    Integrable (auxiliaryKernelDensity (canonicalHessianKernel c y a) v w) := by
  obtain ⟨hV,hD⟩ := baseCoords_continuous h hy
  have hr := Energy.regularPoint_of_stationary h hy
  let Z := fun x => ((baseDensityValues c y a x).coords, (baseDensityRates c y a x).coords)
  have hZ : Continuous Z := hV.prodMk hD
  have hvalue (H : DensityValues) : DensityValues.ofCoords H.coords = H := by cases H; rfl
  have hrate (D : DensityRates) : DensityRates.ofCoords D.coords = D := by cases D; rfl
  have hcoeff (i j : AuxiliaryJet) : Continuous (canonicalHessianKernel c y a i j) := by
    let F := fun z : ValueCoordinates × RateCoordinates =>
      densityJetCoefficient c (DensityValues.ofCoords z.1) (DensityRates.ofCoords z.2) i j
    have he : canonicalHessianKernel c y a i j = F ∘ Z := by
      funext x
      dsimp only [canonicalHessianKernel, F, Z, Function.comp_apply]
      rw [hvalue, hrate]
    rw [he]
    apply continuous_iff_continuousAt.mpr
    intro x
    have hp : 0 < (DensityValues.ofCoords (Z x).1).metric.det := by
      rw [show DensityValues.ofCoords (Z x).1 = baseDensityValues c y a x from hvalue _]
      change 0 < ((Energy.data y).metric c (Energy.potentials a) x).det
      exact (hr.positive x).det_pos
    have hF : ContinuousAt F (Z x) := densityJetCoefficient_continuousAt_coords c (Z x) hp i j
    exact hF.comp (f := Z) (hZ.continuousAt (x := x))
  let F := auxiliaryKernelDensity (canonicalHessianKernel c y a) v w
  have hcont : Continuous F :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hcoeff i j).mul (jet_continuous hv i)).mul (jet_continuous hw j)
  have hk : HasCompactSupport F := by
    apply HasCompactSupport.intro (auxiliarySupport_compact hv)
    intro x hx
    simp only [F, auxiliaryKernelDensity, jet_zero_outside hx, mul_zero, zero_mul,
      Finset.sum_const_zero]
  exact hcont.integrable_of_hasCompactSupport hk

private theorem canonicalHessian_diff {c : Constants} {y : Amp} {a v w : Aux}
    (h : Energy.Stationary c y 0 a) (hy : SmoothEnergy y)
    (hv : QG.ScalarModel.variation v) (hw : QG.ScalarModel.variation w) :
    auxiliaryHessian (Energy.action c y 0) a v w - auxiliaryHessian (Energy.action c 0 0) 0 v w =
      ∫ x, auxiliaryKernelDensity (fieldHessianDifference c flatValueCoordinates
        (fun x => (baseDensityValues c y a x).coords) (fun x => (baseDensityRates c y a x).coords)) v w x := by
  rw [canonical_mixed_hessian_eq_kernel h hy hv hw,
    canonical_mixed_hessian_eq_kernel (vacuumStationary c) (vacuumSmooth c) hv hw,
    ← integral_sub (canonicalHessianDensity_integrable h hy hv hw)
      (canonicalHessianDensity_integrable (vacuumStationary c) (vacuumSmooth c) hv hw)]
  apply integral_congr_ae (.of_forall fun x => ?_)
  simp only [auxiliaryKernelDensity, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [fieldHessianDifference, fieldHessianCoefficient, canonicalHessianKernel, vacuumValues,
    vacuumRates]
  change _ = (densityJetCoefficient c (baseDensityValues c y a x) (baseDensityRates c y a x) i j -
    densityJetCoefficient c (DensityValues.ofCoords flatValueCoordinates) (DensityRates.ofCoords 0) i j) *
      auxiliaryJet v i x * auxiliaryJet w j x
  ring

/-- Any prescribed mixed Dirichlet tolerance holds on a sufficiently small
common ball of the strong physical and auxiliary sizes. -/
theorem canonicalDirichletFormClose_near_vacuum (c : Constants) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ (y : Amp) (a : Aux) (R : ℝ), SmoothEnergy y → Energy.Stationary c y 0 a →
      SmallBranch.smallAux R a → xNorm 2 y + SmallBranch.auxNorm a ≤ r →
      DirichletFormClose (Energy.action c y 0) (Energy.action c 0 0) a 0 δ := by
  let J := (Fintype.card AuxiliaryJet : ℝ)^2 * testSobolevConstant^2
  have hJ : 0 < J := by
    have hcard : (0 : ℝ) < Fintype.card AuxiliaryJet := by exact_mod_cast Fintype.card_pos
    exact mul_pos (pow_pos hcard _) (pow_pos testSobolevConstant_pos _)
  let ε := δ / J
  have hε : 0 < ε := div_pos hδ hJ
  obtain ⟨rV,hrV,rD,hrD,hfield⟩ := fieldHessianDifference_small c flatValueCoordinates flatDet hε
  obtain ⟨CV,hCV,hvalues⟩ := baseDensityValues_pointwise c
  obtain ⟨CD,hCD,hrates⟩ := baseDensityRates_lpNorm_three c
  let r := min (rV / CV) (rD / CD)
  have hr : 0 < r := lt_min (div_pos hrV hCV) (div_pos hrD hCD)
  refine ⟨r,hr,fun y a R hy h hs hsize => ?_⟩
  let V := fun x => (baseDensityValues c y a x).coords
  let D := fun x => (baseDensityRates c y a x).coords
  obtain ⟨hV,hD⟩ := baseCoords_continuous h hy
  obtain ⟨hDL,hDn⟩ := hrates y a R hy h hs
  have hVV (x : Space3) : dist (V x) flatValueCoordinates ≤ rV := by
    rw [dist_eq_norm]
    exact (hvalues y a R hy h hs x).trans (by
      simpa only [mul_comm CV] using (le_div_iff₀ hCV).mp (hsize.trans (min_le_left _ _)))
  have hDD : lpNorm D 3 volume ≤ rD :=
    hDn.trans (by
      simpa only [mul_comm CD] using (le_div_iff₀ hCD).mp (hsize.trans (min_le_right _ _)))
  have hkernel := hfield V D hV hD hVV hDL hDD
  have hclose := dirichletFormClose_of_kernel hkernel
    (fun _ hv _ hw => canonicalHessian_diff h hy hv hw)
  have hδeq : J * ε = δ := by dsimp [ε]; rw [mul_comm, div_mul_cancel₀ _ hJ.ne']
  simpa only [← hδeq] using hclose

/-- Uniform canonical inverse bound on one common small strong ball. -/
theorem canonicalInverseBound_near_vacuum (c : Constants) :
    ∃ r > 0, ∃ C > 0, ∀ (y : Amp) (a : Aux) (R : ℝ), SmoothEnergy y →
      Energy.Stationary c y 0 a → SmallBranch.smallAux R a →
      xNorm 2 y + SmallBranch.auxNorm a ≤ r → InverseBound (Energy.action c y 0) a C := by
  obtain ⟨C,hC,_,hstable⟩ := vacuum_inverseBound_stable c
  let δ := (2*C)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (mul_pos (by norm_num) hC)
  have hm : C * δ < 1 := by
    have he : C * δ = 1/2 := by dsimp [δ]; field_simp
    rw [he]
    norm_num
  obtain ⟨r,hr,hclose⟩ := canonicalDirichletFormClose_near_vacuum c hδ
  exact ⟨r,hr,max (C+δ) (C/(1-C*δ)), (add_pos hC hδ).trans_le (le_max_left _ _),
    fun y a R hy hs ha hsize => hstable _ _ _ hδ.le hm (hclose y a R hy hs ha hsize)⟩

end QG.Scalar.Geometry
