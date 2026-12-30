import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickPhysicalReadout
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickReflectedRows
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickCubicAssembly

/-! The actual finite real samples, as compact physical Hilbert pairs. -/

noncomputable section

open Filter MeasureTheory Set QG.Recognition QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped ComplexConjugate Topology
open QG.Scalar.Evaporation.TerminalCompactLabels (CauchyTests)
open QG.Scalar.Evaporation.TerminalContractedShell QG.Scalar.Evaporation.TerminalActualShearSymbol
open QG.Scalar.Evaporation.TerminalContractedShellMembership QG.Scalar.Evaporation.TerminalMarkedProjection
open QG.Scalar.Evaporation.TerminalMarkedKernel
open QG.Scalar.Binding.PressureFillingWeylHilbert (ComponentSpace)

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1024

open private physicalKernel_spinProduct from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedShellMembership
open private packKernel_ae from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickPhysicalReadout
open private spinTensor tensor tensor_mem from QG.Boson.PlaneSquare
open private packKernel_sub from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedShell
open private bilateralReadoutLinear from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickAttainedProducts

private theorem whiteTest_product_memLp (c : Constants) (X Y : CauchyTests) (i : SpinPair) :
    MemLp (fun q : Plane => whiteTestSpectrum c.hbar X q.1 i.1 *
      whiteTestSpectrum c.hbar Y q.2 i.2) 2 volume := by
  have h (Z : CauchyTests) (a : Component) : MemLp (fun k => whiteTestSpectrum c.hbar Z k a) 2 volume := by
    apply ((frameRep_real (whiteTestRow c Z)).1.1 a).ae_eq
    filter_upwards [whiteTestRow_rep c Z] with k hk
    exact congrFun hk a
  exact tensor_mem (h X i.1) (h Y i.2)

private theorem physicalKernel_whiteTest_pair (c : Constants) (b : WhiteBasis) (X Y : CauchyTests) :
    physicalKernel b (packKernel (fun i q => whiteTestSpectrum c.hbar X q.1 i.1 *
      whiteTestSpectrum c.hbar Y q.2 i.2)) = pure2 (whiteTestRow c X) (whiteTestRow c Y) := by
  refine Eq.trans ?_ (physicalKernel_spinProduct b (whiteTestRow c X) (whiteTestRow c Y))
  apply congrArg (physicalKernel b)
  change packKernel _ = packKernel (fun i => tensor (fun k => frameRep (whiteTestRow c X) k i.1)
    (fun k => frameRep (whiteTestRow c Y) k i.2))
  apply packKernel_ae (fun i => tensor_mem ((frameRep_real (whiteTestRow c X)).1.1 _)
    ((frameRep_real (whiteTestRow c Y)).1.1 _))
  intro i
  have h₁ : Measure.QuasiMeasurePreserving Prod.fst (volume : Measure Plane)
      (volume : Measure Space3) := Measure.quasiMeasurePreserving_fst
  have h₂ : Measure.QuasiMeasurePreserving Prod.snd (volume : Measure Plane)
      (volume : Measure Space3) := Measure.quasiMeasurePreserving_snd
  filter_upwards [h₁.ae (whiteTestRow_rep c X), h₂.ae (whiteTestRow_rep c Y)] with q hx hy
  simp only [tensor, ← hx, ← hy]

private theorem packKernel_sum {ι : Type*} (s : Finset ι) (F : ι → SpinPair → Plane → ℂ)
    (hF : ∀ j ∈ s, ∀ i, MemLp (F j i) 2 volume) :
    packKernel (fun i q => ∑ j ∈ s, F j i q) = ∑ j ∈ s, packKernel (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply PiLp.ext
    intro i
    exact sqZero _
  | insert j s hj ih =>
    have hJ (i : SpinPair) := hF j (Finset.mem_insert_self j s) i
    have hS (k : ι) (hk : k ∈ s) (i : SpinPair) := hF k (Finset.mem_insert_of_mem hk) i
    have hSum (i : SpinPair) := memLp_finsetSum s (fun k hk => hS k hk i)
    simp_rw [Finset.sum_insert hj, ← ih hS]
    apply PiLp.ext
    intro i
    exact sqAdd (hJ i) (hSum i)

private theorem packKernel_realSMul (r : ℝ) {F : SpinPair → Plane → ℂ}
    (hF : ∀ i, MemLp (F i) 2 volume) :
    packKernel (fun i q => (r : ℂ) * F i q) = r • packKernel F := by
  apply PiLp.ext
  intro i
  exact sqSmul (r : ℂ) (hF i)

private theorem sum_compactPair_mem (S : Submodule ℝ realFrameSpace) (b : WhiteBasis)
    {ι : Type*} (s : Finset ι) (F : ι → SpinPair → Plane → ℂ)
    (hF : ∀ j ∈ s, (∀ i, MemLp (F j i) 2 volume) ∧
      physicalKernel b (packKernel (F j)) ∈ whiteWickProductPair S) :
    (∀ i, MemLp (fun q => ∑ j ∈ s, F j i q) 2 volume) ∧
      physicalKernel b (packKernel (fun i q => ∑ j ∈ s, F j i q)) ∈ whiteWickProductPair S := by
  refine ⟨fun i => memLp_finsetSum s (fun j hj => (hF j hj).1 i), ?_⟩
  have hEq := packKernel_sum s F (fun j hj => (hF j hj).1)
  have hm := congrArg (physicalKernel b) hEq
  rw [map_sum] at hm
  have hMem : (∑ j ∈ s, physicalKernel b (packKernel (F j))) ∈ whiteWickProductPair S :=
    (whiteWickProductPair S).sum_mem (fun j hj => (hF j hj).2)
  exact (congrArg (fun B : Tensor2 realFrameSpace => B ∈ whiteWickProductPair S) hm).mpr hMem

private theorem scaled_whiteTest_pair_mem (c : Constants) (b : WhiteBasis)
    (S : Submodule ℝ realFrameSpace) (X Y : CauchyTests) (r : ℝ)
    (hX : whiteTestRow c X ∈ S) (hY : whiteTestRow c Y ∈ S) :
    let F (i : SpinPair) (q : Plane) := (r : ℂ) *
      (whiteTestSpectrum c.hbar X q.1 i.1 * whiteTestSpectrum c.hbar Y q.2 i.2)
    (∀ i, MemLp (F i) 2 volume) ∧ physicalKernel b (packKernel F) ∈ whiteWickProductPair S := by
  intro F
  have hLp := whiteTest_product_memLp c X Y
  refine ⟨fun i => (hLp i).const_mul r, ?_⟩
  have hEq : physicalKernel b (packKernel F) = r • pure2 (whiteTestRow c X) (whiteTestRow c Y) := by
    change physicalKernel b (packKernel (fun i q => (r : ℂ) * _)) = _
    rw [packKernel_realSMul _ hLp, map_smul, physicalKernel_whiteTest_pair]
  have hMem : r • pure2 (whiteTestRow c X) (whiteTestRow c Y) ∈ whiteWickProductPair S :=
    (whiteWickProductPair S).smul_mem _ (Submodule.subset_span ⟨_, hX, _, hY, rfl⟩)
  exact (congrArg (fun B : Tensor2 realFrameSpace => B ∈ whiteWickProductPair S) hEq).mpr hMem

/-- Each sample is exactly a finite sum of physical products whose reflected
factors are supported in the original region. -/
theorem whiteWickMaskSamples_compactPair (c : Constants) (b : WhiteBasis) (χ : Test)
    (hχ : HasCompactSupport (χ : Space3 → ℝ)) (s : Component → Component → Finset Plane)
    (z : Component → Component → Plane → ℂ) (region : Set Space3)
    (hregion : ∀ x ∈ region, -x ∈ region) (hχR : tsupport (χ : Space3 → ℝ) ⊆ region) :
    let F (i : SpinPair) (q : Plane) := conj (whiteWickBilateralReadout c.hbar q (fun r t =>
      ∑ p ∈ s (whiteWickOrderedComponent r) (whiteWickOrderedComponent t),
        whiteWickMaskRealSample χ hχ p (z (whiteWickOrderedComponent r) (whiteWickOrderedComponent t) p) q)
      i.1 i.2)
    (∀ i, MemLp (F i) 2 volume) ∧
      physicalKernel b (packKernel F) ∈ whiteWickProductPair (whiteWickCompactRows c region) := by
  classical
  intro F
  let X (a : Component) (p : Space3) (e : Bool) :=
    whiteWickReflectTests (whiteWickCoordinateTest a (whiteWickMaskBranch χ hχ p e))
  have hX (a : Component) (p : Space3) (e : Bool) : whiteTestRow c (X a p e) ∈
      whiteWickCompactRows c region := by
    obtain ⟨hS, hP⟩ := whiteWickCoordinateTest_mask_support χ hχ p e a
    exact whiteWickReflectTests_compactRows c region hregion _ (hS.trans hχR)
      (fun i j => (hP i j).trans hχR)
  have hEq (i : SpinPair) (q : Plane) : F i q =
      ∑ a : Component, ∑ d : Component, ∑ p ∈ s a d, ∑ e : Bool, ∑ f : Bool,
        (whiteWickSampleCoefficient (z a d p) e f : ℂ) *
          (whiteTestSpectrum c.hbar (X a p.1 e) q.1 i.1 *
            whiteTestSpectrum c.hbar (X d p.2 f) q.2 i.2) := by
    dsimp only [F]
    rw [whiteWickMaskRealSamples_whiteTestProducts]
    simp only [map_sum, map_mul, Complex.conj_ofReal, X, whiteWickReflectTests_spectrum]
  rw [funext fun i => funext fun q => hEq i q]
  apply sum_compactPair_mem (whiteWickCompactRows c region) b Finset.univ _
  intro a _
  apply sum_compactPair_mem (whiteWickCompactRows c region) b Finset.univ _
  intro d _
  apply sum_compactPair_mem (whiteWickCompactRows c region) b (s a d) _
  intro p _
  apply sum_compactPair_mem (whiteWickCompactRows c region) b Finset.univ _
  intro e _
  apply sum_compactPair_mem (whiteWickCompactRows c region) b Finset.univ _
  intro f _
  exact scaled_whiteTest_pair_mem c b _ _ _ _ (hX a p.1 e) (hX d p.2 f)

/-- The physical restriction is a contraction of the exact Cartesian
product-Lebesgue squared error. -/
theorem whiteWickPhysicalPair_sub_sq_le (b : WhiteBasis) {F G : SpinPair → Plane → ℂ}
    (hF : ∀ i, MemLp (F i) 2 whiteWickPlaneVolume)
    (hG : ∀ i, MemLp (G i) 2 whiteWickPlaneVolume) :
    ‖physicalKernel b (packKernel F) - physicalKernel b (packKernel G)‖ ^ 2 ≤
      ∑ i, ∫ q, ‖F i q - G i q‖ ^ 2 ∂whiteWickPlaneVolume := by
  let D := packKernel (fun i => F i - G i)
  have hEq : physicalKernel b D = physicalKernel b (packKernel F) - physicalKernel b (packKernel G) :=
    (congrArg (physicalKernel b) (packKernel_sub hF hG)).trans ((physicalKernel b).map_sub _ _)
  rw [← hEq]
  exact (pow_le_pow_left₀ (norm_nonneg _) (physicalKernel_norm_le b D) _).trans_eq
    (packKernel_norm_sq (fun i => (hF i).sub (hG i)))

end QG.Scalar.Laboratory
