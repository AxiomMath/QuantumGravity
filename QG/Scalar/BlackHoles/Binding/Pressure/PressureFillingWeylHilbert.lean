import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylTraceRemainder
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Realization of the literal finite Weyl matrices on an orthogonal sum
of copies of the Lebesgue spatial Hilbert space. -/

noncomputable section

open Filter FourierTransform Function Set QG.ScalarModel
open MeasureTheory hiding average
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingWeylHilbert

open PressureFillingSemiclassical (Spatial kernelOperator_norm)
open PressureFillingWeylProduct (positionFourier_jet)
open private average from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylProduct
open private momentumKernel_measurable momentumKernel_bound fourthWeight_integrable
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylComposition
open PressureFillingWeylComposition (HasPositionWeylKernel weylFourier_intertwines
  momentumOperator weylPosition_kernel_exists)
open PressureFillingWeylTrace (fillingTT_symbolPower)
open PressureFillingWeylTraceRemainder

abbrev ComponentSpace (J : Type*) := PiLp 2 (fun _ : J => Spatial)

private theorem inner_single_left {J : Type*} [Fintype J] [DecidableEq J]
    (j : J) (u : Spatial) (v : ComponentSpace J) :
    ⟪PiLp.single 2 j u,v⟫_ℂ = ⟪u,v j⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

private theorem componentBasis_orthonormal {I J : Type*} [Fintype J] [DecidableEq J]
    (basis : HilbertBasis I ℂ Spatial) :
    Orthonormal ℂ (fun p : J × I => (PiLp.single 2 p.1 (basis p.2) : ComponentSpace J)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i,l⟩ ⟨j,m⟩
  rw [inner_single_left]
  by_cases h : i = j
  · subst j
    simp only [PiLp.single_eq_same, Prod.mk.injEq, true_and]
    exact orthonormal_iff_ite.mp basis.orthonormal l m
  · simp [h, Prod.mk.injEq]

private theorem componentBasis_orthogonal_eq_bot {I J : Type*} [Fintype J] [DecidableEq J]
    (basis : HilbertBasis I ℂ Spatial) :
    (Submodule.span ℂ (range fun p : J × I => (PiLp.single 2 p.1 (basis p.2) : ComponentSpace J)))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro v hv
  rw [Submodule.mem_bot]
  apply PiLp.ext
  intro j
  change v j = 0
  apply basis.repr.injective
  apply lp.ext
  funext l
  rw [basis.repr_apply_apply, map_zero]
  change ⟪basis l,v j⟫_ℂ = 0
  have hin := (Submodule.mem_orthogonal _ _).mp hv
    (PiLp.single 2 j (basis l)) (Submodule.subset_span (mem_range_self (j,l)))
  rwa [inner_single_left] at hin

/-- The orthonormal component and spatial basis of the finite Hilbert sum. -/
def componentBasis {I J : Type*} [Fintype J] [DecidableEq J] (basis : HilbertBasis I ℂ Spatial) :
    HilbertBasis (J × I) ℂ (ComponentSpace J) :=
  HilbertBasis.mkOfOrthogonalEqBot (componentBasis_orthonormal basis)
    (componentBasis_orthogonal_eq_bot basis)

@[simp]
theorem componentBasis_apply {I J : Type*} [Fintype J] [DecidableEq J]
    (basis : HilbertBasis I ℂ Spatial) (p : J × I) :
    componentBasis basis p = PiLp.single 2 p.1 (basis p.2) := by
  simp [componentBasis]


/-- The Lebesgue spatial Hilbert space has a countable Hilbert basis. -/
theorem spatial_countable_basis_exists : ∃ S : Set Spatial,
    S.Countable ∧ Nonempty (HilbertBasis S ℂ Spatial) := by
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨S, b, hb⟩ := exists_hilbertBasis ℂ Spatial
  have hdist : Pairwise (fun i j : S => 1 ≤ dist i j) := by
    intro i j hij
    change 1 ≤ dist (i : Spatial) (j : Spatial)
    rw [← congrFun hb i, ← congrFun hb j, dist_eq_norm]
    have h := norm_sub_sq (𝕜 := ℂ) (b i) (b j)
    rw [b.orthonormal.norm_eq_one i, b.orthonormal.norm_eq_one j, b.orthonormal.inner_eq_zero hij] at h
    norm_num at h
    nlinarith [norm_nonneg (b i - b j)]
  let : DiscreteTopology S := DiscreteTopology.of_forall_le_dist zero_lt_one hdist
  exact ⟨S, ((TopologicalSpace.separableSpace_iff_countable (α := S)).mp inferInstance).to_set, ⟨b⟩⟩

/-- A finite operator matrix acts by the ordinary component sum. -/
def componentOperator {J : Type*} [Fintype J] (M : J → J → Spatial →L[ℂ] Spatial) :
    ComponentSpace J →L[ℂ] ComponentSpace J :=
  ((PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i => ∑ j, (M i j).comp (PiLp.proj 2 _ j))

@[simp]
theorem componentOperator_apply {J : Type*} [Fintype J] (M : J → J → Spatial →L[ℂ] Spatial)
    (v : ComponentSpace J) (i : J) : componentOperator M v i = ∑ j, M i j (v j) := by
  change (∑ j, (M i j).comp (PiLp.proj 2 _ j)) v = _
  simp only [sum_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply]

/-- The actual entry read of the matrix on a single input component. -/
@[simp]
theorem componentOperator_single {J : Type*} [Fintype J] [DecidableEq J]
    (M : J → J → Spatial →L[ℂ] Spatial) (u : Spatial) (i j : J) :
    componentOperator M (PiLp.single 2 j u) i = M i j u := by
  rw [componentOperator_apply, Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

/-- Composition acts by literal matrix multiplication, with operator
composition in each scalar term. -/
theorem componentOperator_comp {J : Type*} [Fintype J] (M N : J → J → Spatial →L[ℂ] Spatial) :
    (componentOperator M).comp (componentOperator N) =
      componentOperator (fun i j => ∑ k, (M i k).comp (N k j)) := by
  ext v : 1
  apply PiLp.ext
  intro i
  simp only [ContinuousLinearMap.comp_apply, componentOperator_apply, map_sum, sum_apply]
  exact Finset.sum_comm

/-- Adjoining the Hilbert operator transposes its entries and takes their adjoints. -/
theorem componentOperator_adjoint {J : Type*} [Fintype J] (M : J → J → Spatial →L[ℂ] Spatial) :
    (componentOperator M).adjoint = componentOperator (fun i j => (M j i).adjoint) := by
  ext v : 1
  apply ext_inner_right ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, componentOperator_apply, inner_sum, sum_inner, ContinuousLinearMap.adjoint_inner_left]
  exact Finset.sum_comm

theorem componentOperator_sub {J : Type*} [Fintype J] (M N : J → J → Spatial →L[ℂ] Spatial) :
    componentOperator M - componentOperator N = componentOperator (fun i j => M i j - N i j) := by
  ext v : 1
  apply PiLp.ext
  intro i
  change componentOperator M v i - componentOperator N v i =
    componentOperator (fun i j => M i j - N i j) v i
  simp only [componentOperator_apply, sub_apply, Finset.sum_sub_distrib]

/-- The squared Hilbert norm on a product basis vector is the sum of the
squared output-component norms. -/
theorem componentOperator_basis_sq {I J : Type*} [Fintype J] [DecidableEq J]
    (basis : HilbertBasis I ℂ Spatial) (M : J → J → Spatial →L[ℂ] Spatial) (j : J) (l : I) :
    ‖componentOperator M (componentBasis basis (j,l))‖ ^ 2 = ∑ i, ‖M i j (basis l)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [componentBasis_apply, componentOperator_single]

/-- Bounding an operator matrix by its component operator norms, without
a dimension change in the input norm. -/
theorem componentOperator_norm_le {J : Type*} [Fintype J]
    (M : J → J → Spatial →L[ℂ] Spatial) :
    ‖componentOperator M‖ ≤ Real.sqrt (∑ i, (∑ j, ‖M i j‖) ^ 2) := by
  let C := ∑ i, (∑ j, ‖M i j‖) ^ 2
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt hC]
  unfold C
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [componentOperator_apply, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
    ((M i j).le_opNorm (v j)).trans
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (norm_nonneg _)))


/-- The literal three-factor matrix sandwich in orthonormal components. -/
theorem componentOperator_sandwich {J : Type*} [Fintype J]
    (G T H : J → J → Spatial →L[ℂ] Spatial) :
    (componentOperator G).comp ((componentOperator T).comp (componentOperator H)) =
      componentOperator (fun i j => ∑ kl : J × J, (G i kl.1).comp ((T kl.1 kl.2).comp (H kl.2 j))) := by
  rw [componentOperator_comp, componentOperator_comp]
  simp only [ContinuousLinearMap.comp_finsetSum, Fintype.sum_prod_type]

set_option maxHeartbeats 1200000 in
/-- The four component norm identities follow from the multiplication,
adjoint and norm rules for the concrete finite Hilbert sum. -/
theorem componentOperator_comparison_norms {I J : Type*} [Fintype J] [DecidableEq J]
    (basis : HilbertBasis I ℂ Spatial) (G T U V : J → J → Spatial →L[ℂ] Spatial) :
    let b := componentBasis (J := J) basis
    let B := (componentOperator G).comp ((componentOperator T).comp (componentOperator G))
    let B₀ := componentOperator U
    let C₀ := componentOperator V
    (∀ j l, ‖B₀ (b (j,l))‖ ^ 2 = ∑ i, ‖U i j (basis l)‖ ^ 2) ∧
    (∀ j l, ‖C₀ (b (j,l))‖ ^ 2 = ∑ i, ‖V i j (basis l)‖ ^ 2) ∧
    (∀ j l, ‖(B - B₀) (b (j,l))‖ ^ 2 = ∑ i, ‖((∑ kl : J × J, (G i kl.1).comp
      ((T kl.1 kl.2).comp (G kl.2 j))) - U i j) (basis l)‖ ^ 2) ∧
    (∀ j l, ‖(B₀.adjoint.comp B₀ - C₀) (b (j,l))‖ ^ 2 =
      ∑ i, ‖((∑ k, (U k i).adjoint.comp (U k j)) - V i j) (basis l)‖ ^ 2) := by
  dsimp only
  refine ⟨componentOperator_basis_sq basis U, componentOperator_basis_sq basis V, ?_, ?_⟩
  · intro j l
    rw [componentOperator_sandwich, componentOperator_sub]
    exact componentOperator_basis_sq basis _ j l
  · intro j l
    rw [componentOperator_adjoint, componentOperator_comp, componentOperator_sub]
    exact componentOperator_basis_sq basis _ j l

/-- The difference of the actual and model Gram operators is also read
entry by entry on the same orthogonal components. -/
theorem componentOperator_gram_sub_basis_sq {I J : Type*} [Fintype J] [DecidableEq J]
    (basis : HilbertBasis I ℂ Spatial) (M N : J → J → Spatial →L[ℂ] Spatial) (j : J) (l : I) :
    ‖((componentOperator M).adjoint.comp (componentOperator M) -
       (componentOperator N).adjoint.comp (componentOperator N)) (componentBasis basis (j,l))‖ ^ 2 =
      ∑ i, ‖((∑ k, (M k i).adjoint.comp (M k j)) -
        (∑ k, (N k i).adjoint.comp (N k j))) (basis l)‖ ^ 2 := by
  simp only [componentOperator_adjoint, componentOperator_comp, componentOperator_sub]
  exact componentOperator_basis_sq basis _ j l

private abbrev μ : Measure Space3 := volume

private theorem mulMemLp {m : Space3 → ℂ} {C : ℝ} (hm : Measurable m) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖m x‖ ≤ C) (u : Spatial) : MemLp (fun x => m x * u x) 2 μ := by
  refine ((Lp.memLp u).const_smul C).norm.mono'
    (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) (ae_of_all _ fun x => ?_)
  simp only [norm_mul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)

private def boundedMultiplier {m : Space3 → ℂ} {C : ℝ} (hm : Measurable m) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖m x‖ ≤ C) : Spatial →L[ℂ] Spatial := by
  let ML := mulMemLp hm hC hbound
  let L : Spatial →ₗ[ℂ] Spatial :=
    { toFun := fun u => (ML u).toLp _
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(ML (u + v)).coeFn_toLp, (ML u).coeFn_toLp, (ML v).coeFn_toLp,
          Lp.coeFn_add u v, Lp.coeFn_add ((ML u).toLp _) ((ML v).toLp _)] with x h₁ h₂ h₃ h₄ h₅
        simp only [Pi.add_apply] at h₄ h₅
        rw [h₁, h₅, h₂, h₃, h₄, mul_add]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [(ML (c • u)).coeFn_toLp, (ML u).coeFn_toLp, Lp.coeFn_smul c u,
          Lp.coeFn_smul c ((ML u).toLp _)] with x h₁ h₂ h₃ h₄
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h₃ h₄ ⊢
        rw [h₁, h₄, h₂, h₃, mul_left_comm] }
  refine L.mkContinuous C fun u => ?_
  rw [← Real.norm_of_nonneg hC, ← norm_smul C u]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(ML u).coeFn_toLp, Lp.coeFn_smul C u] with x hx hy
  change ‖(ML u).toLp _ x‖ ≤ ‖(C • u : Spatial) x‖
  rw [hx, hy]
  simp only [norm_mul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)

private theorem boundedMultiplier_read {m : Space3 → ℂ} {C : ℝ} (hm : Measurable m) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖m x‖ ≤ C) (u : Spatial) :
    (boundedMultiplier hm hC hbound u : Space3 → ℂ) =ᵐ[μ] fun x => m x * u x :=
  (mulMemLp hm hC hbound u).coeFn_toLp

/-- The momentum read alone supplies the operator norm bound. -/
theorem momentumMultiplier_norm_le {m : Space3 → ℂ} {K C : ℝ}
    {G : Spatial →L[ℂ] Spatial} (hG : HasMomentumMultiplier m K G) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖m x‖ ≤ C) : ‖G‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  rw [← Lp.norm_fourier_eq (G u), ← Lp.norm_fourier_eq u]
  rw [← Real.norm_of_nonneg hC, ← norm_smul C (𝓕 u : Spatial)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hG u, Lp.coeFn_smul C (𝓕 u : Spatial)] with x hx hy
  rw [hx, hy]
  simp only [norm_mul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _)

/-- A bounded measurable Fourier multiplier has its exact scaled momentum
read on spatial L² and obeys the same operator norm bound. -/
theorem momentumMultiplier_exists {m : Space3 → ℂ} (hm : Measurable m)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖m x‖ ≤ C) (K : ℝ) :
    ∃ G : Spatial →L[ℂ] Spatial, HasMomentumMultiplier m K G ∧ ‖G‖ ≤ C := by
  let mK (p : Space3) := m (average K p 0)
  have hmK : Measurable mK := hm.comp (by unfold average; fun_prop)
  let M := boundedMultiplier hmK hC (fun p => hbound (average K p 0))
  let F := Lp.fourierTransformₗᵢ Space3 ℂ
  let G := F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (M.comp F.toContinuousLinearEquiv.toContinuousLinearMap)
  have hr (u : Spatial) : (𝓕 (G u) : Spatial) = M (𝓕 u) := by
    change F (F.symm (M (F u))) = _
    exact F.apply_symm_apply _
  have hG : HasMomentumMultiplier m K G := fun u => by
    rw [hr]
    exact boundedMultiplier_read hmK hC _ _
  exact ⟨G, hG, momentumMultiplier_norm_le hG hC hbound⟩

/-- Every exact smooth compact Weyl operator has a scale-independent
operator bound from its Fourier displacement envelope. -/
theorem weylPosition_uniform_norm {a : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∃ C ≥ 0, ∀ K > 0, ∀ T : Spatial →L[ℂ] Spatial,
      HasPositionWeylKernel a K T → ‖T‖ ≤ C := by
  obtain ⟨A, L, hf⟩ := positionFourier_jet ha hc
  let C := ∫ z, A * PressureFillingWeylProduct.inverseWeight 4 z ∂μ
  have hC : 0 ≤ C := integral_nonneg fun z => by
    unfold PressureFillingWeylProduct.inverseWeight
    positivity [hf.nonneg.1]
  refine ⟨C, hC, ?_⟩
  intro K hK T hT
  have hm : ‖momentumOperator hf K‖ ≤ C :=
    kernelOperator_norm (momentumKernel_measurable hf K) (fourthWeight_integrable.const_mul A)
      (momentumKernel_bound hf K)
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  rw [← Lp.norm_fourier_eq (T u), weylFourier_intertwines ha hc hf hK hT]
  exact ((momentumOperator hf K).le_of_opNorm_le hm _).trans_eq
    (congrArg (C * ·) (Lp.norm_fourier_eq u))


/-- The four literal spatial operator matrices have exactly the Weyl or scaled Fourier
reads specified by the filling construction. -/
structure FillingOperators (b α β δ ε αGate βGate d K : ℝ) where
  gate : Component → Component → Spatial →L[ℂ] Spatial
  ungated : Component → Component → Spatial →L[ℂ] Spatial
  model : Component → Component → Spatial →L[ℂ] Spatial
  modelGram : Component → Component → Spatial →L[ℂ] Spatial
  gate_read : ∀ i j, HasMomentumMultiplier (fun p => fillingTT_gate αGate βGate d p i j) K (gate i j)
  ungated_read : ∀ i j, HasPositionWeylKernel (fun q => fillingScalar_symbol b α β δ ε q i j) K (ungated i j)
  model_read : ∀ i j, HasPositionWeylKernel (fun q => fillingTT_symbolPower b α β δ ε 0 q i j) K (model i j)
  modelGram_read : ∀ i j, HasPositionWeylKernel (fun q => fillingTT_symbolPower b α β δ ε 1 q i j) K (modelGram i j)

/-- On the full orthogonal component sum, the original scalar Weyl
operator is sandwiched by the two wider projected gates. -/
def FillingOperators.sandwich {b α β δ ε αGate βGate d K : ℝ}
    (F : FillingOperators b α β δ ε αGate βGate d K) :
    ComponentSpace Component →L[ℂ] ComponentSpace Component :=
  (componentOperator F.gate).comp ((componentOperator F.ungated).comp (componentOperator F.gate))

private theorem fillingScalar_regularity {b α β δ ε : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (hε : 0 < ε)
    (i j : Component) :
    ContDiff ℝ ∞ (fun q => fillingScalar_symbol b α β δ ε q i j) ∧
    HasCompactSupport (fun q => fillingScalar_symbol b α β δ ε q i j) :=
  ⟨(PressureFillingSemiclassical.positiveSymbol_smooth ..).mul contDiff_const,
    (PressureFillingSemiclassical.positiveSymbol_compact (α := α) (δ := δ) hb hβ hε).mul_right⟩

/-- All four literal matrices exist at every positive scale. -/
theorem fillingOperators_exists {b α β δ ε αGate βGate d K : ℝ}
    (hb : 0 ≤ b) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d) (hK : 0 < K) :
    Nonempty (FillingOperators b α β δ ε αGate βGate d K) := by
  have hG (i j : Component) :
      ∃ G : Spatial →L[ℂ] Spatial,
        HasMomentumMultiplier (fun p => fillingTT_gate αGate βGate d p i j) K G := by
    obtain ⟨hs, hc⟩ := fillingTT_gate_smooth_compact hαGate hβGate hd i j
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hs.continuous
    exact (momentumMultiplier_exists hs.continuous.measurable ((norm_nonneg _).trans (hC 0)) hC K).imp
      fun _ hg => hg.1
  choose G hG using hG
  choose T hT using fun i j => weylPosition_kernel_exists
    (fillingScalar_regularity (α := α) (δ := δ) hb hβ hε i j).1
    (fillingScalar_regularity (α := α) (δ := δ) hb hβ hε i j).2 hK
  have hU (n : ℕ) (i j : Component) :=
    weylPosition_kernel_exists
      (PressureFillingWeylTrace.fillingTT_symbolPower_smooth (δ := δ) hb hα hβ hε n i j)
      (PressureFillingWeylTrace.fillingTT_symbolPower_compact (α := α) (δ := δ) hb hβ hε n i j) hK
  choose U hU using hU
  exact ⟨⟨G, T, U 0, U 1, hG, hT, hU 0, hU 1⟩⟩

private theorem componentOperator_norm_of_entry_bounds {J : Type*} [Fintype J]
    {M : J → J → Spatial →L[ℂ] Spatial} {C : J → J → ℝ} (h : ∀ i j, ‖M i j‖ ≤ C i j) :
    ‖componentOperator M‖ ≤ √(∑ i, (∑ j, C i j) ^ 2) := by
  refine (componentOperator_norm_le M).trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_))
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => norm_nonneg (M i j))
    (Finset.sum_le_sum fun j _ => h i j) 2

/-- The literal first operator and Weyl model have scale-independent
operator norm bounds on the finite orthogonal sum. -/
theorem fillingOperators_uniform_norms {b α β δ ε αGate βGate d : ℝ}
    (hb : 0 ≤ b) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d) :
    ∃ M₁ ≥ 0, ∃ M₂ ≥ 0, ∀ K > 0, ∀ F : FillingOperators b α β δ ε αGate βGate d K,
      ‖F.sandwich‖ ≤ M₁ ∧ ‖componentOperator F.model‖ ≤ M₂ := by
  have hgc (i j : Component) := fillingTT_gate_smooth_compact hαGate hβGate hd i j
  choose CG hCG using fun i j => (hgc i j).2.exists_bound_of_continuous (hgc i j).1.continuous
  have ht (i j : Component) := fillingScalar_regularity (α := α) (δ := δ) hb hβ hε i j
  choose CT _ hCT using fun i j => weylPosition_uniform_norm (ht i j).1 (ht i j).2
  choose CU _ hCU using fun i j => weylPosition_uniform_norm
    (PressureFillingWeylTrace.fillingTT_symbolPower_smooth (δ := δ) hb hα hβ hε 0 i j)
    (PressureFillingWeylTrace.fillingTT_symbolPower_compact (α := α) (δ := δ) hb hβ hε 0 i j)
  let MG := √(∑ i, (∑ j, CG i j) ^ 2)
  let MT := √(∑ i, (∑ j, CT i j) ^ 2)
  let MU := √(∑ i, (∑ j, CU i j) ^ 2)
  have hMG : 0 ≤ MG := Real.sqrt_nonneg _
  have hMT : 0 ≤ MT := Real.sqrt_nonneg _
  have hMU : 0 ≤ MU := Real.sqrt_nonneg _
  refine ⟨MG * (MT * MG), by positivity, MU, hMU, ?_⟩
  intro K hK F
  have hG : ‖componentOperator F.gate‖ ≤ MG := componentOperator_norm_of_entry_bounds fun i j =>
    momentumMultiplier_norm_le (F.gate_read i j) ((norm_nonneg _).trans (hCG i j 0)) (hCG i j)
  have hT : ‖componentOperator F.ungated‖ ≤ MT := componentOperator_norm_of_entry_bounds fun i j =>
    hCT i j K hK _ (F.ungated_read i j)
  refine ⟨?_, componentOperator_norm_of_entry_bounds fun i j => hCU i j K hK _ (F.model_read i j)⟩
  unfold FillingOperators.sandwich
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hG ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hT hG (norm_nonneg _) hMT)) (norm_nonneg _) hMG)

universe u

set_option maxHeartbeats 1200000 in
/-- Both trace asymptotics on the concrete finite spatial Hilbert sum. The operator
matrices are obtained from their exact reads at each scale. -/
theorem fillingTT_component_trace_comparisons {b α β δ ε αGate βGate d : ℝ}
    (hb : 0 ≤ b) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d)
    (hl : d < α ^ 2 - αGate ^ 2) (hu : d < βGate ^ 2 - β ^ 2) :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ K ≥ 1, ∀ F : FillingOperators b α β δ ε αGate βGate d K,
      ∀ {I : Type u} [Countable I] (spatialBasis : HilbertBasis I ℂ Spatial),
      let basis := componentBasis (J := Component) spatialBasis
      let A := F.sandwich.adjoint.comp F.sandwich
      let Tr₁ := fun p => (⟪basis p, A (basis p)⟫_ℂ).re
      let Tr₂ := fun p => (⟪basis p, A (A (basis p))⟫_ℂ).re
      (Summable Tr₁ ∧ |(∑' p, Tr₁ p) - fillingTT_trace_coefficient b α β δ ε 0 * K ^ 3| ≤
        C₁ * K ^ 2) ∧
      (Summable Tr₂ ∧ |(∑' p, Tr₂ p) - fillingTT_trace_coefficient b α β δ ε 1 * K ^ 3| ≤
        C₂ * K ^ 2) := by
  obtain ⟨M₁, _, M₂, _, hNorm⟩ := fillingOperators_uniform_norms (δ := δ) hb hα hβ hε hαGate hβGate hd
  obtain ⟨C₁, hC₁, C₂, hC₂, hTr⟩ := fillingTT_trace_comparisons.{u,0} hb hα hβ hε
    hαGate hβGate hd hl hu (M₁ := M₁) (M₂ := M₂)
  refine ⟨C₁, hC₁, C₂, hC₂, ?_⟩
  intro K hK F I _ spatialBasis
  obtain ⟨hB, hU⟩ := hNorm K (zero_lt_one.trans_le hK) F
  obtain ⟨hNorm₁, hNorm₂, hNormE₁, hNormE₂⟩ :=
    componentOperator_comparison_norms spatialBasis F.gate F.ungated F.model F.modelGram
  exact hTr K hK F.gate F.ungated F.model F.modelGram F.gate_read F.ungated_read F.model_read F.modelGram_read
    spatialBasis (componentBasis spatialBasis) F.sandwich (componentOperator F.model)
    (componentOperator F.modelGram) hB hU hNorm₁ hNorm₂ hNormE₁ hNormE₂

end QG.Scalar.Binding.PressureFillingWeylHilbert
